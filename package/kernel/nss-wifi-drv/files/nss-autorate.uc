#!/usr/bin/ucode
// Rate control for the NSS firmware shaper on a Wi-Fi uplink (station vdev).
//
// The firmware's descriptor pool queues whatever the radio cannot send yet,
// with no AQM of its own. A token bucket in front of it (nss_shaper.c: tbl
// over fq_codel) moves that queue into fq_codel, but only while the bucket's
// rate is below what the link carries, and a Wi-Fi link's capacity moves with
// its PHY rate and its airtime. So the rate is kept as a fraction of the PHY
// rate (eff), and eff is learned: AIMD on the one-way delay of the upload
// direction, measured with ICMP timestamps, the method of cake-autorate's
// tsping. A probe is a sparse flow that fq_codel sends ahead of the bulk, so
// its delay is the queue below the shaper - the one this exists to empty.
//
// Every uplink is steered by the delay towards the same reflectors, so with
// more than one only that on the way to them is measured.
//
// Writes its state to /tmp/nss-autorate.json.
'use strict';

import * as socket from 'socket';
import * as uloop from 'uloop';
import * as nl from 'nl80211';
import * as fs from 'fs';
import { cursor } from 'uci';

const NL80211_IFTYPE_STATION = 2;
const ICMP_TIMESTAMP = 13, ICMP_TIMESTAMP_REPLY = 14;
const DAY_MS = 86400000;

const PROBE_MS = 50;
const TICK_MS = 200;
const SCAN_MS = 5000;
const STATE_MS = 5000;
const WINDOW_S = 60;
const BLOAT_OF = 6, BLOAT_NEED = 3;	// of the last 6 probes, 3 late is a queue
const DOWN_REFRACTORY_MS = 400;	// a cut needs a round trip to show
const NARROWEST = 0.9;		// passing this much of its rate, the shaper is the bottleneck
const LOAD_CUT = 0.3;		// below this the radio's queue is not ours
const BEHIND = 0.92;		// the radio sends less than the shaper passes it
const LOST_MS = 500;		// a probe this late counts as late, answered or not
const SILENT_MS = 3000;		// no answer at all: the reflector, not the queue
const NO_REPLY_MS = 15000;	// and after this long there is nothing to go by
const STEP_UP = 0.01;		// of the PHY rate, per tick, below the knee at least
const STEP_PROBE = 0.005;	// and past it
const RECOVER = 0.2;		// of the way back to the knee, per tick
const KNEE_SHY = 0.97;
const CUT = 0.9;
const HELD = 0.25;		// the radio sends less than this of what it is passed: nothing gets out
const DRAIN_MS = 1500;		// what a queue below the shaper takes to drain, at most
const NOT_OURS_MS = 5000;
const RETRY_MS = 1000, RETRY_MAX_MS = 60000;	// after the shaper refused a rate
const BASE_FALL = 0.9, BASE_RISE = 0.001;	// baseline: fast down, drifts up
const APPLY_DELTA = 0.02;
// Cumulative, so a reader polling at any interval can take a rate() of it.
const HIST_LE = [ 1, 2, 5, 10, 20, 50, 100, 200, 500 ];

let uci = cursor();
function opt(name, dflt) {
	let v = uci.get('nss-wifi', 'autorate', name);
	return v == null ? dflt : v;
}

const cfg = {
	upload_delay_ms: +opt('upload_delay_ms', 8),
	eff_init: +opt('eff_init', 0.7),
	eff_min: +opt('eff_min', 0.2),
	eff_max: +opt('eff_max', 0.95),
	state: opt('state', '/tmp/nss-autorate.json'),
	reflectors: opt('reflector', null),
};

function now() {
	let t = clock(true);
	return t[0] * 1000 + t[1] / 1e6;
}

function utc_ms() {
	let t = clock();
	return (t[0] % 86400) * 1000 + int(t[1] / 1e6);
}

function wrap_ms(d) {
	d %= DAY_MS;
	if (d > DAY_MS / 2) d -= DAY_MS;
	if (d < -DAY_MS / 2) d += DAY_MS;
	return d;
}

// Without a comparison function: that takes six times as long, and
// probes wait meanwhile.
function median(a) {
	let b = sort([...a]);
	return length(b) ? b[length(b) >> 1] : null;
}

// Of a list of the caller's own, which it leaves sorted.
function quantiles(b) {
	let n = length(b);
	if (!n)
		return null;
	sort(b);
	return { p50: b[n >> 1], p90: b[int(n * 0.9)], max: b[n - 1] };
}

function default_gateway() {
	let r = fs.readfile('/proc/net/route') ?? '';
	for (let line in split(r, '\n')) {
		let f = split(line, '\t');
		if (f[1] == '00000000' && length(f[2]) == 8) {
			let h = hex(f[2]);
			return sprintf('%d.%d.%d.%d', h & 255, (h >> 8) & 255, (h >> 16) & 255, h >> 24);
		}
	}
	return null;
}

function shaper_path() {
	return fs.glob('/sys/kernel/debug/*.nss/shaper')?.[0];
}

function shaper_write(line) {
	let p = shaper_path();
	if (!p)
		return false;
	let f = fs.open(p, 'w');
	if (!f)
		return false;
	// The driver's answer comes with the flush, not with the buffered write.
	let ok = f.write(line + '\n') != null && f.flush() == true;
	f.close();
	return ok;
}

function shaper_read() {
	let out = {}, p = shaper_path();
	for (let line in split(p ? fs.readfile(p) ?? '' : '', '\n')) {
		let f = split(trim(line), ' ');
		if (!length(f[0]))
			continue;
		let kv = {};
		for (let i = 1; i < length(f); i++) {
			let [k, v] = split(f[i], '=', 2);
			kv[k] = +v;
		}
		out[f[0]] = kv;
	}
	return out;
}

// ---- probes ----------------------------------------------------------------

const probe_id = (+(fs.readfile('/proc/self/stat') ?? '0')) & 0xffff;
let sock = socket.create(socket.AF_INET, socket.SOCK_RAW | socket.SOCK_NONBLOCK, 1);
if (!sock)
	die(`raw ICMP socket: ${socket.error()}\n`);

let reflectors = [];		// { addr, base, replies, sent }
let late = [];			// last BLOAT_OF probes: true = above delay_ms
let hist = map([ ...HIST_LE, 0 ], () => 0);	// the last is +Inf
let hist_sum = 0;
let window = [];		// [t, delta_ms] over WINDOW_S
let last_reply = 0;
let watched = now();		// since when the reflectors are asked
let unanswered = false;
let seq = 0, next_reflector = 0;
let pending = {};		// seq -> sent at

function set_reflectors() {
	let want = cfg.reflectors ?? default_gateway();
	want = type(want) == 'array' ? want : (want ? [want] : []);
	let keep = {};
	for (let r in reflectors) keep[r.addr] = r;
	if (length(filter(want, a => !keep[a])))
		watched = now();
	reflectors = map(want, a => keep[a] ?? { addr: a, base: null, replies: 0, sent: 0 });
}

// Another access point: neither its delays nor its answers so far compare.
function forget_delays() {
	for (let r in reflectors)
		r.base = null;
	pending = {};
	late = [];
}

// No uplink to shape (wired, or the station gone): no probes, no stale delays.
function go_idle() {
	reflectors = [];
	late = [];
	window = [];
	pending = {};
}

function be16(v) { return chr((v >> 8) & 255, v & 255); }
function be32(v) { return chr((v >> 24) & 255, (v >> 16) & 255, (v >> 8) & 255, v & 255); }
function rd16(d, o) { return (ord(d, o) << 8) | ord(d, o + 1); }
function rd32(d, o) { return (rd16(d, o) << 16) | rd16(d, o + 2); }

function timestamp_request(n, ot) {
	let body = (ck) => chr(ICMP_TIMESTAMP, 0) + be16(ck) + be16(probe_id) + be16(n) +
		be32(ot) + be32(0) + be32(0);
	let b = body(0), sum = 0;
	for (let i = 0; i < length(b); i += 2) sum += rd16(b, i);
	while (sum >> 16) sum = (sum & 0xffff) + (sum >> 16);
	return body(~sum & 0xffff);
}

function probe() {
	if (!length(reflectors))
		return;
	let r = reflectors[next_reflector++ % length(reflectors)];
	seq = (seq + 1) & 0xffff;
	if (sock.send(timestamp_request(seq, utc_ms()), 0,
	              { family: socket.AF_INET, address: r.addr }) != null) {
		r.sent++;
		pending[seq] = now();
	}
}

function keep(list, v, n) {
	push(list, v);
	if (length(list) > n) shift(list);
}

function mark(is_late) {
	keep(late, is_late, BLOAT_OF);
}

// A queue long enough to hold a probe past LOST_MS is the case that matters most,
// and it holds every one. A probe lost between answered ones is only lost.
let last_lost = null, held_at = 0;
function expire(t) {
	for (let n, at in pending)
		if (t - at > LOST_MS) {
			let in_a_row = last_lost != null && +n == ((last_lost + 1) & 0xffff);
			last_lost = +n;
			if (in_a_row) held_at = t;
			delete pending[n];
			mark(in_a_row);
		}
}

function on_reply() {
	for (let m = sock.recvmsg(256); m; m = sock.recvmsg(256)) {
		let d = m.data, hl = (ord(d, 0) & 15) * 4;
		if (length(d) < hl + 20 || ord(d, hl) != ICMP_TIMESTAMP_REPLY ||
		    rd16(d, hl + 4) != probe_id)
			continue;
		let r = filter(reflectors, x => x.addr == m.address?.address)[0];
		let rx = rd32(d, hl + 12);
		if (!r || (rx & 0x80000000))	// not milliseconds since midnight
			continue;
		// Also when it comes too late to be measured: a queue, not silence.
		last_reply = now();
		let n = rd16(d, hl + 6);
		if (pending[n] == null)		// already counted as lost
			continue;
		delete pending[n];
		let owd = wrap_ms(rx - rd32(d, hl + 8));
		r.base = r.base == null ? owd :
			r.base + (owd - r.base) * (owd < r.base ? BASE_FALL : BASE_RISE);
		let delta = owd - r.base, t = now();
		r.replies++;
		mark(delta > cfg.upload_delay_ms);
		push(window, [t, delta]);
		let b = 0;
		while (b < length(HIST_LE) && delta > HIST_LE[b]) b++;
		hist[b]++;
		hist_sum += max(0, delta);
	}
}

// Many gateways do not answer ICMP timestamp requests.
function check_answers(t) {
	let silent = t - max(last_reply, watched) > NO_REPLY_MS;
	if (silent && !unanswered)
		warn(`nss-autorate: no answer to ICMP timestamp requests from ${join(', ', map(reflectors, r => r.addr)) || 'any gateway'}: the rate is not limited\n`);
	unanswered = silent;
}

function bloated() {
	return length(filter(late, x => x)) >= BLOAT_NEED;
}

// ---- rate control ----------------------------------------------------------

let devs = {};			// name -> state

function scan() {
	let seen = {};
	for (let i in nl.request(nl.const.NL80211_CMD_GET_INTERFACE, nl.const.NLM_F_DUMP) ?? [])
		if (i.iftype == NL80211_IFTYPE_STATION)
			seen[i.ifname] = +fs.readfile(`/sys/class/net/${i.ifname}/ifindex`);
	for (let name, ifindex in seen)
		if (devs[name]?.ifindex != ifindex)
			devs[name] = {
				name, ifindex, eff: cfg.eff_init, applied: 0, phy: [], bytes: [],
				achieved: 0, passed: 0, last_cut: 0, cuts: 0, raises: 0, rates: [],
				refused: false, retry_at: 0, retry_ms: 0, open: false,
				before: null,		// eff and knee ahead of the cuts, while the delay lasts
				not_ours: 0,		// until then a delay alone is no reason to cut
				knee: cfg.eff_init,	// where the queue forms, learned at each cut
			};
	for (let name in keys(devs))
		if (!seen[name])
			delete devs[name];
	if (length(devs))
		set_reflectors();
	else
		go_idle();
}

function station(name) {
	let r = nl.request(nl.const.NL80211_CMD_GET_STATION, nl.const.NLM_F_DUMP, { dev: name });
	return r?.[0];
}

function set_rate(d, kbit) {
	let t = now();
	if (t < d.retry_at)
		return;
	if (shaper_write(`${d.name} rate=${kbit}`)) {
		d.applied = kbit;
		d.open = !kbit;
		d.refused = false;
		d.retry_ms = 0;
	} else {
		if (!d.refused)
			warn(`nss-autorate: ${d.name}: the shaper refused rate ${kbit}\n`);
		d.refused = true;
		d.retry_ms = min(max(d.retry_ms * 2, RETRY_MS), RETRY_MAX_MS);
		d.retry_at = t + d.retry_ms;
	}
}

function apply(d, kbit) {
	if (d.applied && max(kbit - d.applied, d.applied - kbit) < d.applied * APPLY_DELTA)
		return;
	set_rate(d, kbit);
}

function control_name(d) {
	return d.refused ? 'refused' : d.open ? 'no_reply' : d.applied ? 'active' : 'waiting';
}

// Whether, within the samples kept, the radio sent next to nothing of what the
// shaper passed it, or the probes were held. What it achieved then says nothing
// about where a queue forms.
function held(d, t) {
	if (t - held_at < length(d.bytes) * TICK_MS)
		return true;
	for (let i = 1; i < length(d.bytes); i++) {
		let a = d.bytes[i - 1], b = d.bytes[i];
		if (b[1] - a[1] < (b[2] - a[2]) * HELD)
			return true;
	}
	return false;
}

let shaper = {};			// the last read, per device

// kbit/s over the last n samples: what the radio sent, what the shaper passed it
function rates(bytes, n) {
	let a = bytes[max(0, length(bytes) - n)], b = bytes[length(bytes) - 1];
	let ms = b[0] - a[0];
	if (ms <= 0)
		return [0, 0];
	return [(b[1] - a[1]) * 8 / ms, b[2] >= a[2] ? (b[2] - a[2]) * 8 / ms : 0];
}

function tick_dev(d, t) {
	let sta = station(d.name), st = sta?.sta_info;
	if (!st?.tx_bitrate?.bitrate32)
		return;
	if (d.bssid && d.bssid != sta.mac)
		forget_delays();
	d.bssid = sta.mac;

	keep(d.phy, st.tx_bitrate.bitrate32 * 100, 10);
	keep(d.bytes, [t, st.tx_bytes64 ?? st.tx_bytes, shaper[d.name]?.deq_bytes ?? 0], 6);

	let phy = median(d.phy);
	let second = rates(d.bytes, length(d.bytes)), last = rates(d.bytes, 3);
	d.achieved = second[0];
	d.passed = second[1];

	let load = d.applied ? d.passed / d.applied : 0;
	let alive = t - last_reply < SILENT_MS;

	// The radio's queue grows while the radio sends less than the shaper
	// passes it, and stands, with both the same, once the senders' windows
	// are full: then the shaper passes less than its rate. A late probe with
	// neither - the shaper the narrowest point, or little traffic of ours -
	// is the air being busy (the parent sending, a neighbour), which a lower
	// rate would not shorten.
	let narrowest = d.applied && last[1] >= d.applied * NARROWEST;
	let behind = d.achieved < d.passed * BEHIND;
	let late_ours = alive && bloated() && load >= LOAD_CUT &&
		(!narrowest || behind) && (behind || t >= d.not_ours);
	// A queue of ours drains once the shaper is the narrowest point. The delay
	// still there, it is the air's, and the cut only took speed: undo it.
	if (!bloated())
		d.before = null;
	else if (d.before && narrowest && !behind && t - d.last_cut >= DRAIN_MS) {
		d.eff = d.before[0];
		d.knee = d.before[1];
		d.before = null;
		d.not_ours = t + NOT_OURS_MS;
	}
	if (late_ours) {
		if (t - d.last_cut >= DOWN_REFRACTORY_MS) {
			// The newer rate as traffic starts, the older as it ends.
			let at = min(d.eff, max(last[0], d.achieved) / phy);
			d.before ??= [d.eff, d.knee];
			if (!held(d, t))
				d.knee = (d.knee + max(cfg.eff_min, at)) / 2;
			d.eff = max(cfg.eff_min, at * CUT);
			d.last_cut = t;
			d.cuts++;
		}
	} else if (alive && !bloated() && narrowest && d.eff < cfg.eff_max) {
		let gap = d.knee * KNEE_SHY - d.eff;
		d.eff = min(cfg.eff_max, d.eff + (gap > 0 ? max(STEP_UP, gap * RECOVER) : STEP_PROBE));
		d.raises++;
	}

	// A limit nothing can judge would only cost speed.
	if (unanswered) {
		if (!d.open)
			set_rate(d, 0);
		return;
	}

	let kbit = int(d.eff * phy);
	push(d.rates, [t, kbit]);
	apply(d, kbit);
}

function tick() {
	if (!length(devs))
		return;
	let t = now();
	expire(t);
	check_answers(t);
	shaper = shaper_read();
	for (let name, d in devs)
		tick_dev(d, t);
	while (length(window) && t - window[0][0] > WINDOW_S * 1000)
		shift(window);
	for (let name, d in devs)
		while (length(d.rates) && t - d.rates[0][0] > WINDOW_S * 1000)
			shift(d.rates);
}

// ---- the state file -------------------------------------------------

function write_state() {
	let sh = shaper, out = { time: time(), window_s: WINDOW_S,
		delay_ms: cfg.upload_delay_ms, reflectors: [], devices: {} };

	for (let r in reflectors)
		push(out.reflectors, { addr: r.addr, base_ms: r.base, sent: r.sent, replies: r.replies });
	out.owd_delta_ms = quantiles(map(window, x => x[1]));
	let cum = 0;
	out.owd_hist = { le: HIST_LE, counts: map(hist, c => (cum += c)), sum_ms: hist_sum };

	for (let name, d in devs) {
		// A tree the firmware dropped with its interface is rebuilt here.
		if ((d.applied || d.open) && !sh[name]) {
			d.applied = 0;
			d.open = false;
			if (!unanswered)
				apply(d, int(d.eff * (median(d.phy) ?? 0)) || 1000);
		}
		let applied = map(d.rates, x => x[1]), rq = quantiles(applied);
		out.devices[name] = {
			state: control_name(d), rate_kbit: d.applied, phy_kbit: median(d.phy), eff: d.eff,
			achieved_kbit: int(d.achieved), passed_kbit: int(d.passed),
			cuts: d.cuts, raises: d.raises,
			rate_min_kbit: applied[0],
			rate_p50_kbit: rq?.p50, rate_max_kbit: rq?.max,
			shaper: sh[name],
		};
	}

	let tmp = cfg.state + '.tmp';
	fs.writefile(tmp, sprintf('%J\n', out));
	fs.rename(tmp, cfg.state);
}

function shutdown() {
	for (let name, d in devs)
		shaper_write(`${name} off`);
	uloop.end();
}

uloop.init();
scan();
uloop.handle(sock, on_reply, uloop.ULOOP_READ);
uloop.interval(PROBE_MS, probe);
uloop.interval(TICK_MS, tick);
uloop.interval(SCAN_MS, scan);
uloop.interval(STATE_MS, write_state);
uloop.signal('TERM', shutdown);
uloop.signal('INT', shutdown);
uloop.run();
