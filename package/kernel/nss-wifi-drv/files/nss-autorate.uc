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
// The radio's own queue is read instead where the WLAN firmware reports it
// (ath11k's peer statistics): the upload's rate then holds that queue at
// upload_queue_ms, and no probe decides about it.
//
// What the link brings in queues at the access point instead. A second shaper,
// "<dev>:in", is kept the narrower of the two in the same way, by the delay of
// the other direction, so the senders slow down before that queue stands.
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
const CLOCK_SLACK_MS = 3;	// one way later than the round trip: a clock was set
const PHY_LOAD = 30000;		// kbit/s received, for its PHY rate to mean something,
const PHY_SHARE = 0.5;		// or this much of the shaper's rate, when that is less
const PHY_NEED = 5;		// samples of it, before it is used
const BOTH_MS = 1000;		// both directions loaded, or not, for this long
const LOST_MS = 500;		// a probe this late counts as late, answered or not
const SILENT_MS = 3000;		// no answer at all: the reflector, not the queue
const NO_REPLY_MS = 15000;	// and after this long there is nothing to go by
const STEP_UP = 0.01;		// of the PHY rate, per tick, below the knee at least
const STEP_PROBE = 0.005;	// and past it
const RECOVER = 0.2;		// of the way back to the knee, per tick
const KNEE_SHY = 0.97;
const CUT = 0.9;
const HTT_PEER_INFO = 11;	// ath11k's number for the statistics with the queue depth
const QUEUE_MS = 100;		// between two reads of it
const QUEUE_OF = 3;		// the median of so many reads counts
const QUEUE_DRAIN_MS = 400;	// a cut takes the excess off in this time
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
	upload_delay_ms: +opt('upload_delay_ms', 25),
	upload_queue_ms: +opt('upload_queue_ms', 6),
	download_delay_ms: +opt('download_delay_ms', 15),
	eff_init: +opt('eff_init', 0.7),
	eff_min: +opt('eff_min', 0.2),
	eff_max: +opt('eff_max', 0.95),
	download: +opt('download', 1),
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
function delays(limit) {
	return {
		limit,		// ms over the baseline that count as a queue
		late: [],	// last BLOAT_OF probes: true = above the limit
		hist: map([ ...HIST_LE, 0 ], () => 0),	// the last is +Inf
		hist_sum: 0,
		window: [],	// [t, delta_ms] over WINDOW_S
	};
}
const owd = { up: delays(cfg.upload_delay_ms), down: delays(cfg.download_delay_ms) };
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
	reflectors = map(want, a => keep[a] ?? { addr: a, base: {}, replies: 0, sent: 0 });
}

// Another access point: neither its delays nor its answers so far compare.
function forget_delays() {
	for (let r in reflectors)
		r.base = {};
	pending = {};
	for (let dir, o in owd)
		o.late = [];
}

// No uplink to shape (wired, or the station gone): no probes, no stale delays.
function go_idle() {
	reflectors = [];
	for (let dir, o in owd) {
		o.late = [];
		o.window = [];
	}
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

function mark(o, is_late) {
	keep(o.late, is_late, BLOAT_OF);
}

// How far a delay is above its baseline, which follows it down fast and up slowly.
function above(base, dir, ms) {
	base[dir] = base[dir] == null ? ms :
		base[dir] + (ms - base[dir]) * (ms < base[dir] ? BASE_FALL : BASE_RISE);
	return ms - base[dir];
}

function record(o, t, delta) {
	mark(o, delta > o.limit);
	push(o.window, [t, delta]);
	let b = 0;
	while (b < length(HIST_LE) && delta > HIST_LE[b]) b++;
	o.hist[b]++;
	o.hist_sum += max(0, delta);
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
			mark(owd.up, in_a_row);
			mark(owd.down, in_a_row);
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
		let t = now(), rtt = t - pending[n];
		delete pending[n];
		let ms = {
			up: wrap_ms(rx - rd32(d, hl + 8)),
			down: wrap_ms(utc_ms() - rd32(d, hl + 16)),
		};
		let queued = above(r.base, 'rtt', rtt);
		for (let dir, o in owd) {
			let delta = above(r.base, dir, ms[dir]);
			if (delta > queued + CLOCK_SLACK_MS) {
				r.base[dir] = ms[dir] - queued;
				delta = queued;
			}
			record(o, t, delta);
		}
		r.replies++;
	}
}

// Many gateways do not answer ICMP timestamp requests.
function check_answers(t) {
	let silent = t - max(last_reply, watched) > NO_REPLY_MS;
	if (silent && !unanswered)
		warn(`nss-autorate: no answer to ICMP timestamp requests from ${join(', ', map(reflectors, r => r.addr)) || 'any gateway'}: the rate is not limited\n`);
	unanswered = silent;
}

function bloated(o) {
	return length(filter(o.late, x => x)) >= BLOAT_NEED;
}

// ---- rate control ----------------------------------------------------------

let devs = {};			// name -> { name, ifindex, up, down }

function control(node, dir) {
	return {
		node, dir, eff: cfg.eff_init, applied: 0, phy: [], ref: null, bytes: [],
		achieved: 0, passed: 0, last_cut: 0, cuts: 0, raises: 0, rates: [],
		refused: false, retry_at: 0, retry_ms: 0, open: false,
		before: null,		// eff and knee ahead of the cuts, while the delay lasts
		not_ours: 0,		// until then a delay alone is no reason to cut
		knee: cfg.eff_init,	// where the queue forms, learned at each cut
		depth: [],		// packets in the radio's queue, the last QUEUE_OF reads
		queue_ms: null,		// how long they take to send; null when not known
		queued: [],		// [t, queue_ms] over WINDOW_S
	};
}

function controls(d) {
	return d.down ? [d.up, d.down] : [d.up];
}

function scan() {
	let seen = {};
	for (let i in nl.request(nl.const.NL80211_CMD_GET_INTERFACE, nl.const.NLM_F_DUMP) ?? [])
		if (i.iftype == NL80211_IFTYPE_STATION)
			seen[i.ifname] = +fs.readfile(`/sys/class/net/${i.ifname}/ifindex`);
	for (let name, ifindex in seen)
		if (devs[name]?.ifindex != ifindex)
			devs[name] = {
				name, ifindex, up: control(name, 'up'),
				down: cfg.download ? control(`${name}:in`, 'down') : null,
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
	if (shaper_write(`${d.node} rate=${kbit}`)) {
		d.applied = kbit;
		d.open = !kbit;
		d.refused = false;
		d.retry_ms = 0;
	} else {
		if (!d.refused)
			warn(`nss-autorate: ${d.node}: the shaper refused rate ${kbit}\n`);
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

// ---- the radio's queue -----------------------------------------------------

// The statistics of one kind are read at a time, chosen per radio.
function queue_file(d, bssid) {
	let phy = trim(fs.readfile(`/sys/class/net/${d.name}/phy80211/name`) ?? '');
	let dir = `/sys/kernel/debug/ieee80211/${phy}`, kind = `${dir}/ath11k/htt_stats_type`;
	if (+trim(fs.readfile(kind) ?? '') != HTT_PEER_INFO && !fs.writefile(kind, `${HTT_PEER_INFO}\n`))
		return null;
	return `${dir}/netdev:${d.name}/stations/${bssid}/htt_peer_stats`;
}

function read_queues() {
	for (let name, d in devs) {
		if (!d.queue_file)
			continue;
		let found = match(fs.readfile(d.queue_file) ?? '', /\nqdepth_num_msdu = ([0-9]+)/g);
		if (length(found)) {
			let sum = 0;
			for (let m in found) sum += +m[1];
			keep(d.up.depth, sum, QUEUE_OF);
		} else {
			d.up.depth = [];
		}
	}
}

// How long the packets waiting take at the rate the radio sends: null when
// their number is not known.
function queue_ms(d) {
	let depth = median(d.depth);
	if (depth == null || length(d.bytes) < 2)
		return null;
	let a = d.bytes[max(0, length(d.bytes) - 3)], b = d.bytes[length(d.bytes) - 1];
	let sent = b[1] - a[1], passed = b[2] - a[2], pkts = b[3] - a[3];
	if (!depth || passed <= 0 || pkts <= 0)
		return 0;
	return sent > 0 ? min(LOST_MS, depth * (1.0 * passed / pkts) * (b[0] - a[0]) / sent) : LOST_MS;
}

let shaper = {};			// the last read, per device

// kbit/s over the last n samples: what the radio sent, or brought in, and what
// the shaper passed. The shaper's counters start over with its tree.
function rates(bytes, n) {
	let a = bytes[max(0, length(bytes) - n)], b = bytes[length(bytes) - 1];
	let ms = b[0] - a[0];
	if (ms <= 0)
		return [0, 0];
	return map([1, 2], i => max(0, b[i] - a[i]) * 8 / ms);
}

// Holds the radio's queue at upload_queue_ms: above it, the rate is what the
// radio sends less what takes the excess off; below it, up, slower when closer.
function steer_by_queue(d, t, phy, load, narrowest, sending) {
	let over = d.queue_ms - cfg.upload_queue_ms;
	if (over > 0 && load >= LOAD_CUT) {
		let at = min(d.eff, sending / phy), to = d.eff * CUT;
		if (!held(d, t)) {
			d.knee = (d.knee + max(cfg.eff_min, at)) / 2;
			to = at * (1 - min(0.5, over / QUEUE_DRAIN_MS));
		}
		d.eff = max(cfg.eff_min, min(d.eff, to));
		d.last_cut = t;
		d.cuts++;
	} else if (over <= 0 && narrowest && d.eff < cfg.eff_max) {
		let gap = d.knee * KNEE_SHY - d.eff;
		let step = gap > 0 ? max(STEP_UP, gap * RECOVER) : STEP_UP;
		d.eff = min(cfg.eff_max, d.eff - step * over / cfg.upload_queue_ms);
		d.raises++;
	}
}

function tick_dir(d, t, bitrate, sent, other) {
	let sh = shaper[d.node];

	keep(d.bytes, [t, sent ?? sh?.enq_bytes ?? 0, sh?.deq_bytes ?? 0, sh?.deq_pkts ?? 0], 6);
	let second = rates(d.bytes, length(d.bytes)), last = rates(d.bytes, 3);
	d.achieved = second[0];
	d.passed = second[1];

	// The last frame received says little on an idle link: a beacon, an ACK.
	// Until there has been a load, the other direction's PHY rate stands in.
	// The shaper itself must not keep the load below what counts as one.
	let loaded = d.applied ? min(PHY_LOAD, d.applied * PHY_SHARE) : PHY_LOAD;
	if (bitrate && (d.dir == 'up' || last[0] > loaded))
		keep(d.phy, bitrate * 100, 10);
	let phy = d.dir == 'up' || length(d.phy) >= PHY_NEED ? median(d.phy) : other;
	d.ref = phy;
	if (!phy)
		return;

	let load = d.applied ? d.passed / d.applied : 0;
	let alive = t - last_reply < SILENT_MS, late = bloated(owd[d.dir]);

	// The radio's queue grows while the radio sends less than the shaper
	// passes it, and stands, with both the same, once the senders' windows
	// are full: then the shaper passes less than its rate. A late probe with
	// neither - the shaper the narrowest point, or little traffic of ours -
	// is the air being busy (the parent sending, a neighbour), which a lower
	// rate would not shorten.
	let narrowest = d.applied && last[1] >= d.applied * NARROWEST;
	d.queue_ms = d.dir == 'up' ? queue_ms(d) : null;
	if (d.queue_ms != null)
		push(d.queued, [t, d.queue_ms]);
	let behind = d.dir == 'up' && d.achieved < d.passed * BEHIND;
	let late_ours = alive && late && load >= LOAD_CUT &&
		(!narrowest || behind) && (behind || t >= d.not_ours);
	// A queue of ours drains once the shaper is the narrowest point. The delay
	// still there, it is the air's, and the cut only took speed: undo it.
	if (!late || d.queue_ms != null)
		d.before = null;
	else if (d.dir == 'up' && d.before && narrowest && !behind && t - d.last_cut >= DRAIN_MS) {
		d.eff = d.before[0];
		d.knee = d.before[1];
		d.before = null;
		d.not_ours = t + NOT_OURS_MS;
	}
	if (d.queue_ms != null) {
		steer_by_queue(d, t, phy, load, narrowest, max(last[0], d.achieved));
	} else if (late_ours) {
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
	} else if (alive && !late && narrowest && d.eff < cfg.eff_max) {
		let gap = d.knee * KNEE_SHY - d.eff;
		d.eff = min(cfg.eff_max, d.eff + (gap > 0 ? max(STEP_UP, gap * RECOVER) : STEP_PROBE));
		d.raises++;
	}

	// A limit nothing can judge would only cost speed.
	if (unanswered && d.queue_ms == null) {
		if (!d.open)
			set_rate(d, 0);
		return;
	}

	let kbit = int(d.eff * phy);
	push(d.rates, [t, kbit]);
	apply(d, kbit);
}

// The two directions share the air. Only the upload's queue is seen to grow when
// both are loaded, and it would do all the yielding: hold the download to the
// upload's delay meanwhile.
let both = false, both_changed = 0;
function share_air(t) {
	let now_both = false;
	for (let name, d in devs)
		if (d.down?.applied && d.up.applied &&
		    d.up.passed >= d.up.applied * LOAD_CUT && d.down.passed >= d.down.applied * LOAD_CUT)
			now_both = true;
	if (now_both == both)
		both_changed = t;
	else if (t - both_changed >= BOTH_MS) {
		both = now_both;
		owd.down.limit = both ? min(cfg.upload_delay_ms, cfg.download_delay_ms) : cfg.download_delay_ms;
	}
}

function tick_dev(d, t) {
	let sta = station(d.name), st = sta?.sta_info;
	if (!st)
		return;
	if (d.bssid && d.bssid != sta.mac)
		forget_delays();
	if (cfg.upload_queue_ms && (d.bssid != sta.mac || !length(d.up.depth)))
		d.queue_file = queue_file(d, sta.mac);
	d.bssid = sta.mac;

	tick_dir(d.up, t, st.tx_bitrate?.bitrate32, st.tx_bytes64 ?? st.tx_bytes);
	if (d.down)
		tick_dir(d.down, t, st.rx_bitrate?.bitrate32, null, d.up.ref);
}

function drop_old(list, t) {
	while (length(list) && t - list[0][0] > WINDOW_S * 1000)
		shift(list);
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
	share_air(t);
	for (let dir, o in owd)
		drop_old(o.window, t);
	for (let name, d in devs)
		for (let c in controls(d)) {
			drop_old(c.rates, t);
			drop_old(c.queued, t);
		}
}

// ---- the state file -------------------------------------------------

function owd_hist(o) {
	let cum = 0;
	return { le: HIST_LE, counts: map(o.hist, c => (cum += c)), sum_ms: o.hist_sum };
}

function control_state(d) {
	let sh = shaper[d.node];

	// A tree the firmware dropped with its interface is rebuilt here.
	if ((d.applied || d.open) && !sh) {
		d.applied = 0;
		d.open = false;
		if (!unanswered)
			apply(d, int(d.eff * (d.ref ?? 0)) || 1000);
	}
	let applied = map(d.rates, x => x[1]), rq = quantiles(applied);
	return {
		state: control_name(d), rate_kbit: d.applied, phy_kbit: d.ref, eff: d.eff,
		achieved_kbit: int(d.achieved), passed_kbit: int(d.passed),
		cuts: d.cuts, raises: d.raises,
		queue_ms: quantiles(map(d.queued, x => x[1])),
		rate_min_kbit: applied[0],
		rate_p50_kbit: rq?.p50, rate_max_kbit: rq?.max,
		shaper: sh,
	};
}

function write_state() {
	let out = { time: time(), window_s: WINDOW_S,
		delay_ms: owd.up.limit, download_delay_ms: owd.down.limit, reflectors: [], devices: {} };

	for (let r in reflectors)
		push(out.reflectors, { addr: r.addr, base_ms: r.base.up, sent: r.sent, replies: r.replies });
	out.owd_delta_ms = quantiles(map(owd.up.window, x => x[1]));
	out.owd_hist = owd_hist(owd.up);
	out.owd_down_delta_ms = quantiles(map(owd.down.window, x => x[1]));
	out.owd_down_hist = owd_hist(owd.down);

	for (let name, d in devs) {
		out.devices[name] = control_state(d.up);
		if (d.down)
			out.devices[name].download = control_state(d.down);
	}

	let tmp = cfg.state + '.tmp';
	fs.writefile(tmp, sprintf('%J\n', out));
	fs.rename(tmp, cfg.state);
}

// A reply that comes while the state is put together is read late, and would
// count as a queue: wait, 200 ms at most, for a moment with no probe on its way.
function write_state_quietly(tries) {
	if (tries && length(pending))
		uloop.timer(10, () => write_state_quietly(tries - 1));
	else
		write_state();
}

function shutdown() {
	for (let name, d in devs)
		for (let c in controls(d))
			// Nobody is left to adjust a rate that stays.
			if (!shaper_write(`${c.node} off`))
				shaper_write(`${c.node} rate=0`);
	uloop.end();
}

uloop.init();
scan();
uloop.handle(sock, on_reply, uloop.ULOOP_READ);
uloop.interval(PROBE_MS, probe);
uloop.interval(TICK_MS, tick);
if (cfg.upload_queue_ms)
	uloop.interval(QUEUE_MS, read_queues);
uloop.interval(SCAN_MS, scan);
uloop.interval(STATE_MS, () => write_state_quietly(20));
uloop.signal('TERM', shutdown);
uloop.signal('INT', shutdown);
uloop.run();
