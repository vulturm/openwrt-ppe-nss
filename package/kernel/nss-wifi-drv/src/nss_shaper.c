// SPDX-License-Identifier: GPL-2.0-only
/* The firmware's own queue management, ahead of a radio's virtual device.
 *
 * A connection the firmware forwards never meets a Linux qdisc, and a radio
 * holds as many frames as it has transmit descriptors, so a saturated link
 * queues behind them where nothing manages the queue. The firmware's
 * interface shaper is the queue it does manage. Each shaped device gets
 *
 *	tbl (root) -> fq_codel (default)
 *
 * built with the messages nss_qdisc sends for nsstbl over nssfq_codel. The
 * token bucket keeps the rate just below what the link carries, so the
 * standing queue forms in fq_codel, which keeps it short and keeps a sparse
 * flow from waiting behind a bulk one; at rate 0 the bucket is bypassed and
 * fq_codel sees a queue only once the descriptors run out. The rate is the
 * caller's to set and to keep changing: a link's capacity moves with its
 * signal, and the rate is set from what the link is seen to carry.
 *
 * debugfs "shaper", one command per write:
 *	<dev> [rate=<kbit>] [burst=<bytes>] [target=<us>] [interval=<us>]
 *	      [limit=<packets>] [flows=<n>] [quantum=<bytes>] [ecn=0|1]
 *		builds the tree, or changes the rate of one already built
 *	<dev> off
 *	<dev>:in ...
 *		the same for what a station interface receives. The queue ahead of
 *		it is at the access point, out of reach, and stays short only while
 *		this shaper is the narrower of the two. A tree in place takes a new
 *		rate or burst; for anything else it has to be taken off first.
 * and a read gives one line per tree, its statistics fetched first.
 */

#include <linux/debugfs.h>
#include <linux/dma-mapping.h>
#include <linux/math64.h>
#include <linux/netdevice.h>
#include <linux/seq_file.h>
#include <linux/slab.h>
#include <linux/uaccess.h>

#include "nss_drv.h"

#define NSS_IF_ISHAPER_ASSIGN		6
#define NSS_IF_ISHAPER_UNASSIGN		8
#define NSS_IF_ISHAPER_CONFIG		10

#define NSS_SHAPER_ALLOC_SHAPER_NODE	0
#define NSS_SHAPER_FREE_SHAPER_NODE	1
#define NSS_SHAPER_SET_DEFAULT		2
#define NSS_SHAPER_SET_ROOT		3
#define NSS_SHAPER_STATS_SYNC_MANY	4
#define NSS_SHAPER_NODE_ATTACH		5
#define NSS_SHAPER_NODE_CHANGE_PARAM	7
#define NSS_SHAPER_NODE_MEM_REQ		10

#define NSS_SHAPER_NODE_TYPE_CODEL	1
#define NSS_SHAPER_NODE_TYPE_TBL	5

/* The handles tc would give 1: and 10: */
#define NSS_SHAPER_TAG_TBL		0x10000
#define NSS_SHAPER_TAG_CODEL		0x100000

#define NSS_SHAPER_MAX			8
#define NSS_SHAPER_MIN_FLOWS		64

struct nss_shaper_rate_param {
	u32 rate;		/* bytes per second */
	u32 burst;
	u32 max_size;
	u8 short_circuit;
	u8 pad[3];
};

struct nss_shaper_codel_param {
	s32 qlen_max;
	u16 interval;		/* ms */
	u16 target;		/* ms */
	u16 mtu;
	u16 reserved;
	u32 flows;
	u32 flows_mem;
	u32 flows_mem_sz;
	u32 quantum;
	u32 ecn;
};

struct nss_shaper_stats_delta {
	u32 enqueued_bytes;
	u32 enqueued_packets;
	u32 enqueued_bytes_dropped;
	u32 enqueued_packets_dropped;
	u32 dequeued_bytes;
	u32 dequeued_packets;
	u32 dequeued_bytes_dropped;
	u32 dequeued_packets_dropped;
	u32 queue_overrun;
	u32 unused[4];
};

struct nss_shaper_node_stats {
	u32 qos_tag;
	u32 qlen_bytes;
	u32 qlen_packets;
	u32 unused[4];
	struct nss_shaper_stats_delta delta;
	u32 codel_sq_peak_dequeued_ms;	/* single queue only: stale with flows */
	u32 codel_sq_peak_dropped_ms;
	u32 fq_new_flow_cnt;		/* delta */
	u32 fq_ecn_mark_cnt;		/* delta */
	u32 fq_new_flows_len;
	u32 fq_old_flows_len;
	u32 fq_maxpacket;
};

struct nss_shaper_configure {
	u32 request_type;
	u32 response_type;
	union {
		struct {
			u32 node_type;
			u32 qos_tag;
		} alloc;
		u32 qos_tag;
		struct {
			u32 qos_tag;
			union {
				struct nss_shaper_codel_param codel;
				u32 mem_req;
				u32 child_qos_tag;
				struct {
					struct nss_shaper_rate_param cir;
					struct nss_shaper_rate_param pir;
				} tbl;
				u8 size[44];
			};
		} node;
		struct {
			u32 last_qos_tag;
			u16 size;
			u16 count;
			struct nss_shaper_node_stats stats[];
		} sync;
		u8 size[48];
	} msg;
};

struct nss_shaper_msg {
	struct nss_cmn_msg cm;
	union {
		struct {
			u32 shaper_id;
			u32 new_shaper_id;
		} assign;
		u32 unassign_id;
		struct nss_shaper_configure config;
	} msg;
};

static_assert(sizeof(struct nss_shaper_configure) == 56);
static_assert(sizeof(struct nss_shaper_node_stats) == 108);

struct nss_shaper_cfg {
	u32 rate;		/* kbit/s, 0 for none */
	u32 burst;
	u32 target;		/* us */
	u32 interval;		/* us */
	u32 limit;
	u32 flows;
	u32 quantum;
	u32 ecn;
};

/* Totals of what the firmware reports as deltas, and its last gauges. */
struct nss_shaper_totals {
	u64 enqueued_bytes;
	u64 enqueued_packets;
	u64 dequeued_bytes;
	u64 dequeued_packets;
	u64 overlimit_drops;	/* refused at enqueue: the queue was full */
	u64 codel_drops;	/* dropped at dequeue: they waited too long */
	u64 ecn_marks;
	u64 new_flows;
	u32 qlen_bytes;
	u32 qlen_packets;
	u32 flows;		/* queues holding packets */
};

/* An instance names its device by index, not by reference: the device can go
 * at any time, and its interface number with it (nss_shaper_vdev_gone()).
 */
struct nss_shaper {
	int ifindex;
	char name[IFNAMSIZ];
	u32 mtu;
	int if_num;		/* that carries the tree */
	int vdev;
	bool ingress;
	bool ready;		/* the ingress node can be handed frames */
	u32 shaper_id;
	struct nss_shaper_cfg cfg;
	void *mem;
	dma_addr_t dma;
	size_t mem_sz;
	u32 flows;		/* as many as there was memory for */
	struct nss_shaper_totals tot;
	bool assigned, tbl, codel;
};

static struct nss_shaper nss_shapers[NSS_SHAPER_MAX];
static DEFINE_MUTEX(nss_shaper_lock);
/* One command at a time. Taken first, then the Wi-Fi tables' lock, then
 * nss_shaper_lock.
 */
static DEFINE_MUTEX(nss_shaper_cmd_lock);

static const struct nss_shaper_cfg nss_shaper_defaults = {
	.burst = 0,		/* from the rate */
	.target = 5000,
	.interval = 100000,
	.limit = 2048,		/* the buffers are Wi-Fi's too */
	.flows = 1024,
	.quantum = 1514,
	.ecn = 1,
};

static int nss_shaper_tx(struct nss_core *core, struct nss_shaper_msg *m,
			 int if_num, u32 type, size_t payload, size_t room)
{
	int ret;

	m->cm.interface = if_num;
	m->cm.type = type;
	ret = nss_msg_transact(core, m, sizeof(m->cm) + payload, room);
	if (!ret && type == NSS_IF_ISHAPER_CONFIG && m->msg.config.response_type)
		ret = -EPROTO;
	/* A stopped core has been reported, and autorate asks five times a
	 * second until it runs again.
	 */
	if (ret && ret != -ENODEV)
		dev_err(core->dev, "shaper on interface %d: message %u request %u: %d (response %u)\n",
			if_num, type, m->msg.config.request_type, ret,
			m->msg.config.response_type);
	return ret;
}

static int nss_shaper_config(struct nss_core *core, struct nss_shaper_msg *m,
			     int if_num, u32 request)
{
	m->msg.config.request_type = request;
	m->msg.config.response_type = 0;
	return nss_shaper_tx(core, m, if_num, NSS_IF_ISHAPER_CONFIG,
			     sizeof(m->msg.config), sizeof(*m));
}

static int nss_shaper_node(struct nss_core *core, int if_num, u32 request,
			   u32 tag, struct nss_shaper_msg *m)
{
	m->msg.config.msg.node.qos_tag = tag;
	return nss_shaper_config(core, m, if_num, request);
}

/* The bucket holds one burst; a link that sends aggregates needs at least
 * one aggregate's worth, or the bucket paces what the radio would have sent
 * in one go. 4 ms of the rate covers the longest aggregate.
 */
static u32 nss_shaper_burst(const struct nss_shaper *s)
{
	u32 mtu = s->mtu;
	u64 burst = s->cfg.burst ?: (u64)s->cfg.rate * 1000 / 8 * 4 / 1000;

	return clamp_t(u64, burst, 4 * mtu, 4 * 1024 * 1024);
}

static int nss_shaper_set_rate(struct nss_core *core, struct nss_shaper *s)
{
	struct nss_shaper_msg m = {};
	u32 mtu = s->mtu;

	/* Bypassed or not, the firmware wants a rate and a burst. */
	m.msg.config.msg.node.tbl.cir.rate = (s->cfg.rate ?: 10000000) * (1000 / 8);
	m.msg.config.msg.node.tbl.cir.burst = nss_shaper_burst(s);
	m.msg.config.msg.node.tbl.cir.max_size = mtu;
	m.msg.config.msg.node.tbl.cir.short_circuit = !s->cfg.rate;
	m.msg.config.msg.node.tbl.pir.burst = mtu;
	m.msg.config.msg.node.tbl.pir.max_size = mtu;
	m.msg.config.msg.node.tbl.pir.short_circuit = 1;
	return nss_shaper_node(core, s->if_num, NSS_SHAPER_NODE_CHANGE_PARAM,
			       NSS_SHAPER_TAG_TBL, &m);
}

static void nss_shaper_forget(struct nss_core *core, struct nss_shaper *s)
{
	if (s->mem)
		dma_free_coherent(core->dev, s->mem_sz, s->mem, s->dma);
	memset(s, 0, sizeof(*s));
}

/* What a station interface receives passes through a node of its own, which
 * hands it on to where it was going.
 */
static int nss_shaper_ingress_msg(struct nss_core *core, int if_num, u32 type)
{
	struct {
		struct nss_cmn_msg cm;
		union {
			struct nss_if_open open;
			struct nss_if_close close;
		};
	} m = {};

	m.cm.interface = if_num;
	m.cm.type = type;
	return nss_msg_send(core, &m, sizeof(m.cm) +
			    (type == NSS_IF_OPEN ? sizeof(m.open) : sizeof(m.close)));
}

static int nss_shaper_ingress_node(struct nss_core *core)
{
	int if_num, ret;

	if_num = nss_flow_dyn_alloc(core, NSS_DYNAMIC_INTERFACE_TYPE_IGS);
	if (if_num < 0)
		return if_num;

	ret = nss_shaper_ingress_msg(core, if_num, NSS_IF_OPEN);
	if (ret) {
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_IGS, if_num);
		return ret;
	}
	return if_num;
}

/* The firmware may still use what it has not let go of: that stays, and the
 * slot with it, until the core halts.
 */
static void nss_shaper_keep(struct nss_core *core, struct nss_shaper *s)
{
	dev_warn(core->dev, "%s%s: shaper on interface %d kept until the core halts\n",
		 s->name, s->ingress ? ":in" : "", s->if_num);
	s->ifindex = -1;
	s->if_num = -1;
	s->vdev = -1;
	s->ready = false;
}

static void nss_shaper_free(struct nss_core *core, struct nss_shaper *s)
{
	struct nss_shaper_msg m = {};
	int ret = 0;

	if (s->codel)
		ret = nss_shaper_node(core, s->if_num, NSS_SHAPER_FREE_SHAPER_NODE,
				      NSS_SHAPER_TAG_CODEL, &m);
	memset(&m, 0, sizeof(m));
	if (s->tbl)
		nss_shaper_node(core, s->if_num, NSS_SHAPER_FREE_SHAPER_NODE,
				NSS_SHAPER_TAG_TBL, &m);

	memset(&m, 0, sizeof(m));
	m.msg.unassign_id = s->shaper_id;
	if (s->assigned)
		nss_shaper_tx(core, &m, s->if_num, NSS_IF_ISHAPER_UNASSIGN,
			      sizeof(u32), sizeof(m));

	/* A core that does not run is in reset. */
	if (ret && ret != -ENODEV) {
		nss_shaper_keep(core, s);
		return;
	}
	if (s->ingress) {
		nss_shaper_ingress_msg(core, s->if_num, NSS_IF_CLOSE);
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_IGS, s->if_num);
	}

	nss_shaper_forget(core, s);
}

static int nss_shaper_alloc(struct nss_core *core, int if_num, u32 type,
			    u32 tag)
{
	struct nss_shaper_msg m = {};

	m.msg.config.msg.alloc.node_type = type;
	m.msg.config.msg.alloc.qos_tag = tag;
	return nss_shaper_config(core, &m, if_num, NSS_SHAPER_ALLOC_SHAPER_NODE);
}

static int nss_shaper_build(struct nss_core *core, struct nss_shaper *s)
{
	struct nss_shaper_codel_param *p;
	struct nss_shaper_msg m = {};
	int if_num = s->if_num;
	int ret;

	m.msg.assign.shaper_id = 0;	/* any free one */
	ret = nss_shaper_tx(core, &m, if_num, NSS_IF_ISHAPER_ASSIGN,
			    sizeof(m.msg.assign), sizeof(m));
	if (ret)
		return ret;
	s->shaper_id = m.msg.assign.new_shaper_id;
	s->assigned = true;

	ret = nss_shaper_alloc(core, if_num, NSS_SHAPER_NODE_TYPE_TBL,
			       NSS_SHAPER_TAG_TBL);
	if (ret)
		return ret;
	s->tbl = true;

	memset(&m, 0, sizeof(m));
	m.msg.config.msg.qos_tag = NSS_SHAPER_TAG_TBL;
	ret = nss_shaper_config(core, &m, if_num, NSS_SHAPER_SET_ROOT);
	if (ret)
		return ret;

	ret = nss_shaper_set_rate(core, s);
	if (ret)
		return ret;

	ret = nss_shaper_alloc(core, if_num, NSS_SHAPER_NODE_TYPE_CODEL,
			       NSS_SHAPER_TAG_CODEL);
	if (ret)
		return ret;
	s->codel = true;

	memset(&m, 0, sizeof(m));
	ret = nss_shaper_node(core, if_num, NSS_SHAPER_NODE_MEM_REQ,
			      NSS_SHAPER_TAG_CODEL, &m);
	if (ret)
		return ret;

	/* One contiguous block, which a router that has run for long may not
	 * have: fewer queues share more, no shaper leaves the radio's queue.
	 */
	for (s->flows = s->cfg.flows; ; s->flows /= 2) {
		s->mem_sz = (size_t)m.msg.config.msg.node.mem_req * s->flows;
		s->mem = dma_alloc_coherent(core->dev, s->mem_sz, &s->dma,
					    GFP_KERNEL | __GFP_NOWARN);
		if (s->mem)
			break;
		if (s->flows / 2 < NSS_SHAPER_MIN_FLOWS)
			return -ENOMEM;
	}

	memset(&m, 0, sizeof(m));
	p = &m.msg.config.msg.node.codel;
	p->qlen_max = s->cfg.limit;
	p->target = s->cfg.target / 1000;
	p->interval = s->cfg.interval / 1000;
	p->mtu = s->mtu;
	p->flows = s->flows;
	p->flows_mem = s->dma;
	p->flows_mem_sz = s->mem_sz;
	p->quantum = s->cfg.quantum;
	p->ecn = s->cfg.ecn;
	ret = nss_shaper_node(core, if_num, NSS_SHAPER_NODE_CHANGE_PARAM,
			      NSS_SHAPER_TAG_CODEL, &m);
	if (ret)
		return ret;

	memset(&m, 0, sizeof(m));
	m.msg.config.msg.node.child_qos_tag = NSS_SHAPER_TAG_CODEL;
	ret = nss_shaper_node(core, if_num, NSS_SHAPER_NODE_ATTACH,
			      NSS_SHAPER_TAG_TBL, &m);
	if (ret)
		return ret;

	memset(&m, 0, sizeof(m));
	m.msg.config.msg.qos_tag = NSS_SHAPER_TAG_CODEL;
	return nss_shaper_config(core, &m, if_num, NSS_SHAPER_SET_DEFAULT);
}

/* The firmware reports deltas since its last report and gauges as of now. */
static void nss_shaper_sync(struct nss_core *core, struct nss_shaper *s)
{
	struct nss_shaper_totals *t = &s->tot;
	struct nss_shaper_msg *m;
	size_t room = NSS_EMPTY_BUFFER_SIZE;
	u32 n, max, i;

	m = kzalloc(room, GFP_KERNEL);
	if (!m)
		return;

	m->msg.config.request_type = NSS_SHAPER_STATS_SYNC_MANY;
	m->msg.config.msg.sync.size = room;
	if (nss_shaper_tx(core, m, s->if_num, NSS_IF_ISHAPER_CONFIG,
			  sizeof(m->msg.config), room))
		goto out;

	max = (room - offsetof(struct nss_shaper_msg, msg.config.msg.sync.stats)) /
	      sizeof(struct nss_shaper_node_stats);
	n = min_t(u32, m->msg.config.msg.sync.count, max);

	for (i = 0; i < n; i++) {
		const struct nss_shaper_node_stats *st = &m->msg.config.msg.sync.stats[i];

		if (st->qos_tag != NSS_SHAPER_TAG_CODEL)
			continue;
		t->enqueued_bytes += st->delta.enqueued_bytes;
		t->enqueued_packets += st->delta.enqueued_packets;
		t->dequeued_bytes += st->delta.dequeued_bytes;
		t->dequeued_packets += st->delta.dequeued_packets;
		t->overlimit_drops += st->delta.enqueued_packets_dropped;
		t->codel_drops += st->delta.dequeued_packets_dropped;
		t->ecn_marks += st->fq_ecn_mark_cnt;
		t->new_flows += st->fq_new_flow_cnt;
		t->qlen_bytes = st->qlen_bytes;
		t->qlen_packets = st->qlen_packets;
		t->flows = st->fq_new_flows_len + st->fq_old_flows_len;
	}
out:
	kfree(m);
}

/* What a packet queued now waits to leave, at the rate: the firmware keeps a
 * peak sojourn only without flows, and this shaper always has them.
 */
static u64 nss_shaper_backlog_ms(const struct nss_shaper *s)
{
	if (!s->cfg.rate)
		return 0;
	return div_u64((u64)s->tot.qlen_bytes * 8, s->cfg.rate);
}

static int nss_shaper_parse(char *line, struct nss_shaper_cfg *cfg,
			    bool *rate_only)
{
	static const struct {
		const char *key;
		size_t off;
	} keys[] = {
		{ "rate", offsetof(struct nss_shaper_cfg, rate) },
		{ "burst", offsetof(struct nss_shaper_cfg, burst) },
		{ "target", offsetof(struct nss_shaper_cfg, target) },
		{ "interval", offsetof(struct nss_shaper_cfg, interval) },
		{ "limit", offsetof(struct nss_shaper_cfg, limit) },
		{ "flows", offsetof(struct nss_shaper_cfg, flows) },
		{ "quantum", offsetof(struct nss_shaper_cfg, quantum) },
		{ "ecn", offsetof(struct nss_shaper_cfg, ecn) },
	};
	char *tok, *val;
	int i;

	*rate_only = true;
	while ((tok = strsep(&line, " \t\n"))) {
		if (!*tok)
			continue;
		val = strchr(tok, '=');
		if (!val)
			return -EINVAL;
		*val++ = 0;
		for (i = 0; i < ARRAY_SIZE(keys); i++)
			if (!strcmp(tok, keys[i].key))
				break;
		if (i == ARRAY_SIZE(keys) ||
		    kstrtou32(val, 0, (u32 *)((u8 *)cfg + keys[i].off)))
			return -EINVAL;
		if (i > 1)
			*rate_only = false;
	}

	/* As the firmware holds them: ms in 16 bits, the limit signed, and a
	 * quantum fq_codel's round robin makes progress with.
	 */
	if (!cfg->flows || cfg->flows > 65536 || cfg->target < 1000 ||
	    cfg->interval < cfg->target || cfg->interval / 1000 > U16_MAX ||
	    !cfg->limit || cfg->limit > S32_MAX || cfg->quantum < 256 ||
	    cfg->rate > 10000000)
		return -EINVAL;
	return 0;
}

static struct nss_shaper *nss_shaper_find(int ifindex, bool ingress)
{
	int i;

	for (i = 0; i < NSS_SHAPER_MAX; i++)
		if (nss_shapers[i].ifindex == ifindex &&
		    nss_shapers[i].ingress == ingress)
			return &nss_shapers[i];
	return NULL;
}

/* Build the tree, or change the one in place. */
static int nss_shaper_set(struct nss_core *core, struct net_device *dev,
			  bool ingress, char *line)
{
	struct nss_shaper_cfg cfg;
	struct nss_shaper *s;
	int vdev, if_num, ret;
	bool rate_only;

	guard(mutex)(&nss_shaper_lock);

	s = nss_shaper_find(dev->ifindex, ingress);
	cfg = s ? s->cfg : nss_shaper_defaults;
	ret = nss_shaper_parse(line, &cfg, &rate_only);
	if (ret)
		return ret;

	/* A rate change is one message; anything else rebuilds the tree. */
	if (s && rate_only) {
		struct nss_shaper_cfg old = s->cfg;

		s->cfg = cfg;
		ret = nss_shaper_set_rate(core, s);
		if (ret)
			s->cfg = old;
		return ret;
	}
	if (s && ingress)
		return -EBUSY;

	vdev = nss_wifili_vdev_if_num(dev);
	if (vdev < 0)
		return vdev;
	if (ingress && !nss_wifili_vdev_is_sta(dev))
		return -EOPNOTSUPP;

	if (s)
		nss_shaper_free(core, s);
	s = nss_shaper_find(0, false);
	if (!s)
		return -ENOSPC;

	if_num = ingress ? nss_shaper_ingress_node(core) : vdev;
	if (if_num < 0)
		return if_num;

	s->ifindex = dev->ifindex;
	strscpy(s->name, dev->name);
	s->mtu = dev->mtu + ETH_HLEN;
	s->if_num = if_num;
	s->vdev = vdev;
	s->ingress = ingress;
	s->cfg = cfg;
	ret = nss_shaper_build(core, s);
	/* A device that went while the tree was built took the tree with it. */
	if (!ret && !nss_wifili_vdev_is(vdev))
		ret = -ENODEV;
	if (ret) {
		nss_shaper_free(core, s);
		return ret;
	}
	dev_info(core->dev, "%s%s: tbl %u kbit/s over fq_codel on interface %d, shaper %u, target %u us, interval %u us, limit %u, %u flows\n",
		 s->name, ingress ? ":in" : "", cfg.rate, if_num, s->shaper_id,
		 cfg.target, cfg.interval, cfg.limit, s->flows);
	return 0;
}

static int nss_shaper_off(struct nss_core *core, struct net_device *dev,
			  bool ingress)
{
	struct nss_shaper *s;
	int ret;

	if (ingress) {
		scoped_guard(mutex, &nss_shaper_lock) {
			s = nss_shaper_find(dev->ifindex, true);
			if (!s)
				return 0;
			s->ready = false;
		}
		/* The peers off the node before the node goes: while one may
		 * still name it, it stays, and "off" can be tried again.
		 */
		ret = nss_wifili_vdev_steer(dev);
		if (ret && ret != -ENODEV)
			return ret;
	}

	guard(mutex)(&nss_shaper_lock);
	s = nss_shaper_find(dev->ifindex, ingress);
	if (s)
		nss_shaper_free(core, s);
	return 0;
}

static int nss_shaper_command(struct nss_core *core, struct net_device *dev,
			      bool ingress, char *line)
{
	struct nss_shaper *s;
	bool steered;
	int ret;

	guard(mutex)(&nss_shaper_cmd_lock);

	if (!strcmp(line, "off"))
		return nss_shaper_off(core, dev, ingress);

	scoped_guard(mutex, &nss_shaper_lock) {
		s = nss_shaper_find(dev->ifindex, ingress);
		steered = s && s->ready;
	}
	ret = nss_shaper_set(core, dev, ingress, line);
	if (ret || !ingress || steered)
		return ret;

	scoped_guard(mutex, &nss_shaper_lock) {
		s = nss_shaper_find(dev->ifindex, true);
		if (!s)
			return -ENODEV;
		s->ready = true;
	}

	ret = nss_wifili_vdev_steer(dev);
	if (ret)
		nss_shaper_off(core, dev, true);
	return ret;
}

static ssize_t nss_shaper_write(struct file *file, const char __user *ubuf,
				size_t count, loff_t *ppos)
{
	struct nss_core *core = ((struct seq_file *)file->private_data)->private;
	char buf[256], *line, *name, *suffix;
	struct net_device *dev;
	int ret;

	if (count >= sizeof(buf))
		return -EINVAL;
	if (copy_from_user(buf, ubuf, count))
		return -EFAULT;
	buf[count] = 0;
	line = strim(buf);
	name = strsep(&line, " \t");
	line = line ? strim(line) : "";
	suffix = strrchr(name, ':');
	if (suffix && !strcmp(suffix, ":in"))
		*suffix = 0;
	else
		suffix = NULL;

	dev = dev_get_by_name(&init_net, name);
	if (!dev)
		return -ENODEV;
	ret = nss_shaper_command(core, dev, suffix, line);
	dev_put(dev);
	return ret ?: count;
}

static int nss_shaper_show(struct seq_file *sf, void *unused)
{
	struct nss_core *core = sf->private;
	int i;

	guard(mutex)(&nss_shaper_lock);
	for (i = 0; i < NSS_SHAPER_MAX; i++) {
		struct nss_shaper *s = &nss_shapers[i];
		struct nss_shaper_totals *t = &s->tot;

		if (s->ifindex <= 0)
			continue;
		nss_shaper_sync(core, s);
		seq_printf(sf, "%s%s if=%d rate=%u burst=%u target=%u interval=%u limit=%u flows=%u ecn=%u",
			   s->name, s->ingress ? ":in" : "", s->if_num, s->cfg.rate,
			   nss_shaper_burst(s), s->cfg.target, s->cfg.interval,
			   s->cfg.limit, s->flows, s->cfg.ecn);
		seq_printf(sf, " enq_bytes=%llu enq_pkts=%llu deq_bytes=%llu deq_pkts=%llu overlimit=%llu codel_drops=%llu ecn_marks=%llu new_flows=%llu",
			   t->enqueued_bytes, t->enqueued_packets,
			   t->dequeued_bytes, t->dequeued_packets,
			   t->overlimit_drops, t->codel_drops, t->ecn_marks,
			   t->new_flows);
		seq_printf(sf, " backlog_bytes=%u backlog_pkts=%u active_flows=%u backlog_ms=%llu\n",
			   t->qlen_bytes, t->qlen_packets, t->flows,
			   nss_shaper_backlog_ms(s));
	}
	return 0;
}

static int nss_shaper_open(struct inode *inode, struct file *file)
{
	return single_open(file, nss_shaper_show, inode->i_private);
}

static const struct file_operations nss_shaper_fops = {
	.owner = THIS_MODULE,
	.open = nss_shaper_open,
	.read = seq_read,
	.write = nss_shaper_write,
	.llseek = seq_lseek,
	.release = single_release,
};

void nss_shaper_debugfs(struct nss_core *core)
{
	debugfs_create_file("shaper", 0600, core->debugfs, core, &nss_shaper_fops);
}

/* The node that what @vdev receives is to be handed to, if it has one. */
int nss_shaper_ingress(int vdev)
{
	int i;

	guard(mutex)(&nss_shaper_lock);
	for (i = 0; i < NSS_SHAPER_MAX; i++)
		if (nss_shapers[i].ifindex && nss_shapers[i].ready &&
		    nss_shapers[i].vdev == vdev)
			return nss_shapers[i].if_num;
	return -ENOENT;
}

/* Also while its node is not to be handed anything more. */
bool nss_shaper_has_ingress(int vdev)
{
	int i;

	guard(mutex)(&nss_shaper_lock);
	for (i = 0; i < NSS_SHAPER_MAX; i++)
		if (nss_shapers[i].ifindex && nss_shapers[i].ingress &&
		    nss_shapers[i].vdev == vdev)
			return true;
	return false;
}

/* The device's firmware interface is about to be closed: its trees go first,
 * while the interface still answers. An ingress node that a peer may still
 * name is only put aside, for as long as the core runs.
 */
void nss_shaper_vdev_gone(struct nss_core *core, int if_num, bool steered_off)
{
	int i;

	guard(mutex)(&nss_shaper_lock);
	for (i = 0; i < NSS_SHAPER_MAX; i++) {
		struct nss_shaper *s = &nss_shapers[i];

		if (!s->ifindex || s->vdev != if_num)
			continue;
		if (s->ingress && !steered_off) {
			nss_shaper_keep(core, s);
			continue;
		}
		nss_shaper_free(core, s);
	}
}

/* A halted core took every tree with it; only the host's memory is left. */
void nss_shaper_core_gone(struct nss_core *core)
{
	int i;

	guard(mutex)(&nss_shaper_lock);
	for (i = 0; i < NSS_SHAPER_MAX; i++)
		if (nss_shapers[i].ifindex)
			nss_shaper_forget(core, &nss_shapers[i]);
}
