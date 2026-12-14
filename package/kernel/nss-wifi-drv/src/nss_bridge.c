// SPDX-License-Identifier: GPL-2.0-only
/* Giving the firmware a connection the bridge forwards between a radio and a
 * port.
 *
 * The kernel has no flow table for bridged traffic, and the firmware has no
 * MAC forwarder: it carries a bridged connection as a 5-tuple rule that
 * changes neither addresses nor TTL. So the connection is learned here, from
 * bridge conntrack and the frames the bridge forwards: each direction gives
 * the port it arrives on and the address it is sent to, and once both
 * directions are known the rule is pushed from process context.
 *
 * A pushed connection stops reaching conntrack, so the firmware's traffic
 * reports keep the entry alive. The rule goes when the entry dies, when the
 * firmware reports it idle, when a port leaves the firmware, and when the
 * bridge learns an end station's address on a different port.
 *
 * Bridge conntrack tracks what the bridge forwards in a zone of its own. In
 * the zone routing uses, a connection the bridge forwards and that comes
 * back to be routed (a gateway on the LAN that sends it back to this box's
 * address) would find the entry the bridge confirmed, and NAT would never
 * bind.
 */

#include <linux/etherdevice.h>
#include <linux/hashtable.h>
#include <linux/if_bridge.h>
#include <linux/if_vlan.h>
#include <linux/netfilter.h>
#include <linux/netfilter_bridge.h>
#include <linux/netfilter_ipv4.h>
#include <linux/rtnetlink.h>
#include <linux/spinlock.h>
#include <linux/workqueue.h>
#include <net/netfilter/nf_conntrack.h>
#include <net/netfilter/nf_conntrack_helper.h>
#include <net/netfilter/nf_conntrack_zones.h>
#include <net/switchdev.h>

#include "nss_drv.h"

#define NSS_BR_MAX_PRIORITY	15
#define NSS_BR_IDLE		(30 * HZ)
/* ponytail: a memory bound, not the firmware's table size */
#define NSS_BR_MAX		1024
/* Without zones every bridged connection lands in the zone routing uses. */
#if !IS_ENABLED(CONFIG_NF_CONNTRACK_ZONES)
#error "bridged offload needs CONFIG_NF_CONNTRACK_ZONES"
#endif
#define NSS_BR_ZONE		U16_MAX

enum nss_br_state {
	NSS_BR_LEARN,
	NSS_BR_READY,		/* both directions known, not yet pushed */
	NSS_BR_PUSHED,
	NSS_BR_SKIP,		/* not offloaded for the life of the entry */
};

enum nss_br_why {
	NSS_BR_PORT,		/* a port the firmware does not own */
	NSS_BR_VLAN,
	NSS_BR_CT,		/* translated or helped */
	NSS_BR_FULL,
	NSS_BR_FIRMWARE,
	NSS_BR_PRIO,		/* marked by the WLAN driver, frame by frame */
	NSS_BR_DYING,
	NSS_BR_IDLE_DROP,
	NSS_BR_MOVED,
	NSS_BR_GONE,		/* a port left the firmware */
	NSS_BR_WHY_MAX,
};

static const char *const nss_br_why_name[] = {
	"port", "vlan", "ct", "full", "firmware", "prio",
	"dying", "idle", "moved", "gone",
};

struct nss_br_conn {
	struct hlist_node hnode;
	struct rcu_head rcu;
	struct list_head todo;
	struct nf_conn *ct;
	struct nss_flow_br_dir dir[IP_CT_DIR_MAX];
	int ifindex[IP_CT_DIR_MAX];
	int br_ifindex[IP_CT_DIR_MAX];
	/* A VLAN on a bridge: that bridge, and the port of it behind which the
	 * end station is, once the rule is pushed.
	 */
	int inner_br[IP_CT_DIR_MAX];
	int inner_ifindex[IP_CT_DIR_MAX];
	u8 smac[IP_CT_DIR_MAX][ETH_ALEN];
	u8 seen;
	u8 state;
	bool moved;
	u32 priority;
	u32 frames;		/* seen while learning */
	u32 timeout;
	unsigned long used;
};

static DEFINE_HASHTABLE(nss_br_tbl, 8);
static DEFINE_SPINLOCK(nss_br_lock);
static struct nss_core *nss_br_core;
static struct nf_conn *nss_br_tmpl;
static u32 nss_br_n, nss_br_pushed, nss_br_why[NSS_BR_WHY_MAX];

static void nss_br_gc(struct work_struct *work);
static DECLARE_DELAYED_WORK(nss_br_work, nss_br_gc);

static struct nss_br_conn *nss_br_find(const struct nf_conn *ct)
{
	struct nss_br_conn *e;

	hash_for_each_possible_rcu(nss_br_tbl, e, hnode, (unsigned long)ct)
		if (e->ct == ct)
			return e;

	return NULL;
}

/* The device a bridge port stands on, and the tag a VLAN port adds to it.
 * NULL for a tag on a tag: the rule carries one per side.
 */
static struct net_device *nss_br_real(struct net_device *dev, u16 *vid,
				      u16 *vtpid)
{
	*vid = 0;
	*vtpid = 0;
	if (!is_vlan_dev(dev))
		return dev;

	*vid = vlan_dev_vlan_id(dev);
	*vtpid = ntohs(vlan_dev_vlan_proto(dev));
	dev = vlan_dev_real_dev(dev);

	return is_vlan_dev(dev) ? NULL : dev;
}

/* A VLAN on a bridge stands on whichever of the bridge's ports the end station
 * is behind. Only the bridge's table says which, and it is read under RTNL, so
 * the port is looked up when the rule is pushed.
 */
#define NSS_BR_BEHIND_BRIDGE	(-EXDEV)
#define NSS_BR_ELSEWHERE	(NSS_BR_WHY_MAX + 1)

static bool nss_br_trace;
module_param_named(br_trace, nss_br_trace, bool, 0644);
MODULE_PARM_DESC(br_trace, "log why a bridged connection is refused a port");

/* A call's first frames can go out before the station gives it a priority, and
 * the firmware would then carry the rest unseen.
 */
static uint nss_br_udp_hold = 128;
module_param_named(br_udp_hold, nss_br_udp_hold, uint, 0644);
MODULE_PARM_DESC(br_udp_hold, "frames of a bridged UDP connection the host forwards first");

/* The priority the WLAN driver leaves on a frame whose DSCP it wrote. */
static bool nss_br_prio(const struct sk_buff *skb)
{
	return skb->priority >= 256 && skb->priority <= 263;
}

static int nss_br_ifnum(struct net_device *dev, u32 *mtu)
{
	if (netif_is_bridge_master(dev)) {
		*mtu = dev->mtu;
		/* A filtering bridge tags per port, which the rule cannot follow. */
		return br_vlan_enabled(dev) ? -EOPNOTSUPP : NSS_BR_BEHIND_BRIDGE;
	}

	return nss_flow_ifnum(nss_br_core, dev->ifindex, mtu);
}

/* Why this frame's connection cannot be offloaded, or NSS_BR_WHY_MAX. */
static int nss_br_check(struct sk_buff *skb, const struct nf_conn *ct,
			const struct nf_hook_state *state,
			struct nss_flow_br_dir *in)
{
	struct net_device *rin, *rout;
	u16 vid, vtpid;
	int ifnum;
	u32 mtu;

	if (ct->status & IPS_NAT_MASK || nfct_help(ct))
		return NSS_BR_CT;
	/* A bridge forwarding a frame still tagged carries a VLAN it does not
	 * know of, flooded to it from the VLAN's own bridge on top; the rule
	 * comes from the frames that bridge forwards.
	 */
	if (skb_vlan_tag_present(skb)) {
		if (nss_br_trace)
			pr_info_ratelimited("nss-br: tag %#x %s -> %s\n",
					    skb_vlan_tag_get(skb), state->in->name,
					    state->out->name);
		return NSS_BR_ELSEWHERE;
	}
	/* A VLAN port is its device with the tag the rule then carries. */
	rin = nss_br_real(state->in, &in->vid, &in->vtpid);
	rout = nss_br_real(state->out, &vid, &vtpid);
	if (!rin || !rout) {
		if (nss_br_trace)
			pr_info_ratelimited("nss-br: tag on tag %s -> %s\n",
					    state->in->name, state->out->name);
		return NSS_BR_VLAN;
	}
	in->ifnum = nss_br_ifnum(rin, &in->mtu);
	ifnum = nss_br_ifnum(rout, &mtu);
	/* A direction's egress is the other's ingress, so a copy flooded to a
	 * port the firmware cannot use says nothing about the connection.
	 */
	if ((in->ifnum >= 0 || in->ifnum == NSS_BR_BEHIND_BRIDGE) &&
	    ifnum < 0 && ifnum != NSS_BR_BEHIND_BRIDGE)
		return NSS_BR_ELSEWHERE;
	if ((in->ifnum < 0 && in->ifnum != NSS_BR_BEHIND_BRIDGE) ||
	    (ifnum < 0 && ifnum != NSS_BR_BEHIND_BRIDGE)) {
		if (nss_br_trace)
			pr_info_ratelimited("nss-br: port %s(%s)=%d -> %s(%s)=%d\n",
					    state->in->name, rin->name, in->ifnum,
					    state->out->name, rout->name, ifnum);
		return NSS_BR_PORT;
	}
	/* The bridge forwards no more than the port takes, and a VLAN port
	 * may take less than the device under it.
	 */
	in->mtu = min(in->mtu, state->in->mtu);

	return NSS_BR_WHY_MAX;
}

static unsigned int nss_br_hook(void *priv, struct sk_buff *skb,
				const struct nf_hook_state *state)
{
	struct nss_flow_br_dir in = {};
	struct net_device *rin, *rout, *master;
	enum ip_conntrack_info ctinfo;
	u16 vid, vtpid;
	struct nss_br_conn *e;
	struct nf_conn *ct;
	bool kick = false;
	int dir, why;
	u8 proto;

	ct = nf_ct_get(skb, &ctinfo);
	if (!ct || !is_unicast_ether_addr(eth_hdr(skb)->h_dest))
		return NF_ACCEPT;

	e = nss_br_find(ct);
	if (e && READ_ONCE(e->state) != NSS_BR_LEARN)
		return NF_ACCEPT;

	/* Wired to wired is the switch's; a VLAN port is as wireless as the
	 * device under it.
	 */
	rin = nss_br_real(state->in, &vid, &vtpid);
	rout = nss_br_real(state->out, &vid, &vtpid);
	if ((!rin || !rin->ieee80211_ptr) && (!rout || !rout->ieee80211_ptr))
		return NF_ACCEPT;

	/* A UDP sender may fall silent once the reply starts, so its
	 * direction is learned before there is one.
	 */
	proto = nf_ct_protonum(ct);
	if (proto != IPPROTO_UDP &&
	    (proto != IPPROTO_TCP ||
	     READ_ONCE(ct->proto.tcp.state) != TCP_CONNTRACK_ESTABLISHED))
		return NF_ACCEPT;

	why = nss_br_check(skb, ct, state, &in);
	dir = CTINFO2DIR(ctinfo);

	spin_lock_bh(&nss_br_lock);

	e = nss_br_find(ct);
	if (!e) {
		if (nss_br_n >= NSS_BR_MAX) {
			nss_br_why[NSS_BR_FULL]++;
			goto out;
		}
		e = kzalloc(sizeof(*e), GFP_ATOMIC);
		if (!e)
			goto out;
		nf_conntrack_get(&ct->ct_general);
		e->ct = ct;
		hash_add_rcu(nss_br_tbl, &e->hnode, (unsigned long)ct);
		nss_br_n++;
	}

	if (e->state != NSS_BR_LEARN || why == NSS_BR_ELSEWHERE)
		goto out;

	if (why == NSS_BR_WHY_MAX && nss_br_prio(skb))
		why = NSS_BR_PRIO;
	if (why != NSS_BR_WHY_MAX) {
		nss_br_why[why]++;
		WRITE_ONCE(e->state, NSS_BR_SKIP);
		goto out;
	}

	ether_addr_copy(in.dmac, eth_hdr(skb)->h_dest);
	e->dir[dir] = in;
	e->ifindex[dir] = state->in->ifindex;
	master = netdev_master_upper_dev_get_rcu(state->in);
	e->br_ifindex[dir] = master ? master->ifindex : 0;
	e->inner_br[dir] = in.ifnum == NSS_BR_BEHIND_BRIDGE ? rin->ifindex : 0;
	ether_addr_copy(e->smac[dir], eth_hdr(skb)->h_source);
	if (dir == IP_CT_DIR_ORIGINAL)
		e->priority = min_t(u32, skb->priority, NSS_BR_MAX_PRIORITY);
	e->seen |= BIT(dir);
	e->frames++;
	if (e->seen == (BIT(IP_CT_DIR_ORIGINAL) | BIT(IP_CT_DIR_REPLY)) &&
	    (proto != IPPROTO_UDP || e->frames >= READ_ONCE(nss_br_udp_hold))) {
		smp_store_release(&e->state, NSS_BR_READY);
		kick = true;
	}

out:
	spin_unlock_bh(&nss_br_lock);

	if (kick)
		mod_delayed_work(system_dfl_wq, &nss_br_work, 0);

	return NF_ACCEPT;
}

/* A frame not addressed to the bridge itself goes to bridge conntrack with
 * the zone the bridge tracks in, as "ct zone set" would. A frame addressed to
 * it is routed or delivered, and stays in the zone routing uses; so does a
 * frame for the host that the bridge does not forward, whose entry the bridge
 * drops unconfirmed before the IP stack tracks it again.
 */
static unsigned int nss_br_zone_hook(void *priv, struct sk_buff *skb,
				     const struct nf_hook_state *state)
{
	if (skb->pkt_type == PACKET_HOST || skb_nfct(skb))
		return NF_ACCEPT;
	if (skb->protocol != htons(ETH_P_IP) &&
	    skb->protocol != htons(ETH_P_IPV6))
		return NF_ACCEPT;

	nf_conntrack_get(&nss_br_tmpl->ct_general);
	nf_ct_set(skb, nss_br_tmpl, IP_CT_NEW);

	return NF_ACCEPT;
}

static const struct nf_hook_ops nss_br_ops[] = {
	{
		.hook		= nss_br_zone_hook,
		.pf		= NFPROTO_BRIDGE,
		.hooknum	= NF_BR_PRE_ROUTING,
		.priority	= NF_IP_PRI_CONNTRACK - 1,
	},
	{
		.hook		= nss_br_hook,
		.pf		= NFPROTO_BRIDGE,
		.hooknum	= NF_BR_FORWARD,
		.priority	= NF_BR_PRI_LAST,
	},
};

/* As xt_CT's: marked confirmed so that a frame bridge conntrack does not
 * track is not confirmed with it.
 */
static struct nf_conn *nss_br_tmpl_alloc(void)
{
	struct nf_conntrack_zone zone;
	struct nf_conn *tmpl;

	nf_ct_zone_init(&zone, NSS_BR_ZONE, NF_CT_DEFAULT_ZONE_DIR, 0);
	tmpl = nf_ct_tmpl_alloc(&init_net, &zone, GFP_KERNEL);
	if (tmpl)
		__set_bit(IPS_CONFIRMED_BIT, &tmpl->status);

	return tmpl;
}

/* An end station seen on another port: whatever the firmware still sends to
 * the old one is lost.
 */
static int nss_br_fdb_event(struct notifier_block *nb, unsigned long event,
			    void *ptr)
{
	struct switchdev_notifier_fdb_info *fi = ptr;
	struct net_device *dev = switchdev_notifier_info_to_dev(ptr);
	struct net_device *master;
	struct nss_br_conn *e;
	bool kick = false;
	int bkt, d;

	if (event != SWITCHDEV_FDB_ADD_TO_DEVICE || fi->is_local)
		return NOTIFY_DONE;

	rcu_read_lock();
	master = netdev_master_upper_dev_get_rcu(dev);
	spin_lock_bh(&nss_br_lock);
	hash_for_each(nss_br_tbl, bkt, e, hnode) {
		for (d = 0; d < IP_CT_DIR_MAX; d++) {
			if (!(e->seen & BIT(d)) ||
			    e->ifindex[d] == dev->ifindex ||
			    !ether_addr_equal(e->smac[d], fi->addr))
				continue;
			/* The bridge under a VLAN port learning the station:
			 * a move only off the port the rule was pushed for.
			 */
			if (e->inner_br[d] && master &&
			    master->ifindex == e->inner_br[d] &&
			    (!READ_ONCE(e->inner_ifindex[d]) ||
			     READ_ONCE(e->inner_ifindex[d]) == dev->ifindex))
				continue;
			WRITE_ONCE(e->moved, true);
			kick = true;
		}
	}
	spin_unlock_bh(&nss_br_lock);
	rcu_read_unlock();

	if (kick)
		mod_delayed_work(system_dfl_wq, &nss_br_work, 0);

	return NOTIFY_DONE;
}

static struct notifier_block nss_br_nb = {
	.notifier_call = nss_br_fdb_event,
};

static void nss_br_free(struct nss_br_conn *e)
{
	spin_lock_bh(&nss_br_lock);
	hash_del_rcu(&e->hnode);
	nss_br_n--;
	spin_unlock_bh(&nss_br_lock);

	nf_ct_put(e->ct);
	kfree_rcu(e, rcu);
}

/* The port behind a bridge each such direction arrives on, from the bridge's
 * table: false while RTNL is busy (the next pass tries again), and the entry is
 * skipped once there is no port the firmware can use.
 */
static bool nss_br_resolve(struct nss_br_conn *e)
{
	struct net_device *br, *port;
	struct nss_flow_br_dir *in;
	int d, ifnum;
	u32 mtu;

	for (d = 0; d < IP_CT_DIR_MAX; d++) {
		in = &e->dir[d];
		if (in->ifnum != NSS_BR_BEHIND_BRIDGE)
			continue;
		if (!rtnl_trylock())
			return false;
		port = NULL;
		ifnum = -ENODEV;
		br = __dev_get_by_index(&init_net, e->inner_br[d]);
		if (br && netif_is_bridge_master(br) && !br_vlan_enabled(br))
			port = br_fdb_find_port(br, e->smac[d], 0);
		if (port)
			ifnum = nss_flow_ifnum(nss_br_core, port->ifindex, &mtu);
		if (ifnum >= 0) {
			in->ifnum = ifnum;
			in->mtu = min3(in->mtu, mtu, port->mtu);
			WRITE_ONCE(e->inner_ifindex[d], port->ifindex);
		}
		rtnl_unlock();
		if (ifnum < 0) {
			if (nss_br_trace)
				pr_info_ratelimited("nss-br: behind %s mac %pM port %s ifnum %d\n",
						    br ? br->name : "?", e->smac[d],
						    port ? port->name : "-", ifnum);
			nss_br_why[NSS_BR_PORT]++;
			WRITE_ONCE(e->state, NSS_BR_SKIP);
			return false;
		}
	}

	return true;
}

static void nss_br_push(struct nss_br_conn *e)
{
	if (!nss_br_resolve(e))
		return;

	e->timeout = nf_ct_expires(e->ct);
	if (nss_flow_br_add(e->ct, e->dir, e->priority)) {
		nss_br_why[NSS_BR_FIRMWARE]++;
		WRITE_ONCE(e->state, NSS_BR_SKIP);
		return;
	}

	e->used = jiffies;
	nss_br_pushed++;
	WRITE_ONCE(e->state, NSS_BR_PUSHED);
}

/* Whether the bridge port a direction entered by is still a port of the same
 * bridge and stands on the device, tag and MTU its rule was built with: a VLAN
 * port is resolved as nss_br_check() did, as the firmware knows only the
 * device under it.
 */
static bool nss_br_port_same(const struct nss_br_conn *e, int d)
{
	const struct nss_flow_br_dir *dir = &e->dir[d];
	struct net_device *port, *master, *inner, *dev = NULL;
	u32 port_mtu = 0, mtu;
	int real = 0;
	u16 vid, vtpid;

	rcu_read_lock();
	port = dev_get_by_index_rcu(&init_net, e->ifindex[d]);
	master = port ? netdev_master_upper_dev_get_rcu(port) : NULL;
	if (master && netif_is_bridge_port(port) &&
	    master->ifindex == e->br_ifindex[d]) {
		dev = nss_br_real(port, &vid, &vtpid);
		port_mtu = port->mtu;
	}
	/* Behind a VLAN on a bridge: the port of that bridge the rule was
	 * pushed for, still one of its ports.
	 */
	if (dev && e->inner_br[d]) {
		inner = dev->ifindex == e->inner_br[d] ?
			dev_get_by_index_rcu(&init_net, e->inner_ifindex[d]) : NULL;
		if (inner && netdev_master_upper_dev_get_rcu(inner) == dev) {
			port_mtu = min3(port_mtu, dev->mtu, inner->mtu);
			dev = inner;
		} else {
			dev = NULL;
		}
	}
	if (dev && vid == dir->vid && vtpid == dir->vtpid)
		real = dev->ifindex;
	rcu_read_unlock();

	return real && nss_flow_ifnum(nss_br_core, real, &mtu) == dir->ifnum &&
	       min(mtu, port_mtu) == dir->mtu;
}

/* What one pushed connection needs: a refreshed entry while the firmware
 * reports traffic, or the reason it goes.
 */
static int nss_br_keep(struct nss_br_conn *e)
{
	unsigned long used;
	int d;

	for (d = 0; d < IP_CT_DIR_MAX; d++)
		if (!nss_br_port_same(e, d))
			return NSS_BR_GONE;

	used = nss_flow_br_used(e->ct);
	if (!used)
		return NSS_BR_GONE;
	if (used != e->used) {
		e->used = used;
		nf_ct_refresh(e->ct, e->timeout);
	}
	if (time_after(jiffies, e->used + NSS_BR_IDLE))
		return NSS_BR_IDLE_DROP;

	return NSS_BR_WHY_MAX;
}

static void nss_br_tend(struct nss_br_conn *e)
{
	u8 state = smp_load_acquire(&e->state);
	int why = NSS_BR_WHY_MAX;

	if (nf_ct_is_dying(e->ct))
		why = NSS_BR_DYING;
	else if (READ_ONCE(e->moved))
		why = NSS_BR_MOVED;
	else if (state == NSS_BR_READY)
		nss_br_push(e);
	else if (state == NSS_BR_PUSHED)
		why = nss_br_keep(e);

	if (why == NSS_BR_WHY_MAX)
		return;

	if (state == NSS_BR_PUSHED) {
		nss_flow_br_del(e->ct);
		nss_br_why[why]++;
	}
	nss_br_free(e);
}

/* Only this work and the stop path free entries, so the list it collects
 * stays valid after the lock is dropped.
 */
static void nss_br_gc(struct work_struct *work)
{
	struct nss_br_conn *e, *n;
	LIST_HEAD(todo);
	int bkt;

	spin_lock_bh(&nss_br_lock);
	hash_for_each(nss_br_tbl, bkt, e, hnode)
		list_add_tail(&e->todo, &todo);
	spin_unlock_bh(&nss_br_lock);

	list_for_each_entry_safe(e, n, &todo, todo)
		nss_br_tend(e);

	queue_delayed_work(system_dfl_wq, &nss_br_work, HZ);
}

/* Bridged offload is optional: without bridge conntrack the core runs
 * without it.
 */
void nss_bridge_start(struct nss_core *core)
{
	int ret;

	if (nss_br_core)
		return;

	ret = nf_ct_netns_get(&init_net, NFPROTO_BRIDGE);
	if (ret) {
		dev_info(core->dev, "no bridge conntrack, bridged offload off: %d\n",
			 ret);
		return;
	}

	nss_br_tmpl = nss_br_tmpl_alloc();
	if (!nss_br_tmpl) {
		ret = -ENOMEM;
		goto put;
	}

	nss_br_core = core;
	ret = nf_register_net_hooks(&init_net, nss_br_ops,
				    ARRAY_SIZE(nss_br_ops));
	if (ret)
		goto free;
	ret = register_switchdev_notifier(&nss_br_nb);
	if (ret)
		goto unhook;

	queue_delayed_work(system_dfl_wq, &nss_br_work, HZ);

	return;

unhook:
	nf_unregister_net_hooks(&init_net, nss_br_ops, ARRAY_SIZE(nss_br_ops));
free:
	nss_br_core = NULL;
	nf_ct_put(nss_br_tmpl);
	nss_br_tmpl = NULL;
put:
	nf_ct_netns_put(&init_net, NFPROTO_BRIDGE);
	dev_warn(core->dev, "bridged offload off: %d\n", ret);
}

/* The core is down, so its rules are already gone with it. */
void nss_bridge_stop(void)
{
	struct nss_br_conn *e;
	struct hlist_node *tmp;
	int bkt;

	if (!nss_br_core)
		return;

	nf_unregister_net_hooks(&init_net, nss_br_ops, ARRAY_SIZE(nss_br_ops));
	unregister_switchdev_notifier(&nss_br_nb);
	cancel_delayed_work_sync(&nss_br_work);

	hash_for_each_safe(nss_br_tbl, bkt, tmp, e, hnode) {
		hash_del(&e->hnode);
		nf_ct_put(e->ct);
		kfree(e);
	}
	nss_br_n = 0;

	nss_br_core = NULL;
	/* Frames still holding the template keep it until they are freed. */
	nf_ct_put(nss_br_tmpl);
	nss_br_tmpl = NULL;
	nf_ct_netns_put(&init_net, NFPROTO_BRIDGE);
}

void nss_bridge_print(struct seq_file *s)
{
	u32 cnt[NSS_BR_SKIP + 1] = {};
	struct nss_br_conn *e;
	int bkt, i;

	spin_lock_bh(&nss_br_lock);
	hash_for_each(nss_br_tbl, bkt, e, hnode)
		cnt[e->state]++;
	spin_unlock_bh(&nss_br_lock);

	seq_printf(s, "bridged on %d pushed %u entries %u learn %u ready %u active %u skip %u\n",
		   !!nss_br_core, nss_br_pushed, nss_br_n, cnt[NSS_BR_LEARN],
		   cnt[NSS_BR_READY], cnt[NSS_BR_PUSHED], cnt[NSS_BR_SKIP]);
	seq_puts(s, "bridged rejected");
	for (i = 0; i < NSS_BR_WHY_MAX; i++) {
		if (i == NSS_BR_DYING)
			seq_puts(s, "\nbridged removed");
		seq_printf(s, " %s %u", nss_br_why_name[i], nss_br_why[i]);
	}
	seq_putc(s, '\n');
}
