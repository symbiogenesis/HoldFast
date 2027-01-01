/* SPDX-License-Identifier: Apache-2.0 */
/* [Request dispatch](../rocq/handler_dispatch.v#service). The owner serializes
   entry, collection, rotations and restart. The table is fixed before use. */
struct hf_service { struct hf_pool pool; unsigned epoch; };
struct hf_key { struct hf_ticket ticket; unsigned epoch; };
struct hf_offer { struct hf_key key; unsigned cancel, environment; };
enum hf_decision { HF_NONE, HF_NOT_LIVE, HF_CANCEL_NOW, HF_TOO_LATE, HF_CLEANING };
struct hf_activity {
    enum hf_decision reply;
    unsigned count, charge, events[9];
};

enum hf_reply hf_start(struct hf_service *service, unsigned index, struct hf_key *out) {
    enum hf_reply reply = hf_bind(&service->pool, index, &out->ticket);
    if (reply == HF_ISSUED) out->epoch = service->epoch;
    return reply;
}

enum hf_reply hf_collect(struct hf_service *service, const struct hf_key *key,
                         struct hf_receipt *out) {
    if (key->epoch != service->epoch) return HF_STALE;
    return hf_take(&service->pool, key->ticket.index, &key->ticket, out);
}

/* A namespace change requires both seats to be reusable. Even an unread
   terminal result blocks it. Held storage is never reset by this routine. */
enum hf_reply hf_restart(struct hf_service *service) {
    unsigned i;
    for (i = 0; i < 2u; ++i) {
        const struct hf_slot *s = &service->pool.slots[i];
        if (s->active || s->locked) return HF_CAPACITY;
    }
    if (service->epoch >= 255u) return HF_EXHAUSTED;
    ++service->epoch;
    for (i = 0; i < 2u; ++i) service->pool.slots[i].next = 0u;
    return HF_ISSUED;
}

static unsigned hf_site(unsigned pc) {
    if (pc >= HF_ROWS || hf_code[pc][0] != 0u) return 12u;
    switch (hf_code[pc][1]) {
    case 0: case 2: case 5: case 7: case 8: case 9: return hf_code[pc][1];
    default: return 12u;
    }
}

/* An incorrect control ticket cannot suppress an ordinary activation.
   Only a matching ticket supplies any of the six cancellation answers. */
static int hf_activate(struct hf_service *service, unsigned index, const struct hf_offer *o,
                       struct hf_activity *a) {
    struct hf_slot *s = &service->pool.slots[index];
    struct hf_request *r = &s->request;
    struct hf_ticket owner;
    unsigned q, mask, before, sent;
    a->count = a->charge = 0u;
    a->reply = o->cancel ? HF_NOT_LIVE : HF_NONE;
    if (!s->active || r->done) return 0;
    q = hf_site(r->pc);
    if (q == 12u) return 1;
    sent = o->cancel && o->key.epoch == service->epoch && hf_matches(s, index, &o->key.ticket);
    if (sent) a->reply = q == 7u ? HF_CLEANING : q == 9u ? HF_TOO_LATE : HF_CANCEL_NOW;
    mask = (o->environment & 3162u) | (sent ? 933u : 0u);
    owner.index = index;
    owner.generation = s->next - 1u;
    before = r->ticks;
    do {
        if (a->count >= 9u) return 1;
        if (hf_poll(&service->pool, index, &owner, mask, &a->events[a->count]) != HF_VISITED) return 1;
        ++a->count;
    } while (!r->done && hf_site(r->pc) == 12u);
    a->charge = r->ticks - before;
    return a->charge > 14u;
}

int hf_rotation(struct hf_service *service, const struct hf_offer offers[2],
                struct hf_activity activity[2]) {
    unsigned i;
    for (i = 0; i < 2u; ++i)
        if (hf_activate(service, i, &offers[i], &activity[i])) return 1;
    return 0;
}


/* Owner-only occupancy. Held slots and idle slots with no remaining
   generations are both unavailable, with different recovery policies. */
struct hf_capacity { unsigned free, busy, held, spent; };

void hf_measure(const struct hf_service *service, struct hf_capacity *usage) {
    unsigned i;
    usage->free = usage->busy = usage->held = usage->spent = 0u;
    for (i = 0; i < 2u; ++i) {
        const struct hf_slot *s = &service->pool.slots[i];
        if (s->active) ++usage->busy;
        else if (s->locked) ++usage->held;
        else if (s->next > 255u) ++usage->spent;
        else ++usage->free;
    }
}

/* The [paired calls](../rocq/handler_batch.v#admission) require exclusive
   access and separate owner buffers. Check both seats before consuming a
   generation or writing any output. No callback runs between these steps. */
enum hf_reply hf_start_pair(struct hf_service *service, struct hf_key out[2]) {
    struct hf_capacity usage;
    unsigned i;
    hf_measure(service, &usage);
    if (usage.busy || usage.held) return HF_CAPACITY;
    if (usage.spent) return HF_EXHAUSTED;
    for (i = 0u; i < 2u; ++i)
        if (hf_start(service, i, &out[i]) != HF_ISSUED) return HF_FAULT;
    return HF_ISSUED;
}

static unsigned hf_valid_pair(const struct hf_service *service, const struct hf_key keys[2]) {
    unsigned i;
    for (i = 0u; i < 2u; ++i)
        if (keys[i].epoch != service->epoch ||
            !hf_matches(&service->pool.slots[i], i, &keys[i].ticket)) return 0u;
    return 1u;
}

/* Validate the two keys in slot order before revealing readiness. A stale
   peer or a pending request leaves even a completed receipt unread. */
enum hf_reply hf_collect_pair(struct hf_service *service, const struct hf_key keys[2],
                              struct hf_receipt out[2]) {
    unsigned i;
    if (!hf_valid_pair(service, keys)) return HF_STALE;
    for (i = 0u; i < 2u; ++i)
        if (!service->pool.slots[i].request.done) return HF_PENDING;
    for (i = 0u; i < 2u; ++i)
        if (hf_collect(service, &keys[i], &out[i]) != HF_RECEIPT) return HF_FAULT;
    return HF_RECEIPT;
}

/* [Drain both seats](../rocq/handler_drain.v#pair) at a rotation boundary.
   The serialized owner supplies independent operation answers and receives
   activities in rotation order. Always offer both keys through cleanup. */
enum hf_reply hf_drain_pair(struct hf_service *service, const struct hf_key keys[2],
                            const unsigned answers[4], struct hf_activity activity[4],
                            struct hf_receipt out[2]) {
    struct hf_offer offers[2];
    unsigned base, i;
    if (!hf_valid_pair(service, keys)) return HF_STALE;
    for (base = 0u; base < 4u; base += 2u) {
        for (i = 0u; i < 2u; ++i) {
            offers[i].key = keys[i];
            offers[i].cancel = 1u;
            offers[i].environment = answers[base + i];
        }
        if (hf_rotation(service, offers, &activity[base])) return HF_FAULT;
    }
    return hf_collect_pair(service, keys, out);
}
