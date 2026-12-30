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
