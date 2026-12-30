/* SPDX-License-Identifier: Apache-2.0 */
/* The [path oracle](handler_request_native.py#_trial) supplies expected
   events independently of the visitor's PC and the checkpoint detector. */
static unsigned hf_boundary(unsigned event) {
    switch (event) {
    case 16: case 17: case 20: case 21: case 26: case 27:
    case 30: case 31: case 32: case 33: case 34: case 35: return 1;
    default: return 0;
    }
}

static int hf_exercise(unsigned first, unsigned second, unsigned fault) {
    struct hf_service service = {0};
    struct hf_key keys[2], refused = {{9,9},9};
    struct hf_offer offers[2] = {0};
    struct hf_activity activity[2];
    struct hf_receipt receipt = {9,9,9};
    unsigned assignment[2] = {first,second};
    const struct hf_expected *paths[2] = {&hf_paths[hf_cases[first]], &hf_paths[hf_cases[second]]};
    unsigned pos[2] = {0,0};
    enum hf_decision reply[2];
    unsigned i, turn, elapsed = 0u;
    if (hf_restart(&service) != HF_ISSUED) return 39;
    for (i = 0u; i < 2u; ++i) {
        if (hf_start(&service,i,&keys[i]) != HF_ISSUED || keys[i].epoch != 1u ||
            keys[i].ticket.index != i || keys[i].ticket.generation != 0u) return 39;
    }
    for (turn = 0u; turn < 5u; ++turn) {
        unsigned begin[2];
        for (i = 0u; i < 2u; ++i) {
            const struct hf_expected *p = paths[i];
            unsigned live = pos[i] < p->length;
            unsigned e = live ? p->steps[pos[i]][0] : 0u;
            if (live && !hf_boundary(e)) return 30;
            if (hf_start(&service,i,&refused) != HF_CAPACITY || refused.epoch != 9u ||
                refused.ticket.index != 9u || refused.ticket.generation != 9u) return 30;
            offers[i].key = keys[i];
            offers[i].cancel = 1u;
            /* Supply the opposite answer at *all* control sites. */
            offers[i].environment = assignment[i] ^ 933u;
            reply[i] = HF_NOT_LIVE;
            if (live && (e & 1u)) {
                reply[i] = e == 35u ? HF_TOO_LATE : e == 31u ? HF_CLEANING : HF_CANCEL_NOW;
            } else if (live) {
                switch ((first + turn + i) % 4u) {
                case 0: offers[i].cancel = 0u; reply[i] = HF_NONE; break;
                case 1: offers[i].key.epoch = 0u; break;
                case 2: offers[i].key.ticket.index = 1u - i; break;
                default: offers[i].key.ticket.generation = 1u; break;
                }
            }
            if (live && hf_collect(&service,&keys[i],&receipt) != HF_PENDING) return 30;
            if (receipt.status != 9u || receipt.published != 9u || receipt.result != 9u) return 30;
            begin[i] = pos[i];
            if (live) {
                do { ++pos[i]; } while (pos[i] < p->length && !hf_boundary(p->steps[pos[i]][0]));
            }
        }
        if (hf_rotation(&service,offers,activity)) return 30;
        for (i = 0u; i < 2u; ++i) {
            const struct hf_expected *p = paths[i];
            const struct hf_request *r = &service.pool.slots[i].request;
            struct hf_activity *a = &activity[i];
            unsigned j, end = pos[i];
            unsigned prior = begin[i] ? p->steps[begin[i]-1u][1] : 0u;
            if (fault == 31u && offers[i].key.epoch == 0u) a->reply = HF_CANCEL_NOW;
            if (fault == 32u && a->reply == HF_TOO_LATE) a->reply = HF_CANCEL_NOW;
            if (fault == 33u && a->reply == HF_CLEANING) a->reply = HF_CANCEL_NOW;
            if (a->reply != reply[i]) {
                if (reply[i] == HF_TOO_LATE) return 32;
                if (reply[i] == HF_CLEANING) return 33;
                return 31;
            }
            if (fault == 34u && a->count == 9u) --a->count;
            if (a->count != end - begin[i] || a->count > 9u) return 34;
            for (j = 0u; j < a->count; ++j)
                if (a->events[j] != p->steps[begin[i]+j][0]) return 34;
            if (fault == 35u && a->charge == 14u) --a->charge;
            if (a->charge != p->steps[end-1u][1] - prior || a->charge > 14u) return 35;
            elapsed += a->charge + 3u;
            if (hf_compare(r,p->steps[end-1u][0],p->steps[end-1u])) return 30;
            if (r->done != (end == p->length) || (r->done && r->status != p->status)) return 30;
        }
        if (fault == 36u && turn == 4u) service.pool.slots[0].active = service.pool.slots[1].active = 0u;
        if (hf_restart(&service) != HF_CAPACITY || service.epoch != 1u) return 36;
    }
    if (elapsed != 30u + paths[0]->ticks + paths[1]->ticks || elapsed > 98u ||
        (first == 402u && second == 402u && elapsed != 98u)) return 35;
    for (i = 0u; i < 2u; ++i) {
        const struct hf_expected *p = paths[i];
        unsigned posted = p->steps[p->length-1u][6];
        if (hf_collect(&service,&keys[i],&receipt) != HF_RECEIPT ||
            receipt.status != p->status || receipt.published != posted ||
            receipt.result != posted * (HF_X + HF_Y)) return 30;
    }
    if (paths[0]->status == 4u || paths[1]->status == 4u) {
        struct hf_capacity usage;
        hf_measure(&service,&usage);
        if (usage.held != (unsigned)(paths[0]->status == 4u) + (paths[1]->status == 4u) ||
            usage.free + usage.held != 2u || usage.spent || usage.busy) return 40;
        if (fault == 37u) service.pool.slots[0].locked = service.pool.slots[1].locked = 0u;
        if (hf_restart(&service) != HF_CAPACITY || service.epoch != 1u) return 37;
    } else {
        if (hf_restart(&service) != HF_ISSUED || service.epoch != 2u) return 39;
        for (i = 0u; i < 2u; ++i) {
            struct hf_key fresh;
            if (hf_start(&service,i,&fresh) != HF_ISSUED || fresh.epoch != 2u ||
                fresh.ticket.index != i || fresh.ticket.generation != 0u) return 39;
            if (fault == 38u) keys[i].epoch = fresh.epoch;
            if (hf_collect(&service,&keys[i],&receipt) != HF_STALE) return 38;
            offers[i].key = keys[i];
            offers[i].cancel = 1u;
            offers[i].environment = 0u;
        }
        if (hf_rotation(&service,offers,activity)) return 38;
        for (i = 0u; i < 2u; ++i)
            if (activity[i].reply != HF_NOT_LIVE || activity[i].events[0] != 16u) return 38;
    }
    return 0;
}

/* Fill every seat in every namespace through the actual service entry,
   reoffer the last pair of retired keys on each subsequent activation. */
static int hf_lifetime(unsigned fault) {
    struct hf_service service = {0};
    struct hf_capacity usage;
    struct hf_key current[2], refused = {{9,9},9};
    struct hf_offer offers[2] = {0};
    struct hf_activity activity[2];
    struct hf_receipt receipt;
    unsigned epoch, gen, i, turn;
    for (epoch = 0u; epoch < 256u; ++epoch) {
        for (gen = 0u; gen < 256u; ++gen) {
            for (i = 0u; i < 2u; ++i) {
                hf_measure(&service,&usage);
                if (fault == 40u && usage.free == 1u) ++usage.free;
                if (usage.free != 2u-i || usage.busy != i || usage.spent || usage.held) return 40;
                if (hf_start(&service,i,&current[i]) != HF_ISSUED ||
                    current[i].epoch != epoch || current[i].ticket.generation != gen ||
                    current[i].ticket.index != i) return 41;
            }
            hf_measure(&service,&usage);
            if (usage.free || usage.busy != 2u || usage.spent || usage.held) return 40;
            for (turn = 0u; turn < 5u; ++turn) {
                if (hf_rotation(&service,offers,activity)) return 41;
                for (i = 0u; i < 2u; ++i)
                    if (activity[i].reply != (offers[i].cancel ? HF_NOT_LIVE : HF_NONE)) return 41;
            }
            for (i = 0u; i < 2u; ++i) {
                if (offers[i].cancel && hf_collect(&service,&offers[i].key,&receipt) != HF_STALE) return 41;
                if (hf_collect(&service,&current[i],&receipt) != HF_RECEIPT ||
                    receipt.status || !receipt.published || receipt.result != HF_X + HF_Y) return 41;
                offers[i].cancel = 1u;
                offers[i].key = current[i];
            }
        }
        hf_measure(&service,&usage);
        if (usage.free || usage.busy || usage.held || usage.spent != 2u) return 40;
        if (fault == 41u && epoch == 255u) service.pool.slots[1].next = 0u;
        for (i = 0u; i < 2u; ++i)
            if (hf_start(&service,i,&refused) != HF_EXHAUSTED ||
                refused.epoch != 9u || refused.ticket.generation != 9u || refused.ticket.index != 9u) return 41;
        if (hf_restart(&service) != (epoch == 255u ? HF_EXHAUSTED : HF_ISSUED)) return 41;
    }
    return 0;
}

static int hf_dispatch_trial(unsigned fault) {
    struct hf_service service = {0};
    unsigned i;
    int rc;
    if (sizeof(unsigned) != 4u || sizeof(unsigned short) != 2u ||
        sizeof(struct hf_service) != 116u || sizeof(struct hf_slot) != 56u ||
        sizeof(struct hf_key) != 12u || sizeof(struct hf_activity) != 48u ||
        sizeof(struct hf_offer) != 20u || sizeof(struct hf_receipt) != 12u ||
        sizeof(struct hf_capacity) != 16u || sizeof(hf_code) != 2322u) return 30;
    for (i = 1u; i <= 255u; ++i)
        if (hf_restart(&service) != HF_ISSUED || service.epoch != i) return 39;
    if (fault == 39u) service.epoch = 0u;
    if (hf_restart(&service) != HF_EXHAUSTED || service.epoch != 255u) return 39;
    for (i = 0u; i < 4096u; ++i) {
        rc = hf_exercise(i,4095u-i,fault);
        if (rc) return rc;
    }
    rc = hf_exercise(402u,402u,fault);
    return rc ? rc : hf_lifetime(fault);
}
