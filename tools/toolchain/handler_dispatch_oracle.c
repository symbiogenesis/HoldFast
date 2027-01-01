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

/* The size checks below exclude padding in this unsigned-only bank. */
static unsigned hf_same(const struct hf_service *a, const struct hf_service *b) {
    const unsigned char *p = (const unsigned char *)a;
    const unsigned char *q = (const unsigned char *)b;
    unsigned i;
    for (i = 0; i < sizeof(*a); ++i)
        if (p[i] != q[i]) return 0;
    return 1;
}

static int hf_refuse_start(struct hf_service *s, enum hf_reply expected, unsigned fault) {
    struct hf_service before = *s;
    struct hf_key out[2] = {{{9,9},9},{{9,9},9}};
    unsigned i;
    if (hf_start_pair(s,out) != expected) return 42;
    if (fault == 42u) (void)hf_start(s,0u,&out[0]);
    if (!hf_same(&before,s)) return 42;
    for (i = 0; i < 2u; ++i)
        if (out[i].epoch != 9u || out[i].ticket.index != 9u ||
            out[i].ticket.generation != 9u) return 42;
    return 0;
}

static int hf_refuse_take(struct hf_service *s, const struct hf_key keys[2],
                          enum hf_reply expected, unsigned fault) {
    struct hf_service before = *s;
    struct hf_receipt out[2] = {{9,9,9},{9,9,9}};
    int code = expected == HF_STALE ? 43 : 44;
    unsigned i;
    if (hf_collect_pair(s,keys,out) != expected) return code;
    if (expected == HF_STALE && fault == 43u) out[1].status = 0u;
    if (expected == HF_PENDING && fault == 44u) (void)hf_collect(s,&keys[0],&out[0]);
    if (!hf_same(&before,s)) return code;
    for (i = 0; i < 2u; ++i)
        if (out[i].status != 9u || out[i].published != 9u || out[i].result != 9u) return code;
    return 0;
}

/* Recompute each suffix from the [independent paths](handler_request_native.py#_trial).
   Preserve the sampled bits and deliver cancellation at every unseen site.
   A saved copy lets the ordinary run continue to its next boundary. */
static int hf_drain_cut(const struct hf_service *before, const struct hf_key keys[2],
                        const unsigned masks[2], const unsigned pos[2], unsigned fault) {
    struct hf_service service = *before;
    struct hf_activity acts[4] = {0};
    struct hf_receipt out[2] = {{9,9,9},{9,9,9}};
    struct hf_key stale[2];
    const struct hf_expected *paths[2];
    unsigned answers[4], i, j, elapsed = 0u;
    for (i = 0u; i < 2u; ++i) {
        const struct hf_expected *p = &hf_paths[hf_cases[masks[i]]];
        unsigned unseen = 933u;
        for (j = 0; j < pos[i]; ++j) {
            unsigned e = p->steps[j][0];
            if (hf_boundary(e)) unseen &= ~(1u << ((e - 16u) / 2u));
        }
        paths[i] = &hf_paths[hf_cases[masks[i] | unseen]];
        answers[i] = masks[i];
        answers[2u+i] = masks[i] ^ 64u;
        /* A fresh cancellation defers the cleanup and reuse tests until
           the next rotation. Deliberately offer different answers there. */
        if (pos[i] < p->length) {
            unsigned e = p->steps[pos[i]][0];
            if (e != 30u && e != 31u && e != 34u && e != 35u) answers[i] ^= 3072u;
        }
    }
    for (i = 0; i < 2u; ++i) {
        stale[0] = keys[0];
        stale[1] = keys[1];
        if (i) ++stale[i].ticket.generation;
        else ++stale[i].epoch;
        if (hf_drain_pair(&service, stale, answers, acts, out) != HF_STALE) return 50;
        if (fault == 50u && i) (void)hf_collect(&service, &keys[0], &out[0]);
        if (!hf_same(&service, before)) return 50;
        for (j = 0; j < 4u; ++j)
            if (acts[j].count || acts[j].charge || acts[j].reply != HF_NONE) return 50;
        for (j = 0; j < 2u; ++j)
            if (out[j].status != 9u || out[j].published != 9u || out[j].result != 9u) return 50;
    }
    if (hf_drain_pair(&service, keys, answers, acts, out) != HF_RECEIPT) return 51;
    for (i = 0; i < 2u; ++i) {
        const struct hf_expected *p = paths[i];
        const struct hf_request *r = &before->pool.slots[i].request;
        struct hf_slot *s = &service.pool.slots[i];
        unsigned k = pos[i], total = 0u;
        for (j = i; j < 4u; j += 2u) {
            struct hf_activity *a = &acts[j];
            unsigned start = k, prior = k ? p->steps[k-1u][1] : 0u;
            enum hf_decision reply = HF_NOT_LIVE;
            if (k < p->length) {
                unsigned e = p->steps[k][0];
                if (!hf_boundary(e) || !(e & 1u)) return 51;
                reply = e == 35u ? HF_TOO_LATE : e == 31u ? HF_CLEANING : HF_CANCEL_NOW;
                do { ++k; } while (k < p->length && !hf_boundary(p->steps[k][0]));
            }
            if (fault == 51u && j >= 2u && a->count) --a->charge;
            if (a->reply != reply || a->count != k - start ||
                a->charge != p->steps[k-1u][1] - prior) return 51;
            while (start < k) {
                if (a->events[a->count - (k-start)] != p->steps[start][0]) return 51;
                ++start;
            }
            total += a->charge;
            elapsed += a->charge + 3u;
        }
        elapsed += 3u;
        if (k != p->length || total > 13u || total + r->ticks != p->ticks) return 51;
        if (fault == 52u && out[i].published) out[i].published = 0u;
        if (out[i].status != p->status || out[i].published != r->data.published ||
            out[i].result != r->data.result) return 52;
        if (fault == 53u && s->locked) s->locked = 0u;
        if (s->active || s->next != before->pool.slots[i].next ||
            s->locked != (p->status == 4u)) return 53;
        if (s->locked && (!s->request.done || s->request.status != 4u ||
            hf_compare(&s->request,44u,p->steps[k-1u]))) return 53;
        if (!s->locked && (s->request.pc || s->request.ticks || s->request.done ||
            s->request.data.published || s->request.data.result)) return 53;
    }
    if (elapsed > 44u || (masks[0] == 16u && masks[1] == 16u &&
        pos[0] && before->pool.slots[0].request.data.child && elapsed != 44u)) return 51;
    return 0;
}

static int hf_exercise(unsigned first, unsigned second, unsigned fault) {
    struct hf_service service = {0};
    struct hf_key keys[2], refused = {{9,9},9};
    struct hf_offer offers[2] = {0};
    struct hf_activity activity[2];
    struct hf_receipt receipt = {9,9,9};
    struct hf_receipt collected[2];
    struct hf_key wrong[2];
    unsigned assignment[2] = {first,second};
    const struct hf_expected *paths[2] = {&hf_paths[hf_cases[first]], &hf_paths[hf_cases[second]]};
    unsigned pos[2] = {0,0};
    enum hf_decision reply[2];
    unsigned i, turn, elapsed = 0u;
    int rc;
    if (hf_restart(&service) != HF_ISSUED) return 39;
    if (hf_start_pair(&service,keys) != HF_ISSUED) return 30;
    for (i = 0u; i < 2u; ++i) {
        if (keys[i].epoch != 1u ||
            keys[i].ticket.index != i || keys[i].ticket.generation != 0u) return 39;
    }
    for (turn = 0u; turn < 5u; ++turn) {
        unsigned begin[2];
        if (!fault || fault >= 50u) {
            rc = hf_drain_cut(&service, keys, assignment, pos, fault);
            if (rc) return rc;
        }
        if (pos[0] < paths[0]->length || pos[1] < paths[1]->length) {
            rc = hf_refuse_take(&service,keys,HF_PENDING,fault);
            if (rc) return rc;
        }
        wrong[0] = keys[0];
        wrong[1] = keys[1];
        switch (turn) {
        case 0: wrong[1].epoch = 0u; break;
        case 1: ++wrong[0].ticket.generation; break;
        case 2: wrong[0] = keys[1]; wrong[1] = keys[0]; break;
        case 3: wrong[1] = keys[0]; break;
        default: wrong[0].ticket.index = 2u; break;
        }
        rc = hf_refuse_take(&service,wrong,HF_STALE,fault);
        if (rc) return rc;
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
    if (!fault || fault >= 50u) {
        rc = hf_drain_cut(&service, keys, assignment, pos, fault);
        if (rc) return rc;
    }
    if (elapsed != 30u + paths[0]->ticks + paths[1]->ticks || elapsed > 98u ||
        (first == 402u && second == 402u && elapsed != 98u)) return 35;
    if (hf_collect_pair(&service,keys,collected) != HF_RECEIPT) return 45;
    if (fault == 45u) collected[1] = collected[0];
    for (i = 0u; i < 2u; ++i) {
        const struct hf_expected *p = paths[i];
        unsigned posted = p->steps[p->length-1u][6];
        const struct hf_slot *s = &service.pool.slots[i];
        if (collected[i].status != p->status || collected[i].published != posted ||
            collected[i].result != posted * (HF_X + HF_Y)) return 45;
        if (s->active || s->next != 1u || s->locked != (p->status == 4u)) return 45;
        if (s->locked && (!s->request.done || s->request.status != 4u ||
            hf_compare(&s->request,44u,p->steps[p->length-1u]))) return 45;
    }
    rc = hf_refuse_take(&service,keys,HF_STALE,fault);
    if (rc) return rc;
    if (paths[0]->status == 4u || paths[1]->status == 4u) {
        struct hf_capacity usage;
        rc = hf_refuse_start(&service,HF_CAPACITY,fault);
        if (rc) return rc;
        hf_measure(&service,&usage);
        if (usage.held != (unsigned)(paths[0]->status == 4u) + (paths[1]->status == 4u) ||
            usage.free + usage.held != 2u || usage.spent || usage.busy) return 40;
        if (fault == 37u) service.pool.slots[0].locked = service.pool.slots[1].locked = 0u;
        if (hf_restart(&service) != HF_CAPACITY || service.epoch != 1u) return 37;
    } else {
        struct hf_key fresh[2];
        if (hf_restart(&service) != HF_ISSUED || service.epoch != 2u) return 39;
        if (hf_start_pair(&service,fresh) != HF_ISSUED) return 39;
        for (i = 0u; i < 2u; ++i) {
            if (fresh[i].epoch != 2u || fresh[i].ticket.index != i ||
                fresh[i].ticket.generation != 0u) return 39;
            if (fault == 38u) keys[i].epoch = fresh[i].epoch;
            if (hf_collect(&service,&keys[i],&receipt) != HF_STALE) return 38;
            wrong[i] = keys[i];
            wrong[1u-i] = fresh[1u-i];
            rc = hf_refuse_take(&service,wrong,HF_STALE,fault);
            if (rc) return rc;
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

/* Use single calls to reach unequal generation counters on each side.
   Busy takes precedence over exhaustion, including an unread result. */
static int hf_asymmetric(unsigned side, unsigned fault) {
    struct hf_service service = {0};
    struct hf_key key, keys[2];
    struct hf_offer offers[2] = {0};
    struct hf_activity activity[2];
    struct hf_receipt receipt, out[2];
    unsigned i, turn;
    int rc;
    for (i = 0; i < 255u; ++i) {
        if (hf_start(&service,side,&key) != HF_ISSUED || key.ticket.generation != i) return 46;
        rc = hf_refuse_start(&service,HF_CAPACITY,fault);
        if (rc) return rc;
        for (turn = 0; turn < 5u; ++turn)
            if (hf_rotation(&service,offers,activity)) return 46;
        if (hf_collect(&service,&key,&receipt) != HF_RECEIPT || receipt.status) return 46;
    }
    if (hf_start_pair(&service,keys) != HF_ISSUED) return 46;
    if (fault == 46u) keys[side].ticket.generation = keys[1u-side].ticket.generation;
    if (keys[side].ticket.generation != 255u || keys[1u-side].ticket.generation) return 46;
    offers[side].cancel = 1u;
    offers[side].key = key;
    for (turn = 0; turn < 5u; ++turn)
        if (hf_rotation(&service,offers,activity) || activity[side].reply != HF_NOT_LIVE) return 46;
    if (hf_collect_pair(&service,keys,out) != HF_RECEIPT || out[0].status || out[1].status) return 46;
    rc = hf_refuse_start(&service,HF_EXHAUSTED,fault);
    if (rc) return rc;
    if (hf_start(&service,1u-side,&key) != HF_ISSUED || key.ticket.generation != 1u) return 46;
    for (turn = 0; turn < 5u; ++turn)
        if (hf_rotation(&service,offers,activity)) return 46;
    return hf_refuse_start(&service,HF_CAPACITY,fault);
}

/* [Paired campaigns](../rocq/handler_campaign.v#campaign) alternate success,
   cancellation, child exhaustion and child failure. Optionally hold one
   committed result at a selected cut. The prices are illustrative. */
static int hf_campaign(unsigned cut, unsigned side, unsigned fault) {
    static const unsigned paths[4] = {0u,1u,8u,64u};
    static const unsigned limits[5] = {31u,34u,32u,15u,33u};
    struct hf_service service = {0};
    struct hf_offer offers[2] = {0};
    struct hf_activity activity[2];
    struct hf_key keys[2], previous[2] = {0};
    struct hf_receipt out[2];
    unsigned seq, i, turn, mask[2], actual = 0u, expected = 0u, bound = 0u;
    int rc;
    for (seq = 0; seq < 65536u; ++seq) {
        if (hf_start_pair(&service,keys) != HF_ISSUED) return 47;
        actual += 2u * 2u;
        if (fault == 47u && seq == 256u) keys[1] = previous[1];
        for (i = 0; i < 2u; ++i) {
            if (keys[i].ticket.index != i || keys[i].epoch != seq / 256u ||
                keys[i].ticket.generation != seq % 256u) return 47;
            mask[i] = seq == cut && i == side ? 2048u : paths[(seq + i) % 4u];
            offers[i].environment = mask[i];
            offers[i].key = keys[i];
            offers[i].cancel = mask[i] == 1u;
        }
        for (turn = 0; turn < 5u; ++turn) {
            if (hf_rotation(&service,offers,activity)) return 47;
            for (i = 0; i < 2u; ++i) {
                actual += activity[i].charge + 3u;
                offers[i].cancel = 0u;
            }
        }
        if (seq) {
            rc = hf_refuse_take(&service,previous,HF_STALE,fault);
            if (rc) return rc;
        }
        if (hf_collect_pair(&service,keys,out) != HF_RECEIPT) return 47;
        actual += 2u * 3u;
        for (i = 0; i < 2u; ++i) {
            const struct hf_expected *p = &hf_paths[hf_cases[mask[i]]];
            unsigned posted = p->steps[p->length-1u][6];
            if (out[i].status != p->status || out[i].published != posted ||
                out[i].result != posted * (HF_X + HF_Y)) return 47;
            expected += p->ticks + 20u;
            bound += limits[p->status] + 20u;
            previous[i] = keys[i];
        }
        if (seq % 256u == 255u) {
            enum hf_reply reply = hf_restart(&service);
            if (reply != (seq == cut ? HF_CAPACITY : seq == 65535u ? HF_EXHAUSTED : HF_ISSUED)) return 47;
            if (fault != 48u) actual += 5u;
            expected += 5u;
            bound += 5u;
        }
        if (actual != expected || actual > bound) return 48;
        if (seq == cut) {
            if (fault == 49u) service.pool.slots[side].locked = 0u;
            if (hf_restart(&service) != HF_CAPACITY) return 49;
            rc = hf_refuse_start(&service,HF_CAPACITY,fault);
            if (rc) return rc;
            return hf_refuse_take(&service,keys,HF_STALE,fault);
        }
    }
    if (cut < 65536u) return 49;
    return hf_refuse_start(&service,HF_EXHAUSTED,fault);
}

/* Vary the cancellation boundary from admission through the fifth rotation.
   Compare both receipts and all charges against [the path oracle](handler_request_native.py#_trial).
   Holding a seat must stop the campaign even at the restart boundary. */
static int hf_cancel_campaign(unsigned cut, unsigned side, unsigned fault) {
    static const unsigned inputs[6] = {18u, 16u, 8u, 64u, 0u, 2u};
    static const unsigned limits[5] = {31u, 34u, 32u, 15u, 33u};
    struct hf_service service = {0};
    struct hf_key keys[2], prior[2] = {0};
    struct hf_offer offers[2] = {0};
    struct hf_activity acts[4];
    struct hf_receipt out[2];
    struct hf_capacity usage;
    unsigned seq, i, j, actual = 0u, expected = 0u, budget = 0u;
    unsigned answers[4], mask[2];
    for (seq = 0; seq < 65536u; ++seq) {
        unsigned turns = seq % 6u, drain = 0u, previous = 0u, fees = 10u + (2u*turns + 4u)*3u;
        if (hf_start_pair(&service, keys) != HF_ISSUED) return 54;
        actual += 4u;
        for (i = 0; i < 2u; ++i) {
            if (keys[i].ticket.index != i || keys[i].epoch != seq / 256u ||
                keys[i].ticket.generation != seq % 256u) return 54;
            mask[i] = inputs[(seq / 6u + i) % 6u];
            if (seq == cut && i == side) mask[i] = 18u | (cut == 256u ? 2048u : 1024u);
            answers[i] = answers[i+2u] = offers[i].environment = mask[i];
        }
        for (j = 0; j < turns; ++j) {
            if (hf_rotation(&service, offers, acts)) return 54;
            previous = acts[0].charge + acts[1].charge + 6u;
            actual += previous;
        }
        if (seq) {
            struct hf_service before = service;
            struct hf_key old[2];
            old[0] = keys[0];
            old[1] = prior[1];
            if (hf_drain_pair(&service, old, answers, acts, out) != HF_STALE ||
                !hf_same(&before, &service)) return 54;
        }
        if (fault == 54u && seq == 256u) --keys[1].epoch;
        if (hf_drain_pair(&service, keys, answers, acts, out) != HF_RECEIPT) return 54;
        for (j = 0; j < 4u; ++j)
            drain += acts[j].charge + (fault == 55u && !acts[j].count ? 0u : 3u);
        if (drain > 38u || previous + drain + 6u > 78u) return 55;
        actual += drain + 6u;
        expected += fees;
        budget += fees;
        for (i = 0; i < 2u; ++i) {
            const struct hf_expected *p = &hf_paths[hf_cases[mask[i]]];
            unsigned seen = 0u, remaining = 933u, posted;
            for (j = 0; j < p->length; ++j) {
                unsigned e = p->steps[j][0];
                if (!hf_boundary(e)) continue;
                if (seen == turns) break;
                ++seen;
                remaining &= ~(1u << ((e-16u)/2u));
            }
            p = &hf_paths[hf_cases[mask[i] | remaining]];
            posted = p->steps[p->length-1u][6];
            if (out[i].status != p->status || out[i].published != posted ||
                out[i].result != posted*(HF_X+HF_Y)) return 54;
            expected += p->ticks;
            budget += limits[p->status];
            prior[i] = keys[i];
        }
        if (seq % 256u == 255u) {
            enum hf_reply reply = hf_restart(&service);
            if (reply != (seq == cut ? HF_CAPACITY : seq == 65535u ? HF_EXHAUSTED : HF_ISSUED)) return 56;
            actual += 5u;
            expected += 5u;
            budget += 5u;
        }
        if (actual != expected || actual > budget) return 55;
        if (fault == 56u && seq == cut) service.pool.slots[side].locked = 0u;
        hf_measure(&service, &usage);
        if (seq == cut) {
            if (usage.busy || usage.held != 1u || usage.free + usage.spent != 1u ||
                out[side].status != 4u || out[side].published != (cut == 256u) ||
                hf_restart(&service) != HF_CAPACITY) return 56;
            return hf_refuse_start(&service, HF_CAPACITY, fault);
        }
        if (usage.busy || usage.held || usage.spent != (seq == 65535u ? 2u : 0u)) return 56;
    }
    if (cut < 65536u) return 56;
    return hf_refuse_start(&service, HF_EXHAUSTED, fault);
}

static int hf_dispatch_trial(unsigned fault) {
    struct hf_service service = {0};
    unsigned i, j;
    int rc;
    if (sizeof(unsigned) != 4u || sizeof(unsigned short) != 2u ||
        sizeof(struct hf_service) != 116u || sizeof(struct hf_slot) != 56u ||
        sizeof(struct hf_key) != 12u || sizeof(struct hf_activity) != 48u ||
        sizeof(struct hf_offer) != 20u || sizeof(struct hf_receipt) != 12u ||
        sizeof(struct hf_capacity) != 16u || sizeof(hf_code) != 2322u) return 30;
    if (!fault || fault >= 54u) {
        for (i = 0; i < 2u; ++i) {
            for (j = 254u; j <= 256u; ++j) {
                rc = hf_cancel_campaign(j,i,fault);
                if (rc) return rc;
            }
        }
        rc = hf_cancel_campaign(65536u,0u,fault);
        if (rc || fault) return rc;
    }
    for (i = 1u; i <= 255u; ++i)
        if (hf_restart(&service) != HF_ISSUED || service.epoch != i) return 39;
    if (fault == 39u) service.epoch = 0u;
    if (hf_restart(&service) != HF_EXHAUSTED || service.epoch != 255u) return 39;
    for (i = 0u; i < 4096u; ++i) {
        rc = hf_exercise(i,4095u-i,fault);
        if (rc) return rc;
    }
    rc = hf_exercise(402u,402u,fault);
    if (rc) return rc;
    for (i = 0; i < 2u; ++i) {
        rc = hf_asymmetric(i,fault);
        if (rc) return rc;
        for (j = 254u; j <= 256u; ++j) {
            rc = hf_campaign(j,i,fault);
            if (rc) return rc;
        }
    }
    rc = hf_campaign(65536u,0u,fault);
    if (rc) return rc;
    /* One independently chosen mask per distinct event path. */
    for (i = 0; i < HF_PATHS; ++i) {
        if (hf_cases[hf_representatives[i]] != i) return 30;
        for (j = 0; j < HF_PATHS; ++j) {
            rc = hf_exercise(hf_representatives[i],hf_representatives[j],fault);
            if (rc) return rc;
        }
    }
    return hf_lifetime(fault);
}
