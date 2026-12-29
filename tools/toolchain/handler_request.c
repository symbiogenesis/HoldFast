/* SPDX-License-Identifier: Apache-2.0 */
/* [Frame updates](../rocq/handler_storage.v#update) in the fixed reaction
   table. A single invocation visits one row. The environment supplies the
   answer at each test, including the check after a poll-site return. */

struct hf_frame {
    unsigned helper, child, left, right, published, result, reusable;
};

struct hf_request {
    struct hf_frame data;
    unsigned pc, ticks, done, status;
};

static int hf_visit(struct hf_request *s, unsigned answers, unsigned *event) {
    struct hf_frame *d = &s->data;
    unsigned kind, arg, n;
    if (s->done || s->pc >= HF_ROWS) return 1;
    kind = hf_code[s->pc][0];
    arg = hf_code[s->pc][1];
    n = hf_code[s->pc][2];
    ++s->pc;
    if (kind == 0u) {
        unsigned bit;
        if (arg >= 12u || n >= HF_ROWS - s->pc) return 2;
        bit = (answers >> arg) & 1u;
        if (!bit) s->pc += n;
        *event = 16u + 2u * arg + bit;
        ++s->ticks;
    } else if (kind == 1u) {
        *event = arg;
        s->ticks += n;
        switch (arg) {
        case 0u: d->helper = 1u; break;
        case 2u: d->helper = 0u; d->left = HF_X; break;
        case 3u: case 4u: case 8u: case 9u: case 10u:
            d->helper = 0u; d->child = 0u; d->left = 0u; d->right = 0u;
            break;
        case 5u: d->child = 1u; break;
        case 7u: d->child = 0u; d->right = HF_Y; break;
        case 11u:
            d->published = 1u;
            d->result = d->left + d->right;
            d->left = 0u;
            d->right = 0u;
            break;
        case 15u: d->reusable = 1u; break;
        case 1u: case 6u: case 12u: case 13u: case 14u: break;
        default: return 3;
        }
    } else if (kind == 2u && arg <= 4u) {
        s->status = arg;
        s->done = 1u;
        *event = 40u + arg;
        ++s->ticks;
    } else return 4;
    return 0;
}

/* [One preassigned slot](../rocq/handler_lease.v#route). The owner serializes
   access. Copies of tickets never grant a right to restart an incarnation. */
struct hf_slot {
    unsigned next, active, locked;
    struct hf_request request;
};
struct hf_pool { struct hf_slot slots[2]; };
struct hf_ticket { unsigned index, generation; };
struct hf_receipt { unsigned status, published, result; };

enum hf_reply {
    HF_ISSUED, HF_VISITED, HF_RECEIPT, HF_CAPACITY, HF_EXHAUSTED,
    HF_STALE, HF_PENDING, HF_COMPLETE, HF_FAULT
};

static enum hf_reply hf_bind(struct hf_pool *pool, unsigned index, struct hf_ticket *out) {
    struct hf_slot *s;
    if (index >= 2u) return HF_CAPACITY;
    s = &pool->slots[index];
    if (s->active || s->locked) return HF_CAPACITY;
    if (s->next > 255u) return HF_EXHAUSTED;
    out->index = index;
    out->generation = s->next++;
    s->active = 1u;
    return HF_ISSUED;
}

static unsigned hf_matches(const struct hf_slot *s, unsigned index, const struct hf_ticket *h) {
    return s->active && index == h->index && h->generation < s->next &&
           h->generation + 1u == s->next;
}

static enum hf_reply hf_poll(struct hf_pool *pool, unsigned index, const struct hf_ticket *h,
                             unsigned answers, unsigned *event) {
    struct hf_slot *s;
    if (index >= 2u) return HF_STALE;
    s = &pool->slots[index];
    if (!hf_matches(s, index, h)) return HF_STALE;
    if (s->request.done) return HF_COMPLETE;
    if (hf_visit(&s->request, answers, event)) return HF_FAULT;
    return HF_VISITED;
}

static enum hf_reply hf_take(struct hf_pool *pool, unsigned index, const struct hf_ticket *h,
                             struct hf_receipt *out) {
    const struct hf_request empty = {0};
    struct hf_slot *s;
    if (index >= 2u) return HF_STALE;
    s = &pool->slots[index];
    if (!hf_matches(s, index, h)) return HF_STALE;
    if (!s->request.done) return HF_PENDING;
    out->status = s->request.status;
    out->published = s->request.data.published;
    out->result = s->request.data.result;
    s->active = 0u;
    if (s->request.data.reusable) s->request = empty;
    else s->locked = 1u;
    return HF_RECEIPT;
}
