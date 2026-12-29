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
