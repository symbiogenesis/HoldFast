/* SPDX-License-Identifier: Apache-2.0 */
/* Freestanding interpreter for the [choice instructions](../rocq/handler_machine.v#step).
   The closed source client supplies a constant instruction array and snapshot. */

struct hf_frame {
    unsigned identity;
    unsigned path;
};

struct hf_registers {
    unsigned pc;
    unsigned depth;
    unsigned next;
    unsigned calls;
    unsigned total;
    struct hf_frame slots[HF_DEPTH];
};

struct hf_observation {
    unsigned op;
    unsigned slot;
    unsigned identity;
    unsigned path;
    unsigned calls;
    unsigned total;
};

int hf_until(struct hf_registers *s, unsigned stop, const unsigned char *code,
             struct hf_observation *observed) {
    if (stop > HF_LENGTH || s->pc > stop) return 1;
    while (s->pc < stop) {
        unsigned op = code[s->pc];
        unsigned slot;
        struct hf_observation *event = &observed[s->pc];
        if (op <= 2u) {
            if (s->depth >= HF_DEPTH) return 2;
            if (s->next > HF_LAST) return 3;
            if ((op == 0u) != (s->depth == 0u)) return 4;
            slot = s->depth;
            s->slots[slot].identity = s->next;
            s->slots[slot].path = slot == 0u ? 1u : 2u * s->slots[slot - 1u].path + op - 1u;
            ++s->depth;
            ++s->next;
        } else {
            if (s->depth == 0u || s->depth > HF_DEPTH) return 5;
            slot = s->depth - 1u;
            if (op == 4u) {
                s->total += hf_snapshot[0] + hf_snapshot[1];
                ++s->calls;
            } else if (op == 6u) {
                --s->depth;
            } else if (op != 3u) {
                return 6;
            }
        }
        event->op = op;
        event->slot = slot;
        event->identity = s->slots[slot].identity;
        event->path = s->slots[slot].path;
        event->calls = s->calls;
        event->total = s->total;
        ++s->pc;
    }
    return 0;
}
