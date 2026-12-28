/* SPDX-License-Identifier: Apache-2.0 */
/* Compose the [arena](arena_systems_trial.py) and [packet](mutation_laws.py)
   sequential oracles. Neither model contacts a device. */
typedef struct {
    unsigned int generation, event, offset, extent;
} hf_dma_receipt_t;

#define HF_DMA_IGNORE_GENERATION 41
#define HF_DMA_IGNORE_EVENT 42
#define HF_DMA_IGNORE_VIEW 43
#define HF_DMA_SKIP_CONFIRMATION 44
#define HF_DMA_COPY_TAIL 45

static int hf_dma_submit(hf_arena_t *a, hf_packet_slot_t *s, unsigned int offset,
                         int ready, hf_dma_receipt_t *out, int fault) {
    hf_arena_t next = *a;
    hf_packet_slot_t packet = *s;
    if (s->length > 4U || a->generation >= 4U ||
        hf_arena_submit_device(&next, offset, s->length, 1U, ready, HF_FAULT_NONE) ||
        hf_packet_acquire(&packet, 2U * next.generation - 1U, 0)) return 0;
    unsigned int n = fault == HF_DMA_COPY_TAIL ? 4U : s->length;
    if (n > next.capacity - offset) return 0;
    for (unsigned int i = 0; i < n; ++i) next.backing.bytes[offset + i] = s->bytes[i];
    *out = (hf_dma_receipt_t){next.generation, s->event, offset, s->length};
    *s = packet;
    *a = next;
    return 1;
}

static int hf_dma_complete(hf_arena_t *a, hf_packet_slot_t *s,
                           const hf_dma_receipt_t *seen, int confirmed, int fault) {
    hf_arena_t next = *a;
    hf_packet_slot_t packet = *s;
    if ((!confirmed && fault != HF_DMA_SKIP_CONFIRMATION) ||
        (seen->event != s->event && fault != HF_DMA_IGNORE_EVENT) ||
        (fault != HF_DMA_IGNORE_VIEW &&
            (seen->offset != a->device_grant.offset || seen->extent != a->device_grant.size ||
             seen->extent != s->length))) return 0;
    unsigned int g = fault == HF_DMA_IGNORE_GENERATION ? a->generation : seen->generation;
    if (g == 0U || g > 4U || hf_arena_complete_device(&next, g, HF_FAULT_NONE) ||
        hf_packet_release(&packet, 2U * g - 1U)) return 0;
    *s = packet;
    *a = next;
    return 1;
}

static int hf_dma_same(const hf_packet_slot_t *x, const hf_packet_slot_t *y) {
    return x->shared == y->shared && x->live == y->live && x->retired == y->retired &&
           x->length == y->length && x->event == y->event &&
           hf_packet_word(x->bytes) == hf_packet_word(y->bytes);
}

int hf_run_dma(int fault) {
    hf_arena_t arena;
    hf_packet_slot_t s = {{1,2,3,4}, 3U, 1U, 0U, 0U, 0};
    hf_dma_receipt_t now = {0}, old = {0};
    hf_arena_init(&arena);
    hf_arena_t before = arena;
    hf_packet_slot_t saved = s;
    if (hf_dma_submit(&arena, &s, 0U, 1, &now, fault) ||
        !hf_arena_state_equal(&arena, &before) || !hf_dma_same(&s, &saved)) return 1;
    for (unsigned int i = 0; i < 4U; ++i) {
        unsigned int reader = 2U * i;
        unsigned char copy[4] = {5,6,7,8};
        unsigned char update[1] = {9};
        if (hf_packet_publish(&s) || hf_packet_acquire(&s, reader, 0)) return 2;
        before = arena;
        saved = s;
        if (hf_dma_submit(&arena, &s, 4U, 0, &now, fault) ||
            hf_dma_submit(&arena, &s, 16U, 1, &now, fault) ||
            !hf_arena_state_equal(&arena, &before) || !hf_dma_same(&s, &saved)) return 3;
        if (!hf_dma_submit(&arena, &s, 4U, 1, &now, fault) ||
            now.generation != i + 1U || now.event != i + 1U ||
            now.offset != 4U || now.extent != (i ? 1U : 3U) ||
            s.live != (3U << reader)) return 4;
        if (hf_packet_word(arena.backing.bytes + 4) != (i ? 0x09020300UL : 0x01020300UL))
            return HF_DMA_COPY_TAIL;
        if (hf_arena_cancel_device(&arena) ||
            hf_arena_try_reset(&arena, HF_FAULT_NONE) != HF_ARENA_ERR_GRANT_LIVE ||
            hf_packet_reclaim(&s, 0) != HF_MUT_ERR_PENDING ||
            hf_packet_copy(&s, reader, now.event, copy, 4U, 0) ||
            hf_packet_word(copy) != (i ? 0x09060708UL : 0x01020308UL)) return 5;
        before = arena;
        saved = s;
        hf_dma_receipt_t wrong = now;
        wrong.generation--;
        if (hf_dma_complete(&arena, &s, &wrong, 1, fault)) return HF_DMA_IGNORE_GENERATION;
        wrong = now;
        wrong.event--;
        if (hf_dma_complete(&arena, &s, &wrong, 1, fault)) return HF_DMA_IGNORE_EVENT;
        wrong = now;
        wrong.offset++;
        if (hf_dma_complete(&arena, &s, &wrong, 1, fault)) return HF_DMA_IGNORE_VIEW;
        wrong = now;
        wrong.extent++;
        if (hf_dma_complete(&arena, &s, &wrong, 1, fault)) return 6;
        if (hf_dma_complete(&arena, &s, &now, 0, fault)) return HF_DMA_SKIP_CONFIRMATION;
        if (hf_dma_complete(&arena, &s, &old, 1, fault) ||
            !hf_arena_state_equal(&arena, &before) || !hf_dma_same(&s, &saved)) return 7;
        if (i & 1U) {
            if (hf_packet_release(&s, reader) || hf_packet_reclaim(&s, 0) != HF_MUT_ERR_PENDING) return 8;
        }
        if (!hf_dma_complete(&arena, &s, &now, 1, fault) || arena.device_grant.live ||
            hf_dma_complete(&arena, &s, &now, 1, fault)) return 9;
        if (!(i & 1U)) {
            if (hf_packet_reclaim(&s, 0) != HF_MUT_ERR_PENDING || hf_packet_release(&s, reader)) return 10;
        }
        if (hf_packet_reclaim(&s, 0) || hf_packet_replace(&s, update, 1U) ||
            hf_arena_pass_release_gate(&arena, 0) || hf_arena_try_reset(&arena, 0)) return 11;
        old = now;
    }
    if (hf_packet_publish(&s) || s.retired != 255U) return 12;
    before = arena;
    saved = s;
    if (hf_dma_submit(&arena, &s, 4U, 1, &now, fault) ||
        !hf_arena_state_equal(&arena, &before) || !hf_dma_same(&s, &saved)) return 13;
    return 0;
}
