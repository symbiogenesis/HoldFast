# SPDX-License-Identifier: Apache-2.0
"""Q25bs fixed-capacity aligned bump arena and async device lifecycle qualification.

Contract owners:
- [Q25bs](../../PLAN.md#q25bs)
- [Fixed-capacity arena trial](../../docs/language/systems-profile.md#fixed-capacity-arena-trial)
- [Arena lifecycle machine](../../examples/arena_lifecycle.hf)
- [Arena Rocq proofs](../rocq/arena_systems_trial.v)
"""

from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from pathlib import Path
from typing import Final, cast

from toolchain import (
    compiler_diff,
    first_slice,
    model_check,
    parser,
    rocq_cache,
    solver_ledger,
)
from toolchain.hashing import sha256_bytes

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
ROCQ_DIR: Final = TOOLS_DIR / "rocq"
ARENA_SYSTEMS_TRIAL_V: Final = ROCQ_DIR / "arena_systems_trial.v"
FREEHOLD_CCOMP_PATH: Final = first_slice.default_freehold_ccomp() or first_slice.QUALIFIED_Q39_CCOMP

ARENA_SYSTEMS_THEOREMS: Final[tuple[str, ...]] = (
    "alloc_aligned_disjoint_and_bounded",
    "exhaustion_preserves_state",
    "end_alloc_retains_backing",
    "unavailable_device_refuses_submission",
    "refused_submission_preserves_state",
    "overlapping_device_submission_preserves_state",
    "successful_device_submission_records_disjoint_extent",
    "u32_device_submission_generation_increases_without_wrap",
    "u32_device_submission_exhaustion_preserves_state",
    "device_grant_lifetime_is_generation_scoped",
    "reset_refused_while_grant_live",
    "reset_requires_quiescence_and_release_gate",
    "u32_device_generation_stays_exhausted_after_reset",
    "late_completion_preserves_reissued_grant",
    "canonical_16byte_workload_peaks",
    "premature_reset_violates_disjoint_grant",
    "alloc_refused_while_grant_live",
    "release_gate_refused_unless_quiescent",
    "reset_enables_disjoint_backing_reuse_and_preserves_peaks",
)

_ARENA_EXPECTED_STDOUT: Final[str] = (
    "off1=0 cur1=3 live1=3 back1=3 "
    "off2=8 cur2=9 live2=4 back2=9 "
    "exh=1 cur_exh=9 "
    "end1_live=1 cur_end1=9 back_end1=9 peak_live=4 peak_back=9 budget=16 "
    "sub_fail=6 sub_misaligned=2 sub_out_of_bounds=2 gen1=1 cancel=1 sub_busy=3 "
    "reset_ref=3 comp1=0 reset_unquiesced=4 gate=1 gen2=2 late=7 grant2_live=1 "
    "sub_overlap=8 left_grant=0:8:8 right_grant=9:7:1 "
    "max_gen=4294967295 sub_generation_exhausted=9 "
    "alloc_grant_live=3 gate_grant_live=3 gate_unquiesced=4 double_end=2 "
    "reuse_off0=0 reuse_slots=4 reuse_cur=12 reuse_peak_live=12 reuse_peak_back=12 "
    "slot_exh=1 align0=2 align3=2 "
    "usage_before_submission=9:1:0:0 usage_overlap_refused=9:1:0:0 "
    "usage_cancelled=9:1:0:8 usage_completed=9:1:0:0 "
    "usage_reissued=0:0:0:8 usage_stale_completion=0:0:0:8 "
    "usage_right_boundary=9:1:9:7\n"
)

_ARENA_ORACLE_C: Final[str] = """\
#define HF_ARENA_OK 0
#define HF_ARENA_EXHAUSTED 1
#define HF_ARENA_ERR_INVALID 2
#define HF_ARENA_ERR_GRANT_LIVE 3
#define HF_ARENA_ERR_NOT_QUIESCENT 4
#define HF_ARENA_ERR_NO_RELEASE_GATE 5
#define HF_ARENA_ERR_SUBMIT_FAILED 6
#define HF_ARENA_ERR_STALE_GEN 7
#define HF_ARENA_ERR_OVERLAP 8
#define HF_ARENA_ERR_GENERATION_EXHAUSTED 9

#define HF_ARENA_MAX_GENERATION 4294967295U

#define HF_FAULT_NONE 0
#define HF_FAULT_EXHAUSTION_MUTATES_CURSOR 11
#define HF_FAULT_RESET_WITH_LIVE_GRANT 12
#define HF_FAULT_LATE_COMPLETION_RELEASES_NEW_GRANT 13
#define HF_FAULT_ENDED_ALLOC_SHRINKS_BACKING 14
#define HF_FAULT_REFUSED_SUBMISSION_MUTATES_BACKING 15
#define HF_FAULT_ACCEPTS_OVERLAPPING_SUBMISSION 16
#define HF_FAULT_WRAP_DEVICE_GENERATION 17
#define HF_FAULT_OMITS_CANCELLED_GRANT 18
#define HF_FAULT_ALLOC_WHILE_GRANT_LIVE 19
#define HF_FAULT_RELEASE_GATE_WHILE_ACTIVE 20

typedef struct {
    unsigned int offset;
    unsigned int size;
    unsigned int align;
    int live;
} hf_alloc_view_t;

typedef struct {
    union {
        unsigned long long align8;
        unsigned char bytes[16];
    } backing;
    unsigned int capacity;
    unsigned int cursor;
    unsigned int live_bytes;
    unsigned int peak_live_bytes;
    unsigned int peak_backing_bytes;
    unsigned int admitted_budget;
    hf_alloc_view_t slots[4];
    unsigned int slot_count;
    unsigned int generation;
    hf_alloc_view_t device_grant;
    int cancelled;
    int release_gate_passed;
} hf_arena_t;

typedef struct {
    unsigned int cursor;
    unsigned int live_bytes;
    unsigned int grant_offset;
    unsigned int grant_size;
} hf_usage_t;

typedef struct {
    unsigned int off1;
    unsigned int cur1;
    unsigned int live1;
    unsigned int back1;
    unsigned int off2;
    unsigned int cur2;
    unsigned int live2;
    unsigned int back2;
    int exh_rc;
    unsigned int cur_exh;
    unsigned int end1_live;
    unsigned int cur_end1;
    unsigned int back_end1;
    unsigned int peak_live;
    unsigned int peak_back;
    unsigned int budget;
    int sub_fail_rc;
    int sub_misaligned_rc;
    int sub_out_of_bounds_rc;
    unsigned int gen1;
    int cancelled;
    int sub_busy_rc;
    int reset_ref_rc;
    int comp1_grant_live;
    int reset_unquiesced_rc;
    int gate_passed;
    unsigned int gen2;
    int late_rc;
    int grant2_live;
    int sub_overlap_rc;
    hf_alloc_view_t left_grant;
    hf_alloc_view_t right_grant;
    unsigned int max_gen;
    int sub_generation_exhausted_rc;
    int alloc_grant_live_rc;
    int gate_grant_live_rc;
    int gate_unquiesced_rc;
    int double_end_rc;
    unsigned int reuse_off0;
    unsigned int reuse_slots;
    unsigned int reuse_cur;
    unsigned int reuse_peak_live;
    unsigned int reuse_peak_back;
    int slot_exh_rc;
    int align0_rc;
    int align3_rc;
    hf_usage_t usage_before_submission;
    hf_usage_t usage_overlap_refused;
    hf_usage_t usage_cancelled;
    hf_usage_t usage_completed;
    hf_usage_t usage_reissued;
    hf_usage_t usage_stale_completion;
    hf_usage_t usage_right_boundary;
} hf_arena_obs_t;

static void hf_capture_arena_usage(const hf_arena_t *a, int fault_mode, hf_usage_t *usage) {
    *usage = (hf_usage_t){a->cursor, a->live_bytes, 0U, 0U};
    if (a->device_grant.live && !(a->cancelled && fault_mode == HF_FAULT_OMITS_CANCELLED_GRANT)) {
        usage->grant_offset = a->device_grant.offset;
        usage->grant_size = a->device_grant.size;
    }
}

static unsigned int hf_align_up_u32(unsigned int cursor, unsigned int align) {
    unsigned int rem = cursor % align;
    if (rem == 0U) return cursor;
    return cursor + (align - rem);
}

static void hf_arena_init(hf_arena_t *a) {
    unsigned int i;
    a->backing.align8 = 0ULL;
    for (i = 0U; i < 16U; i++) {
        a->backing.bytes[i] = 0U;
    }
    a->capacity = 16U;
    a->cursor = 0U;
    a->live_bytes = 0U;
    a->peak_live_bytes = 0U;
    a->peak_backing_bytes = 0U;
    a->admitted_budget = 16U;
    for (i = 0U; i < 4U; i++) {
        a->slots[i].offset = 0U;
        a->slots[i].size = 0U;
        a->slots[i].align = 0U;
        a->slots[i].live = 0;
    }
    a->slot_count = 0U;
    a->generation = 0U;
    a->device_grant = (hf_alloc_view_t){0};
    a->cancelled = 0;
    a->release_gate_passed = 0;
}

static int hf_arena_alloc(
    hf_arena_t *a,
    unsigned int size,
    unsigned int align,
    int fault_mode,
    unsigned int *out_slot_idx,
    unsigned int *out_offset
) {
    unsigned int aligned;
    unsigned int new_cursor;
    unsigned int idx;
    if (align == 0U || (align & (align - 1U)) != 0U || align > 8U) {
        return HF_ARENA_ERR_INVALID;
    }
    if (a->device_grant.live && fault_mode != HF_FAULT_ALLOC_WHILE_GRANT_LIVE) {
        return HF_ARENA_ERR_GRANT_LIVE;
    }
    if (a->slot_count >= 4U) {
        return HF_ARENA_EXHAUSTED;
    }
    aligned = hf_align_up_u32(a->cursor, align);
    if (size > a->capacity || aligned > a->capacity - size) {
        if (fault_mode == HF_FAULT_EXHAUSTION_MUTATES_CURSOR) {
            a->cursor = aligned + size;
        }
        return HF_ARENA_EXHAUSTED;
    }
    new_cursor = aligned + size;
    idx = a->slot_count;
    a->slot_count += 1U;
    a->slots[idx].offset = aligned;
    a->slots[idx].size = size;
    a->slots[idx].align = align;
    a->slots[idx].live = 1;
    a->cursor = new_cursor;
    a->live_bytes += size;
    if (a->live_bytes > a->peak_live_bytes) {
        a->peak_live_bytes = a->live_bytes;
    }
    if (a->cursor > a->peak_backing_bytes) {
        a->peak_backing_bytes = a->cursor;
    }
    *out_slot_idx = idx;
    *out_offset = aligned;
    return HF_ARENA_OK;
}

static int hf_arena_end_alloc(hf_arena_t *a, unsigned int idx, int fault_mode) {
    unsigned int sz;
    if (idx >= a->slot_count || !a->slots[idx].live) {
        return HF_ARENA_ERR_INVALID;
    }
    sz = a->slots[idx].size;
    a->slots[idx].live = 0;
    a->live_bytes -= sz;
    if (fault_mode == HF_FAULT_ENDED_ALLOC_SHRINKS_BACKING) {
        a->cursor -= sz;
        a->peak_backing_bytes -= sz;
    }
    return HF_ARENA_OK;
}

static unsigned int hf_arena_live_count(const hf_arena_t *a) {
    unsigned int i;
    unsigned int n = 0U;
    for (i = 0U; i < a->slot_count; i++) {
        if (a->slots[i].live) {
            n += 1U;
        }
    }
    return n;
}

static int hf_same_view(const hf_alloc_view_t *actual, const hf_alloc_view_t *saved) {
    return actual->offset == saved->offset && actual->size == saved->size &&
           actual->align == saved->align && actual->live == saved->live;
}

static int hf_arena_state_equal(const hf_arena_t *actual, const hf_arena_t *before) {
    unsigned int i;
    if (actual->capacity != before->capacity || actual->cursor != before->cursor ||
        actual->live_bytes != before->live_bytes || actual->peak_live_bytes != before->peak_live_bytes ||
        actual->peak_backing_bytes != before->peak_backing_bytes ||
        actual->admitted_budget != before->admitted_budget || actual->slot_count != before->slot_count ||
        actual->generation != before->generation ||
        !hf_same_view(&actual->device_grant, &before->device_grant) ||
        actual->cancelled != before->cancelled || actual->release_gate_passed != before->release_gate_passed) {
        return 0;
    }
    for (i = 0U; i < 4U; i++) {
        if (!hf_same_view(&actual->slots[i], &before->slots[i])) {
            return 0;
        }
    }
    for (i = 0U; i < 16U; i++) {
        if (actual->backing.bytes[i] != before->backing.bytes[i]) return 0;
    }
    return 1;
}

static int hf_arena_submit_device(
    hf_arena_t *a,
    unsigned int req_offset,
    unsigned int req_size,
    unsigned int req_align,
    int driver_ready,
    int fault_mode
) {
    unsigned int i;
    if (a->device_grant.live) {
        return HF_ARENA_ERR_GRANT_LIVE;
    }
    if (!driver_ready) {
        if (fault_mode == HF_FAULT_REFUSED_SUBMISSION_MUTATES_BACKING) {
            a->backing.bytes[1] = 0U;
        }
        return HF_ARENA_ERR_SUBMIT_FAILED;
    }
    if (req_size == 0U || req_align == 0U || (req_offset % req_align) != 0U) {
        return HF_ARENA_ERR_INVALID;
    }
    if (req_size > a->capacity || req_offset > a->capacity - req_size) {
        return HF_ARENA_ERR_INVALID;
    }
    for (i = 0U; i < a->slot_count; i++) {
        const hf_alloc_view_t *slot = &a->slots[i];
        if (slot->live && slot->size != 0U &&
            req_offset < slot->offset + slot->size && slot->offset < req_offset + req_size &&
            fault_mode != HF_FAULT_ACCEPTS_OVERLAPPING_SUBMISSION) {
            return HF_ARENA_ERR_OVERLAP;
        }
    }
    if (a->generation == HF_ARENA_MAX_GENERATION &&
        fault_mode != HF_FAULT_WRAP_DEVICE_GENERATION) {
        return HF_ARENA_ERR_GENERATION_EXHAUSTED;
    }
    a->generation += 1U;
    a->device_grant = (hf_alloc_view_t){req_offset, req_size, req_align, 1};
    a->cancelled = 0;
    a->release_gate_passed = 0;
    return HF_ARENA_OK;
}

static int hf_arena_cancel_device(hf_arena_t *a) {
    if (!a->device_grant.live) {
        return HF_ARENA_ERR_INVALID;
    }
    a->cancelled = 1;
    return HF_ARENA_OK;
}

static int hf_arena_complete_device(hf_arena_t *a, unsigned int comp_gen, int fault_mode) {
    if (!a->device_grant.live) {
        return HF_ARENA_ERR_INVALID;
    }
    if (comp_gen != a->generation) {
        if (fault_mode == HF_FAULT_LATE_COMPLETION_RELEASES_NEW_GRANT) {
            a->device_grant.live = 0;
        }
        return HF_ARENA_ERR_STALE_GEN;
    }
    a->device_grant = (hf_alloc_view_t){0};
    return HF_ARENA_OK;
}

static int hf_arena_pass_release_gate(hf_arena_t *a, int fault_mode) {
    if (a->device_grant.live) {
        if (fault_mode == HF_FAULT_RELEASE_GATE_WHILE_ACTIVE) {
            a->release_gate_passed = 1;
            return HF_ARENA_OK;
        }
        return HF_ARENA_ERR_GRANT_LIVE;
    }
    if (hf_arena_live_count(a) != 0U) {
        if (fault_mode == HF_FAULT_RELEASE_GATE_WHILE_ACTIVE) {
            a->release_gate_passed = 1;
            return HF_ARENA_OK;
        }
        return HF_ARENA_ERR_NOT_QUIESCENT;
    }
    a->release_gate_passed = 1;
    return HF_ARENA_OK;
}

static int hf_arena_try_reset(hf_arena_t *a, int fault_mode) {
    unsigned int i;
    if (a->device_grant.live) {
        if (fault_mode == HF_FAULT_RESET_WITH_LIVE_GRANT) {
            a->cursor = 0U;
            a->live_bytes = 0U;
            a->slot_count = 0U;
            return HF_ARENA_OK;
        }
        return HF_ARENA_ERR_GRANT_LIVE;
    }
    if (hf_arena_live_count(a) != 0U) {
        return HF_ARENA_ERR_NOT_QUIESCENT;
    }
    if (!a->release_gate_passed) {
        return HF_ARENA_ERR_NO_RELEASE_GATE;
    }
    a->cursor = 0U;
    a->live_bytes = 0U;
    a->slot_count = 0U;
    for (i = 0U; i < 4U; i++) {
        a->slots[i].live = 0;
    }
    a->cancelled = 0;
    a->release_gate_passed = 0;
    return HF_ARENA_OK;
}

static int hf_check_arena_generation(int fault_mode, hf_arena_obs_t *obs) {
    hf_arena_t a;
    hf_arena_t before;
    unsigned int previous_gen = HF_ARENA_MAX_GENERATION - 1U;
    unsigned int slot, offset;
    int rc;

    hf_arena_init(&a);
    a.generation = previous_gen;
    if (hf_arena_submit_device(&a, 0U, 8U, 8U, 1, HF_FAULT_NONE) != HF_ARENA_OK ||
        a.generation != HF_ARENA_MAX_GENERATION || !a.device_grant.live) return 112;
    obs->max_gen = a.generation;

    before = a;
    if (hf_arena_complete_device(&a, previous_gen, HF_FAULT_NONE) != HF_ARENA_ERR_STALE_GEN ||
        !hf_arena_state_equal(&a, &before)) return 113;
    if (hf_arena_complete_device(&a, HF_ARENA_MAX_GENERATION, HF_FAULT_NONE) != HF_ARENA_OK ||
        a.device_grant.live) return 114;
    if (hf_arena_pass_release_gate(&a, HF_FAULT_NONE) != HF_ARENA_OK ||
        hf_arena_try_reset(&a, HF_FAULT_NONE) != HF_ARENA_OK ||
        a.generation != HF_ARENA_MAX_GENERATION) return 115;

    if (hf_arena_alloc(&a, 1U, 1U, HF_FAULT_NONE, &slot, &offset) != HF_ARENA_OK) return 116;
    a.backing.bytes[offset] = 0xA5U;
    before = a;
    rc = hf_arena_submit_device(&a, 8U, 8U, 8U, 1, fault_mode);
    if (rc != HF_ARENA_ERR_GENERATION_EXHAUSTED || !hf_arena_state_equal(&a, &before)) {
        return HF_FAULT_WRAP_DEVICE_GENERATION;
    }
    obs->sub_generation_exhausted_rc = rc;
    return HF_ARENA_OK;
}

int hf_run_arena_trial(int fault_mode, hf_arena_obs_t *obs) {
    hf_arena_t a;
    hf_arena_t before;
    hf_arena_t right_boundary;
    unsigned int s1 = 0U, s2 = 0U, s_bad = 0U;
    unsigned int off1 = 0U, off2 = 0U, off_bad = 999U;
    int rc;

    hf_arena_init(&a);
    if (((unsigned long)(void *)a.backing.bytes) % 8UL != 0UL) {
        return 90;
    }

    /* 1. alloc(3, align=1) -> offset 0, cursor 3, live 3, backing 3 */
    rc = hf_arena_alloc(&a, 3U, 1U, fault_mode, &s1, &off1);
    if (rc != HF_ARENA_OK || off1 != 0U || a.cursor != 3U || a.live_bytes != 3U) {
        return 91;
    }
    a.backing.bytes[0] = 0xA1U;
    a.backing.bytes[1] = 0xA2U;
    a.backing.bytes[2] = 0xA3U;
    obs->off1 = off1;
    obs->cur1 = a.cursor;
    obs->live1 = a.live_bytes;
    obs->back1 = a.peak_backing_bytes;

    /* 2. alloc(1, align=8) -> offset 8 (5 padding bytes), cursor 9, live 4, backing 9 */
    rc = hf_arena_alloc(&a, 1U, 8U, fault_mode, &s2, &off2);
    if (rc != HF_ARENA_OK || off2 != 8U || a.cursor != 9U || a.live_bytes != 4U) {
        return 92;
    }
    a.backing.bytes[8] = 0xB4U;
    obs->off2 = off2;
    obs->cur2 = a.cursor;
    obs->live2 = a.live_bytes;
    obs->back2 = a.peak_backing_bytes;

    /* 3. alloc(1, align=8) -> EXHAUSTED (17 > 16), cursor remains 9, bytes intact */
    rc = hf_arena_alloc(&a, 1U, 8U, fault_mode, &s_bad, &off_bad);
    if (rc != HF_ARENA_EXHAUSTED) {
        return 93;
    }
    if (a.cursor != 9U) {
        return HF_FAULT_EXHAUSTION_MUTATES_CURSOR;
    }
    if (a.backing.bytes[0] != 0xA1U || a.backing.bytes[1] != 0xA2U ||
        a.backing.bytes[2] != 0xA3U || a.backing.bytes[8] != 0xB4U ||
        a.live_bytes != 4U || a.peak_backing_bytes != 9U) {
        return 94;
    }
    obs->exh_rc = rc;
    obs->cur_exh = a.cursor;

    /* 4. end_alloc(first) -> live 1, cursor 9, backing 9, peak_live 4, peak_back 9, budget 16 */
    rc = hf_arena_end_alloc(&a, s1, fault_mode);
    if (rc != HF_ARENA_OK) {
        return 95;
    }
    if (a.cursor != 9U || a.peak_backing_bytes != 9U) {
        return HF_FAULT_ENDED_ALLOC_SHRINKS_BACKING;
    }
    if (a.live_bytes != 1U || a.peak_live_bytes != 4U || a.admitted_budget != 16U) {
        return 96;
    }
    obs->end1_live = a.live_bytes;
    obs->cur_end1 = a.cursor;
    obs->back_end1 = a.peak_backing_bytes;
    obs->peak_live = a.peak_live_bytes;
    obs->peak_back = a.peak_backing_bytes;
    obs->budget = a.admitted_budget;

    before = a;
    hf_capture_arena_usage(&a, fault_mode, &obs->usage_before_submission);
    rc = hf_arena_submit_device(&a, 0U, 8U, 8U, 0, fault_mode);
    if (rc != HF_ARENA_ERR_SUBMIT_FAILED) {
        return 97;
    }
    if (!hf_arena_state_equal(&a, &before)) {
        return HF_FAULT_REFUSED_SUBMISSION_MUTATES_BACKING;
    }
    obs->sub_fail_rc = rc;

    rc = hf_arena_submit_device(&a, 1U, 8U, 8U, 1, HF_FAULT_NONE);
    if (rc != HF_ARENA_ERR_INVALID || !hf_arena_state_equal(&a, &before)) return 107;
    obs->sub_misaligned_rc = rc;

    rc = hf_arena_submit_device(&a, 16U, 8U, 8U, 1, HF_FAULT_NONE);
    if (rc != HF_ARENA_ERR_INVALID || !hf_arena_state_equal(&a, &before)) return 108;
    obs->sub_out_of_bounds_rc = rc;

    rc = hf_arena_submit_device(&a, 8U, 8U, 8U, 1, fault_mode);
    if (rc != HF_ARENA_ERR_OVERLAP || !hf_arena_state_equal(&a, &before)) {
        return HF_FAULT_ACCEPTS_OVERLAPPING_SUBMISSION;
    }
    obs->sub_overlap_rc = rc;
    hf_capture_arena_usage(&a, fault_mode, &obs->usage_overlap_refused);
    right_boundary = a;
    rc = hf_arena_submit_device(&right_boundary, 9U, 7U, 1U, 1, HF_FAULT_NONE);
    if (rc != HF_ARENA_OK || !right_boundary.device_grant.live ||
        right_boundary.device_grant.offset != 9U || right_boundary.device_grant.size != 7U ||
        right_boundary.device_grant.align != 1U) {
        return 111;
    }
    obs->right_grant = right_boundary.device_grant;
    hf_capture_arena_usage(&right_boundary, fault_mode, &obs->usage_right_boundary);

    /* 6. Submit the extent immediately before the live allocation, then cancel. */
    rc = hf_arena_submit_device(&a, 0U, 8U, 8U, 1, HF_FAULT_NONE);
    if (rc != HF_ARENA_OK || a.generation != 1U || !a.device_grant.live ||
        a.device_grant.offset != 0U || a.device_grant.size != 8U || a.device_grant.align != 8U) {
        return 98;
    }
    obs->gen1 = a.generation;
    obs->left_grant = a.device_grant;

    rc = hf_arena_cancel_device(&a);
    if (rc != HF_ARENA_OK || !a.cancelled || !hf_same_view(&a.device_grant, &obs->left_grant)) {
        return 99;
    }
    obs->cancelled = a.cancelled;
    hf_capture_arena_usage(&a, fault_mode, &obs->usage_cancelled);
    if (obs->usage_cancelled.grant_size != obs->left_grant.size) {
        return HF_FAULT_OMITS_CANCELLED_GRANT;
    }

    before = a;
    rc = hf_arena_alloc(&a, 1U, 1U, fault_mode, &s_bad, &off_bad);
    if (rc != HF_ARENA_ERR_GRANT_LIVE || !hf_arena_state_equal(&a, &before)) {
        return HF_FAULT_ALLOC_WHILE_GRANT_LIVE;
    }
    obs->alloc_grant_live_rc = rc;

    before = a;
    rc = hf_arena_pass_release_gate(&a, fault_mode);
    if (rc != HF_ARENA_ERR_GRANT_LIVE || !hf_arena_state_equal(&a, &before)) {
        return HF_FAULT_RELEASE_GATE_WHILE_ACTIVE;
    }
    obs->gate_grant_live_rc = rc;

    before = a;
    rc = hf_arena_submit_device(&a, 0U, 8U, 8U, 1, HF_FAULT_NONE);
    if (rc != HF_ARENA_ERR_GRANT_LIVE || !hf_arena_state_equal(&a, &before)) return 109;
    obs->sub_busy_rc = rc;

    rc = hf_arena_try_reset(&a, fault_mode);
    if (rc != HF_ARENA_ERR_GRANT_LIVE || !hf_arena_state_equal(&a, &before)) {
        return HF_FAULT_RESET_WITH_LIVE_GRANT;
    }
    obs->reset_ref_rc = rc;

    /* 7. complete(gen 1) -> discharge remaining loan -> release_gate -> reset_and_reissue (gen 2) */
    rc = hf_arena_complete_device(&a, 1U, fault_mode);
    if (rc != HF_ARENA_OK || a.device_grant.live || a.device_grant.offset != 0U ||
        a.device_grant.size != 0U || a.device_grant.align != 0U) {
        return 100;
    }
    obs->comp1_grant_live = a.device_grant.live;
    hf_capture_arena_usage(&a, fault_mode, &obs->usage_completed);

    before = a;
    rc = hf_arena_pass_release_gate(&a, fault_mode);
    if (rc != HF_ARENA_ERR_NOT_QUIESCENT || !hf_arena_state_equal(&a, &before)) {
        return HF_FAULT_RELEASE_GATE_WHILE_ACTIVE;
    }
    obs->gate_unquiesced_rc = rc;

    before = a;
    rc = hf_arena_end_alloc(&a, s1, HF_FAULT_NONE);
    if (rc != HF_ARENA_ERR_INVALID || !hf_arena_state_equal(&a, &before)) return 117;
    obs->double_end_rc = rc;

    before = a;
    rc = hf_arena_try_reset(&a, HF_FAULT_NONE);
    if (rc != HF_ARENA_ERR_NOT_QUIESCENT || !hf_arena_state_equal(&a, &before)) return 110;
    obs->reset_unquiesced_rc = rc;

    rc = hf_arena_end_alloc(&a, s2, HF_FAULT_NONE);
    if (rc != HF_ARENA_OK || a.live_bytes != 0U) {
        return 101;
    }
    if (hf_arena_try_reset(&a, HF_FAULT_NONE) != HF_ARENA_ERR_NO_RELEASE_GATE) {
        return 102;
    }
    rc = hf_arena_pass_release_gate(&a, HF_FAULT_NONE);
    if (rc != HF_ARENA_OK || !a.release_gate_passed) {
        return 103;
    }
    obs->gate_passed = a.release_gate_passed;

    rc = hf_arena_try_reset(&a, HF_FAULT_NONE);
    if (rc != HF_ARENA_OK || a.cursor != 0U || a.live_bytes != 0U ||
        a.peak_live_bytes != 4U || a.peak_backing_bytes != 9U) {
        return 104;
    }

    rc = hf_arena_submit_device(&a, 0U, 8U, 8U, 1, HF_FAULT_NONE);
    if (rc != HF_ARENA_OK || a.generation != 2U || !hf_same_view(&a.device_grant, &obs->left_grant)) {
        return 105;
    }
    obs->gen2 = a.generation;
    hf_capture_arena_usage(&a, fault_mode, &obs->usage_reissued);

    /* 8. late_completion(gen 1) ignored -> gen 2 grant stays live */
    before = a;
    rc = hf_arena_complete_device(&a, 1U, fault_mode);
    if (!hf_arena_state_equal(&a, &before)) {
        return HF_FAULT_LATE_COMPLETION_RELEASES_NEW_GRANT;
    }
    if (rc != HF_ARENA_ERR_STALE_GEN) {
        return 106;
    }
    obs->late_rc = rc;
    obs->grant2_live = a.device_grant.live;
    hf_capture_arena_usage(&a, fault_mode, &obs->usage_stale_completion);

    /* 9. Complete gen 2, pass release gate, reset, and verify post-reset backing reuse & slot exhaustion. */
    {
        unsigned int prev_peak_live;
        unsigned int prev_peak_back;
        unsigned int k;
        if (hf_arena_complete_device(&a, 2U, HF_FAULT_NONE) != HF_ARENA_OK ||
            a.device_grant.live) {
            return 118;
        }
        if (hf_arena_pass_release_gate(&a, HF_FAULT_NONE) != HF_ARENA_OK ||
            !a.release_gate_passed) {
            return 119;
        }
        if (hf_arena_try_reset(&a, HF_FAULT_NONE) != HF_ARENA_OK ||
            a.cursor != 0U || a.live_bytes != 0U || a.slot_count != 0U ||
            a.peak_live_bytes != 4U || a.peak_backing_bytes != 9U) {
            return 120;
        }
        before = a;
        rc = hf_arena_alloc(&a, 1U, 0U, HF_FAULT_NONE, &s_bad, &off_bad);
        if (rc != HF_ARENA_ERR_INVALID || !hf_arena_state_equal(&a, &before)) return 121;
        obs->align0_rc = rc;

        rc = hf_arena_alloc(&a, 1U, 3U, HF_FAULT_NONE, &s_bad, &off_bad);
        if (rc != HF_ARENA_ERR_INVALID || !hf_arena_state_equal(&a, &before)) return 122;
        obs->align3_rc = rc;

        prev_peak_live = a.peak_live_bytes;
        prev_peak_back = a.peak_backing_bytes;
        for (k = 0U; k < 4U; k++) {
            unsigned int sk = 0U;
            unsigned int offk = 0U;
            unsigned int j;
            rc = hf_arena_alloc(&a, 3U, 1U, HF_FAULT_NONE, &sk, &offk);
            if (rc != HF_ARENA_OK || offk != k * 3U || a.slot_count != k + 1U ||
                a.peak_live_bytes < prev_peak_live || a.peak_backing_bytes < prev_peak_back) {
                return 123;
            }
            prev_peak_live = a.peak_live_bytes;
            prev_peak_back = a.peak_backing_bytes;
            for (j = 0U; j < 3U; j++) {
                a.backing.bytes[offk + j] = (unsigned char)(0xC0U + k * 3U + j);
            }
            if (k == 0U) {
                obs->reuse_off0 = offk;
            }
        }
        if (a.backing.bytes[0] != 0xC0U || a.backing.bytes[8] != 0xC8U) return 124;
        obs->reuse_slots = a.slot_count;
        obs->reuse_cur = a.cursor;
        obs->reuse_peak_live = a.peak_live_bytes;
        obs->reuse_peak_back = a.peak_backing_bytes;

        before = a;
        rc = hf_arena_alloc(&a, 1U, 1U, HF_FAULT_NONE, &s_bad, &off_bad);
        if (rc != HF_ARENA_EXHAUSTED || !hf_arena_state_equal(&a, &before)) return 125;
        obs->slot_exh_rc = rc;
    }
    return hf_check_arena_generation(fault_mode, obs);
}
"""

_ARENA_POS_DRIVER_C: Final[str] = """\
#include <stdio.h>
static void hf_print_usage(const char *stage, hf_usage_t usage) {
    printf(" usage_%s=%u:%u:%u:%u", stage, usage.cursor, usage.live_bytes, usage.grant_offset, usage.grant_size);
}

int main(void) {
    hf_arena_obs_t obs;
    int rc = hf_run_arena_trial(HF_FAULT_NONE, &obs);
    if (rc != 0) return rc;
    printf(
        "off1=%u cur1=%u live1=%u back1=%u "
        "off2=%u cur2=%u live2=%u back2=%u "
        "exh=%d cur_exh=%u "
        "end1_live=%u cur_end1=%u back_end1=%u peak_live=%u peak_back=%u budget=%u "
        "sub_fail=%d sub_misaligned=%d sub_out_of_bounds=%d gen1=%u cancel=%d sub_busy=%d "
        "reset_ref=%d comp1=%d reset_unquiesced=%d gate=%d gen2=%u late=%d grant2_live=%d "
        "sub_overlap=%d left_grant=%u:%u:%u right_grant=%u:%u:%u "
        "max_gen=%u sub_generation_exhausted=%d "
        "alloc_grant_live=%d gate_grant_live=%d gate_unquiesced=%d double_end=%d "
        "reuse_off0=%u reuse_slots=%u reuse_cur=%u reuse_peak_live=%u reuse_peak_back=%u "
        "slot_exh=%d align0=%d align3=%d",
        obs.off1, obs.cur1, obs.live1, obs.back1,
        obs.off2, obs.cur2, obs.live2, obs.back2,
        obs.exh_rc, obs.cur_exh,
        obs.end1_live, obs.cur_end1, obs.back_end1, obs.peak_live, obs.peak_back, obs.budget,
        obs.sub_fail_rc, obs.sub_misaligned_rc, obs.sub_out_of_bounds_rc, obs.gen1, obs.cancelled, obs.sub_busy_rc,
        obs.reset_ref_rc, obs.comp1_grant_live, obs.reset_unquiesced_rc, obs.gate_passed,
        obs.gen2, obs.late_rc, obs.grant2_live, obs.sub_overlap_rc,
        obs.left_grant.offset, obs.left_grant.size, obs.left_grant.align,
        obs.right_grant.offset, obs.right_grant.size, obs.right_grant.align,
        obs.max_gen, obs.sub_generation_exhausted_rc,
        obs.alloc_grant_live_rc, obs.gate_grant_live_rc, obs.gate_unquiesced_rc, obs.double_end_rc,
        obs.reuse_off0, obs.reuse_slots, obs.reuse_cur, obs.reuse_peak_live, obs.reuse_peak_back,
        obs.slot_exh_rc, obs.align0_rc, obs.align3_rc
    );
    hf_print_usage("before_submission", obs.usage_before_submission);
    hf_print_usage("overlap_refused", obs.usage_overlap_refused);
    hf_print_usage("cancelled", obs.usage_cancelled);
    hf_print_usage("completed", obs.usage_completed);
    hf_print_usage("reissued", obs.usage_reissued);
    hf_print_usage("stale_completion", obs.usage_stale_completion);
    hf_print_usage("right_boundary", obs.usage_right_boundary);
    putchar('\\n');
    return 0;
}
"""

_ARENA_CCOMP_DRIVER_C: Final[str] = """\
int main(void) {
    hf_arena_obs_t obs;
    int rc = hf_run_arena_trial(HF_FAULT_NONE, &obs);
    if (rc != 0) return rc;
    if (obs.off1 != 0U || obs.cur1 != 3U || obs.live1 != 3U || obs.back1 != 3U) return 201;
    if (obs.off2 != 8U || obs.cur2 != 9U || obs.live2 != 4U || obs.back2 != 9U) return 202;
    if (obs.exh_rc != HF_ARENA_EXHAUSTED || obs.cur_exh != 9U) return 203;
    if (obs.end1_live != 1U || obs.cur_end1 != 9U || obs.back_end1 != 9U) return 204;
    if (obs.peak_live != 4U || obs.peak_back != 9U || obs.budget != 16U) return 205;
    if (obs.sub_fail_rc != HF_ARENA_ERR_SUBMIT_FAILED || obs.sub_misaligned_rc != HF_ARENA_ERR_INVALID ||
        obs.sub_out_of_bounds_rc != HF_ARENA_ERR_INVALID || obs.gen1 != 1U) return 206;
    if (obs.cancelled != 1 || obs.sub_busy_rc != HF_ARENA_ERR_GRANT_LIVE ||
        obs.reset_ref_rc != HF_ARENA_ERR_GRANT_LIVE) return 207;
    if (obs.comp1_grant_live != 0 || obs.reset_unquiesced_rc != HF_ARENA_ERR_NOT_QUIESCENT ||
        obs.gate_passed != 1) return 208;
    if (obs.gen2 != 2U || obs.late_rc != HF_ARENA_ERR_STALE_GEN || obs.grant2_live != 1) return 209;
    if (obs.sub_overlap_rc != HF_ARENA_ERR_OVERLAP ||
        obs.left_grant.offset != 0U || obs.left_grant.size != 8U || obs.left_grant.align != 8U ||
        obs.right_grant.offset != 9U || obs.right_grant.size != 7U || obs.right_grant.align != 1U) return 210;
    if (obs.max_gen != HF_ARENA_MAX_GENERATION ||
        obs.sub_generation_exhausted_rc != HF_ARENA_ERR_GENERATION_EXHAUSTED) return 211;
    if (obs.alloc_grant_live_rc != HF_ARENA_ERR_GRANT_LIVE ||
        obs.gate_grant_live_rc != HF_ARENA_ERR_GRANT_LIVE ||
        obs.gate_unquiesced_rc != HF_ARENA_ERR_NOT_QUIESCENT ||
        obs.double_end_rc != HF_ARENA_ERR_INVALID) return 212;
    if (obs.reuse_off0 != 0U || obs.reuse_slots != 4U || obs.reuse_cur != 12U ||
        obs.reuse_peak_live != 12U || obs.reuse_peak_back != 12U ||
        obs.slot_exh_rc != HF_ARENA_EXHAUSTED ||
        obs.align0_rc != HF_ARENA_ERR_INVALID ||
        obs.align3_rc != HF_ARENA_ERR_INVALID) return 213;
    return 0;
}
"""

_ARENA_FAULT_CONTROLS: Final[tuple[tuple[str, str, int], ...]] = (
    ("exhaustion_mutates_cursor", "HF_FAULT_EXHAUSTION_MUTATES_CURSOR", 11),
    ("reset_with_live_grant", "HF_FAULT_RESET_WITH_LIVE_GRANT", 12),
    ("late_completion_releases_new_grant", "HF_FAULT_LATE_COMPLETION_RELEASES_NEW_GRANT", 13),
    ("ended_alloc_shrinks_backing", "HF_FAULT_ENDED_ALLOC_SHRINKS_BACKING", 14),
    ("refused_submission_mutates_backing", "HF_FAULT_REFUSED_SUBMISSION_MUTATES_BACKING", 15),
    ("accepts_overlapping_submission", "HF_FAULT_ACCEPTS_OVERLAPPING_SUBMISSION", 16),
    ("wraps_device_generation", "HF_FAULT_WRAP_DEVICE_GENERATION", 17),
    ("omits_cancelled_grant", "HF_FAULT_OMITS_CANCELLED_GRANT", 18),
    ("alloc_while_grant_live", "HF_FAULT_ALLOC_WHILE_GRANT_LIVE", 19),
    ("release_gate_while_active", "HF_FAULT_RELEASE_GATE_WHILE_ACTIVE", 20),
)


def _resolve_optional_ccomp(ccomp_path: Path | None) -> Path | None:
    resolved = first_slice._resolve_ccomp(ccomp_path)
    if resolved is not None:
        return resolved
    if ccomp_path is None and FREEHOLD_CCOMP_PATH.is_file():
        return FREEHOLD_CCOMP_PATH.resolve()
    return None


def _run_model_check(root: Path) -> dict[str, object]:
    example_path = root / "examples" / "arena_lifecycle.hf"
    source = example_path.read_bytes()
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    result = model_check.check(source, parsed, "ArenaLifecycle")
    if result.get("status") != "safe":
        raise ValueError(f"ArenaLifecycle model check was not safe: {result!r}")
    states_raw = result.get("states")
    transitions_raw = result.get("transitions")
    digest_raw = result.get("source_sha256")
    if (
        isinstance(states_raw, bool)
        or not isinstance(states_raw, int)
        or isinstance(transitions_raw, bool)
        or not isinstance(transitions_raw, int)
        or not isinstance(digest_raw, str)
    ):
        raise TypeError(f"unexpected model_check result shape: {result!r}")
    return {
        "source": "examples/arena_lifecycle.hf",
        "machine": "ArenaLifecycle",
        "verdict": "safe",
        "states_explored": states_raw,
        "transitions_evaluated": transitions_raw,
        "source_sha256": digest_raw,
    }


def _run_rocq_replay(root: Path, *, replay_rocq: bool) -> dict[str, object]:
    rocq_path = root / "tools" / "rocq" / "arena_systems_trial.v"
    rocq_source = rocq_path.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    if solver_ledger.ledger(rocq_source):
        raise ValueError("arena_systems_trial.v must declare zero axioms")
    reported_axioms: list[str] = []
    if replay_rocq:
        reported, _, _ = rocq_cache.verify_gallina_units(
            [("arena_systems_trial.v", rocq_source.encode("utf-8"))],
            audit_imports=("arena_systems_trial",),
            theorem_refs=[f"ArenaSystemsTrial.{name}" for name in ARENA_SYSTEMS_THEOREMS],
            module_name="ArenaSystemsTrial",
            audit_filename="AuditArenaSystemsTrial.v",
            prefix="holdfast-arena-trial-rocq-",
        )
        reported_axioms = list(reported)
        if reported_axioms:
            raise ValueError(f"rocqchk reported unexpected axioms: {reported_axioms!r}")
    return {
        "source": "tools/rocq/arena_systems_trial.v",
        "module": "ArenaSystemsTrial",
        "theorems": list(ARENA_SYSTEMS_THEOREMS),
        "verified": replay_rocq,
        "axioms": reported_axioms,
        "source_sha256": sha256_bytes(rocq_source.encode("utf-8")),
    }


def _run_c_arena_oracle(*, ccomp_path: Path | None = None) -> dict[str, object]:
    resolved_ccomp = _resolve_optional_ccomp(ccomp_path)
    opt_results: dict[str, dict[str, object]] = {}
    first_stdout: str | None = None

    with tempfile.TemporaryDirectory(prefix="holdfast-q25bs-c-") as tmp:
        tmp_dir = Path(tmp)

        freestanding_c = tmp_dir / "arena_freestanding.c"
        freestanding_o = tmp_dir / "arena_freestanding.o"
        freestanding_c.write_text(f"{_ARENA_ORACLE_C}\n", encoding="utf-8", newline="\n")
        free_comp = subprocess.run(
            [
                "cc",
                "-std=c11",
                "-ffreestanding",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-c",
                str(freestanding_c),
                "-o",
                str(freestanding_o),
            ],
            capture_output=True,
            text=True,
            check=False,
            timeout=60,
        )
        if free_comp.returncode != 0:
            raise RuntimeError(
                f"Q25bs freestanding C11 compilation failed:\n{free_comp.stderr.strip()}"
            )

        pos_c = tmp_dir / "arena_pos.c"
        pos_c.write_text(
            f"{_ARENA_ORACLE_C}\n{_ARENA_POS_DRIVER_C}\n",
            encoding="utf-8",
            newline="\n",
        )
        for opt in ("-O0", "-O2"):
            exe = tmp_dir / f"arena_pos_{opt[1:]}"
            comp = subprocess.run(
                [
                    "cc",
                    "-std=c11",
                    opt,
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    str(pos_c),
                    "-o",
                    str(exe),
                ],
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"Q25bs C11 compilation failed at {opt}:\n{comp.stderr.strip()}")
            run = subprocess.run([str(exe)], cwd=exe.parent, capture_output=True, text=True, check=False, timeout=60)
            if run.returncode != 0:
                raise RuntimeError(
                    f"Q25bs C11 oracle exited {run.returncode} at {opt}: {run.stderr.strip()}"
                )
            if run.stdout != _ARENA_EXPECTED_STDOUT:
                raise ValueError(
                    f"Q25bs C11 stdout mismatch at {opt}: "
                    f"expected {_ARENA_EXPECTED_STDOUT!r}, got {run.stdout!r}"
                )
            if first_stdout is None:
                first_stdout = run.stdout
            opt_results[opt] = {
                "returncode": run.returncode,
                "stdout": run.stdout,
                "stdout_sha256": sha256_bytes(run.stdout.encode("utf-8")),
            }

        fault_reports: list[dict[str, object]] = []
        seen_exit_codes: set[int] = set()
        for fault_name, fault_macro, expected_exit in _ARENA_FAULT_CONTROLS:
            fault_c = tmp_dir / f"arena_fault_{fault_name}.c"
            fault_exe = tmp_dir / f"arena_fault_{fault_name}"
            driver_c = f"int main(void) {{ hf_arena_obs_t obs; return hf_run_arena_trial({fault_macro}, &obs); }}\n"
            fault_c.write_text(
                f"{_ARENA_ORACLE_C}\n{driver_c}",
                encoding="utf-8",
                newline="\n",
            )
            comp = subprocess.run(
                [
                    "cc",
                    "-std=c11",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    str(fault_c),
                    "-o",
                    str(fault_exe),
                ],
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise RuntimeError(
                    f"Q25bs fault control {fault_name} compile failed:\n{comp.stderr.strip()}"
                )
            run = subprocess.run([str(fault_exe)], cwd=fault_exe.parent, capture_output=True, text=True, check=False, timeout=60)
            if run.returncode != expected_exit or run.returncode == 0:
                raise ValueError(
                    f"Q25bs fault control {fault_name}: expected exit {expected_exit}, got {run.returncode}"
                )
            if run.returncode in seen_exit_codes:
                raise ValueError(f"duplicate fault exit code {run.returncode} for {fault_name}")
            seen_exit_codes.add(run.returncode)
            fault_reports.append({
                "name": fault_name,
                "caught": True,
                "exit_code": run.returncode,
                "expected_exit": expected_exit,
            })

        if resolved_ccomp is not None:
            ccomp_c = tmp_dir / "arena_ccomp.c"
            ccomp_c.write_text(
                f"{_ARENA_ORACLE_C}\n{_ARENA_CCOMP_DRIVER_C}\n",
                encoding="utf-8",
                newline="\n",
            )
            comp_res = compiler_diff.compile_c([str(resolved_ccomp)], ccomp_c, tmp_dir / "ccomp_out")
            if comp_res.exit_code != 0:
                raise RuntimeError(f"FreeHold CompCert failed on Q25bs oracle: {comp_res.output}")
            compcert_sail: dict[str, object] = {
                "available": True,
                "ccomp": str(resolved_ccomp),
                "exit_code": comp_res.exit_code,
                "assembly_sha256": comp_res.stream_sha256,
                "assembly_line_count": comp_res.assembly_line_count,
            }
        else:
            compcert_sail = {
                "available": False,
                "reason": "FreeHold ccomp executable not available",
            }

    return {
        "freestanding_c11_checked": True,
        "stdout": first_stdout or "",
        "optimizations": opt_results,
        "fault_controls": fault_reports,
        "compcert_sail": compcert_sail,
    }


def _device_usage(observation: str) -> dict[str, int]:
    cursor, live_bytes, grant_offset, grant_size = map(int, observation.split(":"))
    grant_outside_bump = max(0, grant_offset + grant_size - max(cursor, grant_offset))
    return {
        "live_payload_bytes": live_bytes + grant_size,
        "backing_consumed_bytes": cursor + grant_outside_bump,
    }


def qualify_arena_trial(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Run the Q25bs fixed-capacity bump arena and async device lifecycle qualification."""
    resolved_root = root.resolve()
    model_report = _run_model_check(resolved_root)
    rocq_report = _run_rocq_replay(resolved_root, replay_rocq=replay_rocq)
    c11_report = _run_c_arena_oracle(ccomp_path=ccomp_path)
    observed = {name: value for name, _, value in
                (field.partition("=") for field in cast("str", c11_report["stdout"]).split())}
    peak_live = int(observed["peak_live"])
    peak_backing = int(observed["peak_back"])
    device_usage = {
        stage: _device_usage(observed[f"usage_{stage}"])
        for stage in ("before_submission", "overlap_refused", "cancelled", "completed", "reissued", "stale_completion")
    }
    return {
        "schema": 1,
        "item": "Q25bs",
        "accepted": True,
        "production_admission": False,
        "open_admission_blockers": {
            "Q25ej": "Real device driver and DMA binding remain open",
            "Q25am-Q25aq": "CHERI target admission remains open",
        },
        "model_check": model_report,
        "rocq": rocq_report,
        "workload": {
            "first_alloc_offset": int(observed["off1"]),
            "first_alloc_size": 3,
            "first_alloc_align": 1,
            "second_alloc_offset": int(observed["off2"]),
            "second_alloc_size": 1,
            "second_alloc_align": 8,
            "padding_bytes": int(observed["off2"]) - int(observed["cur1"]),
            "exhausted_attempted_end": 17,
            "cursor_after_workload": int(observed["cur_end1"]),
            "live_bytes_after_end_first": int(observed["end1_live"]),
            "peak_live_payload_bytes": peak_live,
            "peak_backing_consumed_bytes": peak_backing,
            "admitted_memory_budget_bytes": int(observed["budget"]),
            "reissued_generation": int(observed["gen2"]),
            "reissued_grant_live_after_late_completion": observed["grant2_live"] == "1",
            "alloc_while_grant_live_rc": int(observed["alloc_grant_live"]),
            "release_gate_while_grant_live_rc": int(observed["gate_grant_live"]),
            "release_gate_while_unquiesced_rc": int(observed["gate_unquiesced"]),
            "double_end_alloc_rc": int(observed["double_end"]),
            "post_reset_first_offset": int(observed["reuse_off0"]),
            "post_reset_slots_filled": int(observed["reuse_slots"]),
            "post_reset_cursor": int(observed["reuse_cur"]),
            "post_reset_peak_live_bytes": int(observed["reuse_peak_live"]),
            "post_reset_peak_backing_bytes": int(observed["reuse_peak_back"]),
            "slot_table_exhausted_rc": int(observed["slot_exh"]),
            "invalid_align_zero_rc": int(observed["align0"]),
            "invalid_align_three_rc": int(observed["align3"]),
        },
        "device_workload": {
            "peak_live_payload_bytes": max(peak_live, *(state["live_payload_bytes"] for state in device_usage.values())),
            "peak_backing_consumed_bytes": max(peak_backing, *(state["backing_consumed_bytes"] for state in device_usage.values())),
            "state_usage": device_usage,
            "right_boundary_usage": _device_usage(observed["usage_right_boundary"]),
        },
        "c11_oracle": c11_report,
    }


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for the Q25bs fixed-capacity arena systems trial."""
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--root",
        type=Path,
        default=TOOLS_DIR.parent,
        help="Repository root directory",
    )
    ap.add_argument(
        "--ccomp",
        type=Path,
        default=None,
        help="Optional FreeHold CompCert 3.17 ccomp executable path",
    )
    ap.add_argument(
        "--no-rocq",
        action="store_true",
        help="Skip live Rocq 9.3.0 / rocqchk replay (still checks minimal CIC profile)",
    )
    parsed = ap.parse_args(argv)
    report = qualify_arena_trial(
        parsed.root,
        ccomp_path=parsed.ccomp,
        replay_rocq=not parsed.no_rocq,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
