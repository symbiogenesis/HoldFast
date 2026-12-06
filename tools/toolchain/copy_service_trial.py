# SPDX-License-Identifier: Apache-2.0
"""Q25bb independent copy-service trial: Rocq laws, C11/CompCert ABI replay, fault controls, and package evolution.

Contract owners:
- [Q25bb](../../PLAN.md#q25bb)
- [Frozen client header](../tests/fixtures/q25bb-copy-client.h)
- [Frozen client source](../tests/fixtures/q25bb-copy-client.c)
- [Copy-service laws](../rocq/copy_service_laws.v)
- [Copy-service HoldFast core](../../examples/copy_service.hf)
- [Adoption criteria](../../docs/assurance/workflow-contract.md#first-release-qualification-and-adoption)
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import tempfile
import time
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Final, cast

from toolchain import (
    compiler_diff,
    copy_live_id_binding,
    elaborate,
    first_slice,
    gallina_module_name,
    mathematical_authoring,
    package_evidence,
    packages,
    parser,
    proofenv,
    release_effects,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import file_sha256, inner_worker_budget, sha256_bytes

COPY_SERVICE_EXAMPLE: Final = Path("examples/copy_service.hf")
COPY_SERVICE_LAWS_V: Final = Path("tools/rocq/copy_service_laws.v")
COPY_CLIENT_H: Final = Path("tools/tests/fixtures/q25bb-copy-client.h")
COPY_CLIENT_C: Final = Path("tools/tests/fixtures/q25bb-copy-client.c")

COPY_SERVICE_THEOREMS: Final[tuple[str, ...]] = (
    "occupancy_wrap_exact",
    "occupancy_empty_vs_full_distinct",
    "represented_live_id_scan_exact",
    "represented_live_id_scan_membership",
    "wrapped_live_id_scan_witness",
    "reclaim_refused_while_readers_active",
    "fifo_submit_take_order",
    "staged_snapshot_immune_to_source_mutation",
    "take_initializes_prefix_preserves_suffix",
    "refusals_preserve_ring_and_outputs",
    "disjoint_views_preserved",
    "overlapping_views_refused",
    "opaque_caller_survives_rep_change",
    "weakened_law_refuses_caller",
    "tightened_limit_excludes_frozen_caller",
)

PENDING_EXTERNAL_PRODUCERS: Final[dict[str, str]] = {
    "Q35*": "VerifiedOS qualified Sail emitter, production support, bindings, and kernel-closed replay",
    "Q39": (
        "VerifiedOS Q39-i qualified the locked purecap compiler builds and consumer replays. "
        "Q39-ii still requires passing Host CI and cold Guest CI for the settled compiler and consumers."
    ),
    "Q43": (
        "VerifiedOS Q43-i qualified unchanged complete-tier compiler reuse locally. "
        "Q43-ii still requires passing Host CI and cold Guest CI for the settled reuse inputs."
    ),
    "M7.1": (
        "VerifiedOS M7.1d-i qualified the standalone copy-service product. The trial still requires the "
        "authenticated installed image and capability wiring (M7.1a-ii / M7.1d-ii), qualified per-case cycles, "
        "installed per-class storage peaks, and independent exact-image admission (M7.1c and Q2c)."
    ),
    "Q25am": "machine-logic operational/resource interpretation and adequacy on qualified canonical Sail",
    "Q25an": "concrete CHERI-RISC-V byte, frame, initialization, and scoped-resource laws over canonical Sail",
    "Q25ao": "retained source-to-target Clight/CompCert refinement through CHERI-CompCert to canonical Sail",
    "Q25ap": "contextual security preservation at the installed purecap service endpoint",
    "Q25aq": "independently checked TAL and exact-image admission receipt",
}

_ANNOTATION_RE: Final = re.compile(
    r"\b(?:requires|ensures|effect|invariant|assert|proof|theorem|lemma)\b|~>"
)

_EXPECTED_FAULT_EXITS: Final[dict[str, int]] = {
    "wrong_payload_boundary": 15,      # HOLDFAST_COPY_TRIAL_PAYLOAD_OVER_LIMIT
    "mutated_staged_prefix": 7,        # HOLDFAST_COPY_TRIAL_SNAPSHOT
    "corrupted_untouched_suffix": 8,   # HOLDFAST_COPY_TRIAL_SUFFIX
    "mutated_refusal_output": 2,       # HOLDFAST_COPY_TRIAL_EMPTY
}

_EXPECTED_FOOTPRINT_FAULT_EXITS: Final[dict[str, int]] = {
    "read_caller_on_refused_submit": 21,
    "read_past_accepted_submit": 22,
    "write_dest_on_refused_take": 23,
    "write_past_accepted_take": 24,
    "mutate_staging_on_refused_submit": 25,
    "scan_only_oldest_live_id": 27,
    "scan_all_physical_slots": 28,
}

_FOOTPRINT_OBSERVATION_CHECKS: Final[tuple[str, ...]] = (
    "refused_submit_zero_caller_reads_and_staging_unchanged",
    "accepted_submit_reads_only_accepted_prefix",
    "refused_take_zero_destination_writes_and_ring_unchanged",
    "accepted_take_writes_only_payload_and_preserves_suffix",
    "wrapped_duplicate_refused_without_caller_reads_or_ring_changes",
    "retired_id_reused_with_stale_metadata_outside_live_interval",
)

_ADAPTER_FOOTPRINT_C: Final = """/* SPDX-License-Identifier: Apache-2.0 */
#ifdef HOLDFAST_COPY_TRIAL_HOST
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE
#endif
#include <stddef.h>
#include <stdint.h>
#include "vos_copy_service.h"

static void fp_fill(uint8_t *buf, size_t count, uint8_t value)
{
    size_t i;
    for (i = 0u; i < count; ++i) {
        buf[i] = value;
    }
}

static int fp_bytes_equal(const uint8_t *a, const uint8_t *b, size_t count)
{
    size_t i;
    for (i = 0u; i < count; ++i) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static int fp_all_eq(const uint8_t *buf, size_t count, uint8_t value)
{
    size_t i;
    for (i = 0u; i < count; ++i) {
        if (buf[i] != value) {
            return 0;
        }
    }
    return 1;
}

int holdfast_footprint_call_init(vos_copy_ring *ring, uint32_t generation)
{
    return vos_copy_init_generation(ring, generation);
}

size_t holdfast_footprint_call_limit(uint32_t op)
{
    return vos_copy_payload_limit(op);
}

int holdfast_footprint_call_submit(
    vos_copy_ring *ring,
    uint32_t generation,
    uint32_t request_id,
    uint32_t op,
    const uint8_t *source,
    size_t extent,
    size_t length,
    uint32_t *signal)
{
    return vos_copy_submit(ring, generation, request_id, op, source, extent, length, signal);
}

int holdfast_footprint_call_take(
    vos_copy_ring *ring,
    uint8_t *destination,
    size_t capacity,
    size_t *length,
    uint32_t *request_id)
{
    return vos_copy_take(ring, destination, capacity, length, request_id);
}

int holdfast_footprint_freestanding_roundtrip(
    vos_copy_ring *ring,
    const uint8_t *source,
    size_t extent,
    size_t length,
    uint8_t *destination,
    size_t capacity)
{
    uint32_t signal = 17u;
    uint32_t request = 19u;
    size_t out_len = 23u;
    uint8_t *scratch;
    if (ring == NULL || source == NULL || destination == NULL) {
        return 26;
    }
    if (length == 0u || length > extent || capacity <= length) {
        return 26;
    }
    if (vos_copy_payload_limit(0u) != VOS_COPY_MAX_PAYLOAD || vos_copy_payload_limit(3u) != 64u) {
        return 26;
    }
    if (vos_copy_init_generation(ring, 1u) != 1) {
        return 26;
    }
    scratch = ring->backing + VOS_COPY_IO_BASE;
    fp_fill(scratch, VOS_COPY_IO_BYTES, 0xCCu);
    fp_fill(destination, capacity, 0xA5u);

    if (vos_copy_take(ring, destination, capacity, &out_len, &request) != 0) {
        return 23;
    }
    if (out_len != 23u || request != 19u || !fp_all_eq(destination, capacity, 0xA5u)
        || !fp_all_eq(scratch, VOS_COPY_IO_BYTES, 0xCCu)) {
        return 23;
    }
    if (vos_copy_submit(ring, 2u, 7u, 0u, source, extent, length, &signal) != 0
        || signal != 17u || !fp_all_eq(scratch, VOS_COPY_IO_BYTES, 0xCCu)) {
        return 21;
    }
    if (vos_copy_submit(ring, 1u, 7u, 0u, source, extent, length, &signal) != 1 || signal != 0u) {
        return 22;
    }
    if (!fp_bytes_equal(scratch, source, length)
        || !fp_all_eq(scratch + length, VOS_COPY_IO_BYTES - length, 0xCCu)) {
        return 22;
    }
    fp_fill(scratch, VOS_COPY_IO_BYTES, 0xCCu);
    if (vos_copy_submit(ring, 1u, 7u, 0u, source, extent, length, &signal) != 0
        || !fp_all_eq(scratch, VOS_COPY_IO_BYTES, 0xCCu)) {
        return 21;
    }
    if (vos_copy_take(ring, destination, capacity, &out_len, &request) != 1
        || out_len != length || request != 7u) {
        return 24;
    }
    if (!fp_bytes_equal(destination, source, out_len)
        || !fp_all_eq(destination + out_len, capacity - out_len, 0xA5u)
        || !fp_all_eq(scratch + out_len, VOS_COPY_IO_BYTES - out_len, 0xCCu)) {
        return 24;
    }
    return 0;
}

#ifdef HOLDFAST_COPY_TRIAL_HOST
#include <string.h>
#include <sys/mman.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

static int probe_refused_submit_zero_read(
    vos_copy_ring *ring,
    uint32_t generation,
    uint32_t request_id,
    uint32_t op,
    const uint8_t *guarded_source,
    size_t extent,
    size_t length)
{
    pid_t pid = fork();
    if (pid < 0) {
        return 26;
    }
    if (pid == 0) {
        uint32_t signal = 17u;
        int ok = holdfast_footprint_call_submit(
            ring, generation, request_id, op, guarded_source, extent, length, &signal);
        if (ok != 0 || signal != 17u) {
            _exit(21);
        }
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) {
        return 26;
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        return 21;
    }
    return 0;
}

static int probe_accepted_submit_prefix_read(
    vos_copy_ring *ring,
    uint32_t request_id,
    uint32_t op,
    const uint8_t *guarded_source,
    size_t extent,
    size_t length)
{
    pid_t pid = fork();
    if (pid < 0) {
        return 26;
    }
    if (pid == 0) {
        uint32_t signal = 17u;
        int ok = holdfast_footprint_call_submit(
            ring, 1u, request_id, op, guarded_source, extent, length, &signal);
        if (ok != 1 || signal != 0u) {
            _exit(22);
        }
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) {
        return 26;
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        return 22;
    }
    return 0;
}

static int probe_refused_take_zero_write(
    vos_copy_ring *ring,
    uint8_t *readonly_destination,
    size_t capacity)
{
    pid_t pid = fork();
    if (pid < 0) {
        return 26;
    }
    if (pid == 0) {
        size_t out_len = 23u;
        uint32_t out_req = 19u;
        int ok = holdfast_footprint_call_take(
            ring, readonly_destination, capacity, &out_len, &out_req);
        if (ok != 0 || out_len != 23u || out_req != 19u) {
            _exit(23);
        }
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) {
        return 26;
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        return 23;
    }
    return 0;
}

static int probe_accepted_take_prefix_write(
    vos_copy_ring *ring,
    uint8_t *guarded_destination,
    size_t capacity,
    size_t expected_len,
    uint32_t expected_req,
    const uint8_t *expected_bytes)
{
    pid_t pid = fork();
    if (pid < 0) {
        return 26;
    }
    if (pid == 0) {
        size_t out_len = 23u;
        uint32_t out_req = 19u;
        int ok = holdfast_footprint_call_take(
            ring, guarded_destination, capacity, &out_len, &out_req);
        if (ok != 1 || out_len != expected_len || out_req != expected_req) {
            _exit(24);
        }
        if (!fp_bytes_equal(guarded_destination, expected_bytes, expected_len)) {
            _exit(24);
        }
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) {
        return 26;
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        return 24;
    }
    return 0;
}

static int check_refused_submit_unchanged(
    vos_copy_ring *ring,
    vos_copy_ring *saved_ring,
    uint32_t generation,
    uint32_t request_id,
    uint32_t op,
    const uint8_t *source,
    size_t extent,
    size_t length)
{
    uint32_t signal = 17u;
    memcpy(saved_ring, ring, sizeof(*ring));
    if (holdfast_footprint_call_submit(
            ring, generation, request_id, op, source, extent, length, &signal) != 0
        || signal != 17u) {
        return 21;
    }
    if (memcmp(ring, saved_ring, sizeof(*ring)) != 0) {
        return 25;
    }
    return 0;
}

static int check_refused_take_unchanged(
    vos_copy_ring *ring,
    vos_copy_ring *saved_ring,
    uint8_t *destination,
    size_t capacity)
{
    size_t out_len = 23u;
    uint32_t out_req = 19u;
    fp_fill(destination, 128u, 0xA5u);
    memcpy(saved_ring, ring, sizeof(*ring));
    if (holdfast_footprint_call_take(ring, destination, capacity, &out_len, &out_req) != 0
        || out_len != 23u || out_req != 19u
        || !fp_all_eq(destination, 128u, 0xA5u)
        || memcmp(ring, saved_ring, sizeof(*ring)) != 0) {
        return 23;
    }
    return 0;
}

static int check_wrapped_live_ids(vos_copy_ring *ring, vos_copy_ring *snapshot, const uint8_t *guarded_source)
{
    const uint32_t first = 0x12345678u;
    const uint32_t second = 0x92345678u;
    const uint8_t first_byte = 1u, second_byte = 2u, reused_byte = 3u;
    const uint8_t first_id_le[4] = {0x78u, 0x56u, 0x34u, 0x12u};
    const size_t stride = VOS_COPY_META_BYTES / VOS_COPY_CAPACITY;
    const size_t retired = VOS_COPY_META_BYTES - stride;
    uint32_t signal = 17u, id = 0u;
    size_t length = 0u;
    uint8_t dst = 0u;
    uint32_t i;
    int rc;

    if (vos_copy_init_generation(ring, 1u) != 1) {
        return 26;
    }
    for (i = 0u; i < VOS_COPY_INDEX_SPAN - 1u; ++i) {
        if (vos_copy_submit(ring, 1u, i, 0u, &first_byte, 1u, 1u, &signal) != 1
            || vos_copy_take(ring, &dst, 1u, &length, &id) != 1 || id != i) {
            return 26;
        }
    }
    if (vos_copy_submit(ring, 1u, first, 0u, &first_byte, 1u, 1u, &signal) != 1
        || vos_copy_submit(ring, 1u, second, 0u, &second_byte, 1u, 1u, &signal) != 1
        || ring->hdr.Consumed != 255u || ring->hdr.Produced != 1u
        || memcmp(ring->backing + retired, first_id_le, sizeof(first_id_le)) != 0) {
        return 26;
    }
    rc = check_refused_submit_unchanged(ring, snapshot, 1u, first, 0u, &first_byte, 1u, 1u);
    if (rc == 0) {
        rc = check_refused_submit_unchanged(ring, snapshot, 1u, second, 0u, &second_byte, 1u, 1u);
    }
    if (rc != 0 || probe_refused_submit_zero_read(ring, 1u, second, 0u, guarded_source, 1u, 1u) != 0) {
        return 27;
    }

    if (vos_copy_take(ring, &dst, 1u, &length, &id) != 1 || length != 1u || id != first || dst != first_byte) {
        return 26;
    }
    /* Restore the retired slot's previous accepted metadata outside the current live interval. */
    memcpy(ring->backing + retired, snapshot->backing + retired, stride);
    if (vos_copy_submit(ring, 1u, first, 0u, &reused_byte, 1u, 1u, &signal) != 1
        || vos_copy_take(ring, &dst, 1u, &length, &id) != 1 || id != second || length != 1u || dst != second_byte
        || vos_copy_take(ring, &dst, 1u, &length, &id) != 1 || id != first || length != 1u || dst != reused_byte) {
        return 28;
    }
    return 0;
}

int main(void)
{
    static vos_copy_ring ring;
    static vos_copy_ring saved_ring;
    static vos_copy_ring rt_ring;
    static uint8_t readable_src[VOS_COPY_MAX_PAYLOAD + 16u];
    static uint8_t writable_dst[128u];
    static uint8_t rt_src[16u];
    static uint8_t rt_dst[16u];
    long raw_page_size;
    size_t page_size;
    uint8_t *pages;
    uint8_t *page0;
    uint8_t *page1;
    uint32_t signal = 17u;
    size_t out_len = 0u;
    uint32_t out_req = 0u;
    int rc;
    size_t i;

    raw_page_size = sysconf(_SC_PAGESIZE);
    if (raw_page_size <= 0) {
        return 26;
    }
    page_size = (size_t)raw_page_size;
    pages = (uint8_t *)mmap(NULL, page_size * 2u, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (pages == MAP_FAILED) {
        return 26;
    }
    page0 = pages;
    page1 = pages + page_size;
    if (mprotect(page1, page_size, PROT_NONE) != 0) {
        munmap(pages, page_size * 2u);
        return 26;
    }

    for (i = 0u; i < sizeof(readable_src); ++i) {
        readable_src[i] = (uint8_t)((i * 7u + 3u) & 0xFFu);
    }

    memset(&ring, 0, sizeof(ring));
    if (holdfast_footprint_call_init(&ring, 1u) != 1) {
        munmap(pages, page_size * 2u);
        return 26;
    }
    fp_fill(ring.backing + VOS_COPY_IO_BASE, VOS_COPY_IO_BYTES, 0xCCu);

    /* 1. Refused take on empty ring: 0 destination bytes written and ring unchanged. */
    rc = check_refused_take_unchanged(&ring, &saved_ring, writable_dst, 64u);
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }
    if (mprotect(page0, page_size, PROT_READ) != 0) {
        munmap(pages, page_size * 2u);
        return 26;
    }
    rc = probe_refused_take_zero_write(&ring, page0, 64u);
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }

    /* 2. Refused submit cases: 0 caller bytes read and staging/ring unchanged. */
    rc = check_refused_submit_unchanged(&ring, &saved_ring, 1u, 1u, 3u, readable_src, 65u, 65u);
    if (rc == 0) {
        rc = check_refused_submit_unchanged(
            &ring, &saved_ring, 1u, 2u, 0u, readable_src,
            VOS_COPY_MAX_PAYLOAD + 1u, VOS_COPY_MAX_PAYLOAD + 1u);
    }
    if (rc == 0) {
        rc = check_refused_submit_unchanged(&ring, &saved_ring, 2u, 3u, 0u, readable_src, 4u, 4u);
    }
    if (rc == 0) {
        rc = check_refused_submit_unchanged(&ring, &saved_ring, 1u, 4u, 0u, readable_src, 2u, 3u);
    }
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }

    rc = probe_refused_submit_zero_read(&ring, 1u, 1u, 3u, page1, 65u, 65u);
    if (rc == 0) {
        rc = probe_refused_submit_zero_read(
            &ring, 1u, 2u, 0u, page1, VOS_COPY_MAX_PAYLOAD + 1u, VOS_COPY_MAX_PAYLOAD + 1u);
    }
    if (rc == 0) {
        rc = probe_refused_submit_zero_read(&ring, 2u, 3u, 0u, page1, 4u, 4u);
    }
    if (rc == 0) {
        rc = probe_refused_submit_zero_read(&ring, 1u, 4u, 0u, page1, 2u, 3u);
    }
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }

    /* 3. Accepted submit: only [0, length) caller bytes read, and duplicate request id refused. */
    if (mprotect(page0, page_size, PROT_READ | PROT_WRITE) != 0) {
        munmap(pages, page_size * 2u);
        return 26;
    }
    memcpy(page1 - 3u, readable_src, 3u);
    if (mprotect(page0, page_size, PROT_READ) != 0) {
        munmap(pages, page_size * 2u);
        return 26;
    }
    rc = probe_accepted_submit_prefix_read(&ring, 7u, 0u, page1 - 3u, 16u, 3u);
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }
    fp_fill(ring.backing + VOS_COPY_IO_BASE, VOS_COPY_IO_BYTES, 0xCCu);
    if (holdfast_footprint_call_submit(&ring, 1u, 7u, 0u, page1 - 3u, 16u, 3u, &signal) != 1
        || signal != 0u) {
        munmap(pages, page_size * 2u);
        return 22;
    }
    if (!fp_bytes_equal(ring.backing + VOS_COPY_IO_BASE, readable_src, 3u)
        || !fp_all_eq(ring.backing + VOS_COPY_IO_BASE + 3u, VOS_COPY_IO_BYTES - 3u, 0xCCu)) {
        munmap(pages, page_size * 2u);
        return 22;
    }

    /* Duplicate request id refused: 0 caller bytes read and staging/ring unchanged. */
    fp_fill(ring.backing + VOS_COPY_IO_BASE, VOS_COPY_IO_BYTES, 0xCCu);
    rc = check_refused_submit_unchanged(&ring, &saved_ring, 1u, 7u, 0u, readable_src, 4u, 4u);
    if (rc == 0) {
        rc = probe_refused_submit_zero_read(&ring, 1u, 7u, 0u, page1, 4u, 4u);
    }
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }

    /* Refused take when capacity < staged_len: 0 destination bytes written and ring unchanged. */
    rc = check_refused_take_unchanged(&ring, &saved_ring, writable_dst, 2u);
    if (rc == 0) {
        rc = probe_refused_take_zero_write(&ring, page0, 2u);
    }
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }

    /* 4. Accepted take: only [0, out_len) destination bytes written and [out_len, capacity) suffix preserved. */
    if (mprotect(page0, page_size, PROT_READ | PROT_WRITE) != 0
        || mprotect(page1, page_size, PROT_READ) != 0) {
        munmap(pages, page_size * 2u);
        return 26;
    }
    rc = probe_accepted_take_prefix_write(&ring, page1 - 3u, 64u, 3u, 7u, readable_src);
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }
    fp_fill(writable_dst, 64u, 0xA5u);
    fp_fill(ring.backing + VOS_COPY_IO_BASE, VOS_COPY_IO_BYTES, 0xCCu);
    if (holdfast_footprint_call_take(&ring, writable_dst, 64u, &out_len, &out_req) != 1
        || out_len != 3u || out_req != 7u
        || !fp_bytes_equal(writable_dst, readable_src, 3u)
        || !fp_all_eq(writable_dst + 3u, 64u - 3u, 0xA5u)
        || !fp_all_eq(ring.backing + VOS_COPY_IO_BASE + 3u, VOS_COPY_IO_BYTES - 3u, 0xCCu)) {
        munmap(pages, page_size * 2u);
        return 24;
    }

    /* Boundary 64-byte submit/take check as well. */
    if (mprotect(page1, page_size, PROT_NONE) != 0) {
        munmap(pages, page_size * 2u);
        return 26;
    }
    rc = check_wrapped_live_ids(&rt_ring, &saved_ring, page1);
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }
    memcpy(page1 - 64u, readable_src, 64u);
    if (mprotect(page0, page_size, PROT_READ) != 0) {
        munmap(pages, page_size * 2u);
        return 26;
    }
    rc = probe_accepted_submit_prefix_read(&ring, 8u, 3u, page1 - 64u, 128u, 64u);
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }
    if (holdfast_footprint_call_submit(&ring, 1u, 8u, 3u, page1 - 64u, 128u, 64u, &signal) != 1) {
        munmap(pages, page_size * 2u);
        return 22;
    }
    if (mprotect(page0, page_size, PROT_READ | PROT_WRITE) != 0
        || mprotect(page1, page_size, PROT_READ) != 0) {
        munmap(pages, page_size * 2u);
        return 26;
    }
    rc = probe_accepted_take_prefix_write(&ring, page1 - 64u, 128u, 64u, 8u, readable_src);
    if (rc != 0) {
        munmap(pages, page_size * 2u);
        return rc;
    }
    fp_fill(writable_dst, 128u, 0xA5u);
    fp_fill(ring.backing + VOS_COPY_IO_BASE, VOS_COPY_IO_BYTES, 0xCCu);
    if (holdfast_footprint_call_take(&ring, writable_dst, 128u, &out_len, &out_req) != 1
        || out_len != 64u || out_req != 8u
        || !fp_bytes_equal(writable_dst, readable_src, 64u)
        || !fp_all_eq(writable_dst + 64u, 128u - 64u, 0xA5u)
        || !fp_all_eq(ring.backing + VOS_COPY_IO_BASE + 64u, VOS_COPY_IO_BYTES - 64u, 0xCCu)) {
        munmap(pages, page_size * 2u);
        return 24;
    }

    munmap(pages, page_size * 2u);

    memset(&rt_ring, 0, sizeof(rt_ring));
    for (i = 0u; i < sizeof(rt_src); ++i) {
        rt_src[i] = (uint8_t)(0x40u + i);
    }
    return holdfast_footprint_freestanding_roundtrip(&rt_ring, rt_src, sizeof(rt_src), 5u, rt_dst, sizeof(rt_dst));
}
#endif
"""

COPY_SERVICE_ABI_CONSTANTS: Final = """#define VOS_COPY_MAX_PAYLOAD 4096u
#define VOS_COPY_GENERATION 1u
#define VOS_COPY_INDEX_SPAN 256u
#define VOS_COPY_CAPACITY 64u
#define VOS_COPY_OPERATION_COUNT 5u
"""


def _count_source_metrics(source_text: str) -> dict[str, int]:
    lines = source_text.splitlines()
    nonempty = sum(1 for line in lines if line.strip())
    annotations = len(_ANNOTATION_RE.findall(source_text))
    return {
        "source_lines": len(lines),
        "nonempty_lines": nonempty,
        "annotation_count": annotations,
    }


def _render_vos_copy_service_header(
    lowered_c: str,
    *,
    mutate_fault: str | None = None,
    external: bool = False,
) -> str:
    """Wrap lowered HoldFast functions to expose the frozen vos_copy_service.h C11 ABI."""
    if (mutate_fault is not None
        and mutate_fault not in _EXPECTED_FAULT_EXITS
        and mutate_fault not in _EXPECTED_FOOTPRINT_FAULT_EXITS):
        raise ValueError(f"unknown mutate_fault: {mutate_fault!r}")
    linkage = "" if external else "static inline "
    constants = "" if external else COPY_SERVICE_ABI_CONSTANTS
    patched_c = lowered_c
    if mutate_fault == "wrong_payload_boundary":
        target = "if ((((length) > (extent)) || ((length) > (limit)))) {"
        replacement = "if ((((length) > (extent)) || ((length) > (limit + 1UL)))) {"
        if target not in patched_c:
            raise ValueError("failed to inject wrong_payload_boundary fault in lowered C")
        patched_c = patched_c.replace(target, replacement, 1)
    elif mutate_fault in ("scan_only_oldest_live_id", "scan_all_physical_slots"):
        target = "found = 0;\n    hf_tmp_2 = occ;"
        if patched_c.count(target) != 1:
            raise ValueError(f"failed to locate the live-ID scan bound for {mutate_fault}")
        bound = "(occ > 0U ? 1U : 0U)" if mutate_fault == "scan_only_oldest_live_id" else "64U"
        patched_c = patched_c.replace(target, f"found = 0;\n    hf_tmp_2 = {bound};")

    submit_refusal_fault_stmt = ""
    if mutate_fault == "read_caller_on_refused_submit":
        submit_refusal_fault_stmt = (
            "        if (source != NULL && extent > 0u) { "
            "volatile uint8_t fault_probe = source[0]; (void)fault_probe; }\n"
        )
    elif mutate_fault == "mutate_staging_on_refused_submit":
        submit_refusal_fault_stmt = "        ring->backing[VOS_COPY_META_BYTES] ^= 0x01U;\n"

    submit_overread_fault_stmt = ""
    if mutate_fault == "read_past_accepted_submit":
        submit_overread_fault_stmt = (
            "    if (length < extent && source != NULL) { "
            "volatile uint8_t fault_over = source[length]; (void)fault_over; }\n"
        )

    prefix_fault_stmt = ""
    if mutate_fault == "mutated_staged_prefix":
        prefix_fault_stmt = "    if (out_len > 0UL) { ring->backing[VOS_COPY_IO_BASE] ^= 0x01U; }\n"

    suffix_fault_stmt = ""
    if mutate_fault == "corrupted_untouched_suffix":
        suffix_fault_stmt = "    if (out_len < io_cap) { destination[out_len] ^= 0xFFU; }\n"
    elif mutate_fault == "write_past_accepted_take":
        suffix_fault_stmt = "    if (out_len < capacity && destination != NULL) { destination[out_len] = 0xEEU; }\n"

    refusal_fault_stmt = ""
    if mutate_fault == "mutated_refusal_output":
        refusal_fault_stmt = "        *length = 0U;\n"
    elif mutate_fault == "write_dest_on_refused_take":
        refusal_fault_stmt = "        if (destination != NULL && capacity > 0u) { destination[0] = 0xEEU; }\n"

    submit_refusal_tail = (
        " return 0;"
        if not submit_refusal_fault_stmt
        else f" {{\n{submit_refusal_fault_stmt}        return 0;\n    }}"
    )
    return f"""/* SPDX-License-Identifier: Apache-2.0 */
#ifndef VOS_COPY_SERVICE_H
#define VOS_COPY_SERVICE_H

#include <stddef.h>
#include <stdint.h>

{constants}
#define VOS_COPY_META_BYTES 1024u
#define VOS_COPY_STAGING_BYTES (64u * 4096u)
#define VOS_COPY_IO_BASE (VOS_COPY_META_BYTES + VOS_COPY_STAGING_BYTES)
#define VOS_COPY_IO_BYTES (VOS_COPY_MAX_PAYLOAD + 1u)
#define VOS_COPY_BACKING_BYTES (VOS_COPY_IO_BASE + VOS_COPY_IO_BYTES)

{patched_c}

typedef struct vos_copy_ring {{
    int initialized;
    struct holdfast_RingHeader hdr;
    struct holdfast_span_byte meta;
    struct holdfast_span_byte staging;
    uint8_t backing[VOS_COPY_BACKING_BYTES];
}} vos_copy_ring;

{linkage}size_t vos_copy_payload_limit(uint32_t op) {{
    return (size_t)PayloadLimit(op);
}}

{linkage}int vos_copy_init_generation(vos_copy_ring *ring, uint32_t generation) {{
    if (ring == NULL) return 0;
    if (!ring->initialized) {{
        ring->hdr.Generation = 0U;
        ring->hdr.Produced = 0U;
        ring->hdr.Consumed = 0U;
        ring->meta = (struct holdfast_span_byte){{
            0UL, 0UL, (unsigned long)VOS_COPY_META_BYTES, 1, 1, 1
        }};
        ring->staging = (struct holdfast_span_byte){{
            (unsigned long)VOS_COPY_META_BYTES,
            (unsigned long)VOS_COPY_META_BYTES,
            (unsigned long)VOS_COPY_STAGING_BYTES,
            1, 1, 1
        }};
        ring->initialized = 1;
    }}
    return InitGeneration(&ring->hdr, generation);
}}

{linkage}int vos_copy_submit(
    vos_copy_ring *ring,
    uint32_t generation,
    uint32_t request_id,
    uint32_t op,
    const uint8_t *source,
    size_t extent,
    size_t length,
    uint32_t *signal) {{
    size_t i;
    struct holdfast_span_byte src_span;
    if (ring == NULL || !ring->initialized || signal == NULL) return 0;
    if (source == NULL && extent > 0u) return 0;
    if (length > VOS_COPY_MAX_PAYLOAD || !CanSubmit(
        ring->backing, &ring->hdr, &ring->meta, generation, request_id, op,
        (unsigned long)extent, (unsigned long)length)){submit_refusal_tail}
    for (i = 0u; i < length; ++i) {{
        ring->backing[VOS_COPY_IO_BASE + i] = source[i];
    }}
{submit_overread_fault_stmt}    src_span = (struct holdfast_span_byte){{
        (unsigned long)VOS_COPY_IO_BASE,
        (unsigned long)VOS_COPY_IO_BASE,
        (unsigned long)length,
        1, 1, 0
    }};
    return Submit(
        ring->backing,
        &ring->hdr,
        &ring->meta,
        &ring->staging,
        generation,
        request_id,
        op,
        &src_span,
        (unsigned long)extent,
        (unsigned long)length,
        signal);
}}

{linkage}int vos_copy_take(
    vos_copy_ring *ring,
    uint8_t *destination,
    size_t capacity,
    size_t *length,
    uint32_t *request_id) {{
    size_t io_cap;
    size_t i;
    unsigned long out_len = 0UL;
    unsigned int out_req = 0U;
    struct holdfast_span_byte dst_span;
    int ok;
    if (ring == NULL || !ring->initialized || length == NULL || request_id == NULL) return 0;
    if (destination == NULL && capacity > 0u) return 0;
    io_cap = capacity <= VOS_COPY_IO_BYTES ? capacity : VOS_COPY_IO_BYTES;
    dst_span = (struct holdfast_span_byte){{
        (unsigned long)VOS_COPY_IO_BASE,
        (unsigned long)VOS_COPY_IO_BASE,
        (unsigned long)io_cap,
        1, 1, 1
    }};
    ok = Take(
        ring->backing,
        &ring->hdr,
        &ring->meta,
        &ring->staging,
        &dst_span,
        (unsigned long)capacity,
        &out_len,
        &out_req);
    if (!ok) {{
{refusal_fault_stmt}        return 0;
    }}
{prefix_fault_stmt}{suffix_fault_stmt}    for (i = 0u; i < out_len; ++i) {{
        destination[i] = ring->backing[VOS_COPY_IO_BASE + i];
    }}
    *length = (size_t)out_len;
    *request_id = (uint32_t)out_req;
    return 1;
}}

#endif /* VOS_COPY_SERVICE_H */
"""


def _compile_and_run_c11_host(
    tmp_dir: Path,
    c_path: Path,
    exe_prefix: str,
    label: str,
    *,
    expect_zero: bool,
) -> dict[str, dict[str, object]]:
    opt_results: dict[str, dict[str, object]] = {}
    for opt in ("-O0", "-O2"):
        exe_path = tmp_dir / f"{exe_prefix}_{opt[1:]}"
        comp = subprocess.run(
            [
                "cc",
                "-std=c11",
                opt,
                "-Wall",
                "-Wextra",
                "-Werror",
                "-DHOLDFAST_COPY_TRIAL_HOST",
                "-I",
                str(tmp_dir),
                str(c_path),
                "-o",
                str(exe_path),
            ],
            capture_output=True,
            text=True,
            check=False,
            timeout=60,
        )
        if comp.returncode != 0:
            raise RuntimeError(f"C11 compilation of {label} failed at {opt}: {comp.stderr.strip()}")
        run = subprocess.run([str(exe_path)], cwd=exe_path.parent, capture_output=True, text=True, check=False, timeout=60)
        opt_results[opt] = {"returncode": run.returncode}
        if expect_zero and run.returncode != 0:
            raise ValueError(f"{label} failed at {opt} with exit code {run.returncode}")
    return opt_results


def _compile_bound_ccomp(
    ccomp: Path, expected_sha256: str, source: Path, fresh: Path,
) -> compiler_diff.CompilationResult:
    """Keep a single compiler identity across the separate baseline compilations."""
    if file_sha256(ccomp) != expected_sha256:
        raise ValueError("copy-service compiler identity changed before compilation")
    result = compiler_diff.compile_c([str(ccomp), "-Wp,-ffreestanding"], source, fresh)
    if file_sha256(ccomp) != expected_sha256:
        raise ValueError("copy-service compiler identity changed during compilation")
    return result


def run_adapter_footprint_control(
    lowered: sync_lowering.LoweredModule,
    *,
    ccomp_path: Path | None = None,
    mutate_fault: str | None = None,
    run_ccomp: bool = True,
) -> dict[str, object]:
    """Compile and run the revised adapter footprint observation harness at -O0/-O2 and optional ccomp."""
    adapter_h = _render_vos_copy_service_header(lowered.c_source, mutate_fault=mutate_fault)
    footprint_c_bytes = _ADAPTER_FOOTPRINT_C.encode("utf-8")

    with tempfile.TemporaryDirectory(prefix="holdfast-q25bb-fp-") as tmp:
        tmp_dir = Path(tmp)
        (tmp_dir / "vos_copy_service.h").write_text(adapter_h, encoding="utf-8", newline="")
        fp_path = tmp_dir / "q25bb-adapter-footprint.c"
        fp_path.write_bytes(footprint_c_bytes)

        opt_results = _compile_and_run_c11_host(
            tmp_dir,
            fp_path,
            "q25bb_footprint",
            "q25bb-adapter-footprint.c",
            expect_zero=mutate_fault is None,
        )

        if not run_ccomp:
            compcert_report: dict[str, object] = {
                "available": False,
                "reason": "skipped duplicate CompCert check",
            }
        elif mutate_fault is None:
            resolved_ccomp = first_slice._resolve_ccomp(ccomp_path)
            if resolved_ccomp is not None:
                ccomp_sha = file_sha256(resolved_ccomp)
                comp_res = _compile_bound_ccomp(
                    resolved_ccomp, ccomp_sha, fp_path, tmp_dir / "ccomp_footprint",
                )
                if comp_res.exit_code != 0:
                    raise RuntimeError(
                        f"VerifiedOS ccomp footprint compilation failed: {comp_res.output}"
                    )
                compcert_report: dict[str, object] = {
                    "available": True,
                    "ccomp": str(resolved_ccomp),
                    "ccomp_sha256": ccomp_sha,
                    "exit_code": comp_res.exit_code,
                    "footprint_assembly_sha256": comp_res.stream_sha256,
                    "footprint_assembly_line_count": comp_res.assembly_line_count,
                }
            else:
                compcert_report = {
                    "available": False,
                    "reason": "VerifiedOS ccomp executable not available",
                }
        else:
            compcert_report = {"available": False, "reason": "skipped on fault-injection control"}

    return {
        "footprint_c_sha256": sha256_bytes(footprint_c_bytes),
        "adapter_sha256": sha256_bytes(adapter_h.encode("utf-8")),
        "optimizations": opt_results,
        "compcert": compcert_report,
        "checks": list(_FOOTPRINT_OBSERVATION_CHECKS),
    }


def run_frozen_c_client(
    root: Path,
    lowered: sync_lowering.LoweredModule,
    *,
    ccomp_path: Path | None = None,
    mutate_fault: str | None = None,
) -> dict[str, object]:
    """Compile and run the untouched frozen q25bb-copy-client.c at -O0/-O2 and optional ccomp."""
    adapter_h = _render_vos_copy_service_header(lowered.c_source, mutate_fault=mutate_fault)
    client_h_src = (root / COPY_CLIENT_H).read_bytes()
    client_c_src = (root / COPY_CLIENT_C).read_bytes()

    with tempfile.TemporaryDirectory(prefix="holdfast-q25bb-c-") as tmp:
        tmp_dir = Path(tmp)
        (tmp_dir / "vos_copy_service.h").write_text(adapter_h, encoding="utf-8", newline="")
        (tmp_dir / "q25bb-copy-client.h").write_bytes(client_h_src)
        c_path = tmp_dir / "q25bb-copy-client.c"
        c_path.write_bytes(client_c_src)

        opt_results = _compile_and_run_c11_host(
            tmp_dir,
            c_path,
            "q25bb_client",
            "frozen q25bb-copy-client.c",
            expect_zero=mutate_fault is None,
        )

        if mutate_fault is None:
            resolved_ccomp = first_slice._resolve_ccomp(ccomp_path)
            if resolved_ccomp is not None:
                ccomp_sha = file_sha256(resolved_ccomp)
                comp_res = _compile_bound_ccomp(
                    resolved_ccomp, ccomp_sha, c_path, tmp_dir / "ccomp",
                )
                if comp_res.exit_code != 0:
                    raise RuntimeError(f"VerifiedOS ccomp compilation failed: {comp_res.output}")
                fp_path = tmp_dir / "q25bb-adapter-footprint.c"
                fp_path.write_text(_ADAPTER_FOOTPRINT_C, encoding="utf-8", newline="")
                fp_comp_res = _compile_bound_ccomp(
                    resolved_ccomp, ccomp_sha, fp_path, tmp_dir / "ccomp_footprint",
                )
                if fp_comp_res.exit_code != 0:
                    raise RuntimeError(
                        f"VerifiedOS ccomp footprint compilation failed: {fp_comp_res.output}"
                    )
                compcert_report: dict[str, object] = {
                    "available": True,
                    "ccomp": str(resolved_ccomp),
                    "ccomp_sha256": ccomp_sha,
                    "exit_code": comp_res.exit_code,
                    "assembly_sha256": comp_res.stream_sha256,
                    "assembly_line_count": comp_res.assembly_line_count,
                    "footprint_exit_code": fp_comp_res.exit_code,
                    "footprint_assembly_sha256": fp_comp_res.stream_sha256,
                    "footprint_assembly_line_count": fp_comp_res.assembly_line_count,
                }
            else:
                compcert_report = {
                    "available": False,
                    "reason": "VerifiedOS ccomp executable not available",
                }
        else:
            compcert_report = {"available": False, "reason": "skipped on fault-injection control"}

    return {
        "client_c_sha256": sha256_bytes(client_c_src),
        "client_h_sha256": sha256_bytes(client_h_src),
        "adapter_sha256": sha256_bytes(adapter_h.encode("utf-8")),
        "optimizations": opt_results,
        "compcert": compcert_report,
    }


def _write_pkg(workspace: Path, name: str, revision: str, deps: dict[str, str], modules: dict[str, str]) -> Path:
    directory = workspace / name / revision
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "target.cfg").write_bytes(b"q25bb-copy-service-trial")
    mod_lines = "".join(f'"{mod}" = "{rel}"\n' for mod, rel in sorted(modules.items()))
    dep_lines = "".join(f'{key} = "{val}"\n' for key, val in sorted(deps.items()))
    (directory / packages.MANIFEST).write_text(
        f'name = "{name}"\nrevision = "{revision}"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
        f'inputs = ["target.cfg"]\n[modules]\n{mod_lines}[dependencies]\n{dep_lines}',
        encoding="utf-8",
    )
    return directory


def _format_and_lock(
    root: Path,
    workspace: Path,
    root_pkg: str,
    revision: str,
    lock_path: Path,
    hf_paths: Sequence[Path],
) -> None:
    with parser.cached_build(root) as compiled:
        for path in hf_paths:
            path.write_bytes(mathematical_authoring.format_syntax(compiled, path.read_bytes()))
    packages.lock_package(root, workspace, root_pkg, revision, lock_path)


def _baseline_limits_hf(*, faulty_dep: bool = False) -> str:
    body = "if (x < 9u32) {\n        return x + 1u32;\n    }\n    return x;" if faulty_dep else "return x;"
    return f"""module CopyService.Limits;

public u32 PayloadLimitForOp(u32 op)
    ~> none
    ensures result <= 4096u32
{{
    if (op == 0u32 || op == 1u32) {{
        return 4096u32;
    }}
    if (op == 3u32) {{
        return 64u32;
    }}
    return 0u32;
}}

public u32 BoundedStep(u32 x)
    ~> none
    requires x < 10u32
    ensures result < 10u32
{{
    {body}
}}
"""


def _baseline_service_hf() -> str:
    return """module CopyService.API;
import CopyService.Limits as Limits;

private record InternalQueue(u32 Generation, u32 Produced, u32 Consumed);

public u32 PayloadLimit(u32 op)
    ~> none
    ensures result <= 4096u32
{
    let lim = Limits.PayloadLimitForOp(op);
    if (lim <= 4096u32) {
        return lim;
    }
    return 0u32;
}

public u32 CheckLimitStep(u32 x)
    ~> none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Limits.BoundedStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 StagePrefixWord(u32 op, u32 len, u32 srcWord)
    ~> none
    requires op == 3u32 && len <= 64u32
    ensures result == srcWord
{
    let _q = InternalQueue(1u32, 0u32, 0u32);
    return srcWord;
}

public bool StageCopyByte(
    u32 op,
    u32 len,
    in Span<byte> src,
    ref Span<byte> dst)
    ~> reads(src), writes(dst)
    requires op == 3u32 && len <= 64u32
    requires src.CanRead && dst.CanRead && dst.CanWrite && dst.Disjoint(src)
    requires src.Length >= 1usize && dst.Length >= 2usize
    ensures result == true
{
    let _q = InternalQueue(1u32, 0u32, 0u32);
    dst[0usize] = src[0usize];
    return true;
}
"""


def _refactored_slot_table_hf() -> str:
    return """module CopyService.SlotTable;

internal record InternalSlotRow(u32 SlotIdx, u32 RequestId, u32 Length);

internal u32 WrapSlot(u32 wireIdx)
    ~> none
    ensures result < 64u32
{
    let raw = wireIdx & 63u32;
    if (raw < 64u32) {
        return raw;
    }
    return 0u32;
}

internal u32 StageSlotWord(u32 srcWord)
    ensures result == srcWord
{
    let _slot = InternalSlotRow(WrapSlot(0u32), 41u32, 4u32);
    return srcWord;
}
"""


def _refactored_service_hf() -> str:
    return """module CopyService.API;
import CopyService.Limits as Limits;
import CopyService.SlotTable as SlotTbl;

public u32 PayloadLimit(u32 op)
    ~> none
    ensures result <= 4096u32
{
    let lim = Limits.PayloadLimitForOp(op);
    if (lim <= 4096u32) {
        return lim;
    }
    return 0u32;
}

public u32 CheckLimitStep(u32 x)
    ~> none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Limits.BoundedStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 StagePrefixWord(u32 op, u32 len, u32 srcWord)
    ~> none
    requires op == 3u32 && len <= 64u32
    ensures result == srcWord
{
    let w = SlotTbl.StageSlotWord(srcWord);
    if (w == srcWord) {
        return w;
    }
    return srcWord;
}

public bool StageCopyByte(
    u32 op,
    u32 len,
    in Span<byte> src,
    ref Span<byte> dst)
    ~> reads(src), writes(dst)
    requires op == 3u32 && len <= 64u32
    requires src.CanRead && dst.CanRead && dst.CanWrite && dst.Disjoint(src)
    requires src.Length >= 1usize && dst.Length >= 2usize
    ensures result == true
{
    let _idx = SlotTbl.WrapSlot(0u32);
    dst[0usize] = src[0usize];
    return true;
}
"""


def _weakened_service_hf() -> str:
    return """module CopyService.API;
import CopyService.Limits as Limits;

public u32 PayloadLimit(u32 op)
    ~> none
    ensures result <= 4096u32
{
    let lim = Limits.PayloadLimitForOp(op);
    if (lim <= 4096u32) {
        return lim;
    }
    return 0u32;
}

public u32 CheckLimitStep(u32 x)
    ~> none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Limits.BoundedStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 StagePrefixWord(u32 op, u32 len, u32 srcWord)
    ~> none
    requires op == 3u32 && len <= 64u32
    ensures result == result
{
    return srcWord;
}

public bool StageCopyByte(
    u32 op,
    u32 len,
    in Span<byte> src,
    ref Span<byte> dst)
    ~> reads(src), writes(dst)
    requires op == 3u32 && len <= 64u32
    requires src.CanRead && dst.CanRead && dst.CanWrite && dst.Disjoint(src)
    requires src.Length >= 1usize && dst.Length >= 2usize
    ensures result == true
{
    dst[0usize] = src[0usize];
    return true;
}
"""


def _tightened_service_hf() -> str:
    return """module CopyService.API;
import CopyService.Limits as Limits;

public u32 PayloadLimit(u32 op)
    ~> none
    ensures result <= 4096u32
{
    let lim = Limits.PayloadLimitForOp(op);
    if (lim <= 4096u32) {
        return lim;
    }
    return 0u32;
}

public u32 CheckLimitStep(u32 x)
    ~> none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Limits.BoundedStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 StagePrefixWord(u32 op, u32 len, u32 srcWord)
    ~> none
    requires op == 3u32 && len <= 63u32
    ensures result == srcWord
{
    return srcWord;
}

public bool StageCopyByte(
    u32 op,
    u32 len,
    in Span<byte> src,
    ref Span<byte> dst)
    ~> reads(src), writes(dst)
    requires op == 3u32 && len <= 63u32
    requires src.CanRead && dst.CanRead && dst.CanWrite && dst.Disjoint(src)
    requires src.Length >= 1usize && dst.Length >= 2usize
    ensures result == true
{
    dst[0usize] = src[0usize];
    return true;
}
"""


def run_package_evolution_protocol(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Run the 5-part Q25bb developer-value & contract-evolution protocol in a locked workspace."""
    frozen_client = b"""module FrozenCopyClient;
import CopyService.API as Svc;

public u32 ObserveStageWord(u32 word)
    ~> none
    ensures result == word
{
    return Svc.StagePrefixWord(3u32, 64u32, word);
}

public theorem ClientPreservesSnapshot(u32 word)
    ensures Svc.StagePrefixWord(3u32, 64u32, word) == word
    proof
    {
        assert Svc.StagePrefixWord(3u32, 64u32, word) == word;
    }

public u32 ForwardStep(u32 x)
    ~> none
    requires x < 10u32
    ensures result < 10u32
{
    return Svc.CheckLimitStep(x);
}
"""
    rocq_check = """
Example frozen_client_preserves_prefix := {module}.{def:ClientPreservesSnapshot}.
Print Assumptions frozen_client_preserves_prefix.
"""
    boundary_witness = package_evidence.DomainWitness(
        name="query-geometry-boundary-64",
        module="CopyService.API",
        declaration="StageCopyByte",
        call_args_hf=(
            "let src = Span.AllocZeroed(0x1000usize, 1usize); "
            "var dst = Span.AllocZeroed(0x2000usize, 2usize); "
            "let _ok = API.StageCopyByte(3u32, 64u32, in src, ref dst);"
        ),
    )

    overlapping_probe_src = b"""module OverlappingProbe;
import CopyService.API as Svc;
public bool BadOverlap()
    ~> none
{
    var arena = Span.AllocZeroed(0x1000usize, 8usize);
    let src = arena.Slice(0usize, 2usize);
    var dst = arena.Slice(1usize, 2usize);
    return Svc.StageCopyByte(3u32, 64u32, in src, ref dst);
}
"""

    with tempfile.TemporaryDirectory(prefix="holdfast-q25bb-pkg-") as tmp:
        tmp_dir = Path(tmp)
        base_ws = tmp_dir / "baseline"
        ref_ws = tmp_dir / "refactored"
        weak_ws = tmp_dir / "weakened"
        tight_ws = tmp_dir / "tightened"
        dep_ws = tmp_dir / "dep_fault"

        # 1. Baseline locked package closure: copy-client -> copy-service -> copy-limits
        def _setup_ws(
            ws: Path,
            *,
            limits_src: str,
            service_src: str,
            extra_service_mods: dict[str, str] | None = None,
        ) -> Path:
            lim_dir = _write_pkg(ws, "copy-limits", "v1", {}, {"CopyService.Limits": "limits.hf"})
            (lim_dir / "limits.hf").write_text(limits_src, encoding="utf-8")

            svc_mods = {"CopyService.API": "service.hf"}
            if extra_service_mods is not None:
                svc_mods.update(extra_service_mods)
            svc_dir = _write_pkg(ws, "copy-service", "v1", {"copy-limits": "v1"}, svc_mods)
            (svc_dir / "service.hf").write_text(service_src, encoding="utf-8")
            hf_files = [lim_dir / "limits.hf", svc_dir / "service.hf"]
            if extra_service_mods is not None:
                for rel, body in (
                    ("slot_table.hf", _refactored_slot_table_hf()),
                ):
                    if rel in extra_service_mods.values():
                        (svc_dir / rel).write_text(body, encoding="utf-8")
                        hf_files.append(svc_dir / rel)

            cli_dir = _write_pkg(ws, "copy-client", "v1", {"copy-service": "v1"}, {"CopyService.Client": "client.hf"})
            (cli_dir / "client.hf").write_text(
                """module CopyService.Client;
import CopyService.API as Svc;
public u32 UseStep(u32 x)
    ~> none
    requires x < 10u32
    ensures result < 10u32
{
    let v = Svc.CheckLimitStep(x);
    if (v < 10u32) {
        return v;
    }
    return 0u32;
}

public u32 ObserveStageWord(u32 word)
    ~> none
    => Svc.StagePrefixWord(3u32, 63u32, word);
""",
                encoding="utf-8",
            )
            hf_files.append(cli_dir / "client.hf")
            lock_path = ws / "lock.json"
            _format_and_lock(root, ws, "copy-client", "v1", lock_path, hf_files)
            return lock_path

        b_lock = _setup_ws(base_ws, limits_src=_baseline_limits_hf(), service_src=_baseline_service_hf())
        r_lock = _setup_ws(
            ref_ws,
            limits_src=_baseline_limits_hf(),
            service_src=_refactored_service_hf(),
            extra_service_mods={"CopyService.SlotTable": "slot_table.hf"},
        )
        w_lock = _setup_ws(weak_ws, limits_src=_baseline_limits_hf(), service_src=_weakened_service_hf())
        t_lock = _setup_ws(tight_ws, limits_src=_baseline_limits_hf(), service_src=_tightened_service_hf())
        d_lock = _setup_ws(dep_ws, limits_src=_baseline_limits_hf(faulty_dep=True), service_src=_baseline_service_hf())

        effect_receipt = release_effects.check_locked_release_effects(
            root, ref_ws, r_lock, lower_modules=False, replay_rocq=replay_rocq,
        )

        # Check overlapping-view sibling refusal against baseline closure
        _, b_closure, _ = packages.checked_modules(root, base_ws, b_lock)
        overlap_checked, _, overlap_err = package_evidence._elaborate_client_against_closure(
            root,
            b_closure,
            {},
            client_source=overlapping_probe_src,
            client_module="OverlappingProbe",
        )
        if overlap_checked is not None or overlap_err is None or "disjoint" not in overlap_err.lower():
            raise AssertionError(f"overlapping sibling probe was not refused on disjointness: {overlap_err!r}")

        # 1 & 2. Baseline opaque caller + Preserving refactor / representation change
        refactor_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            ref_ws,
            r_lock,
            client_source=frozen_client,
            client_module="FrozenCopyClient",
            client_rocq_check=rocq_check,
            domain_witnesses=[boundary_witness],
            replay_rocq=replay_rocq,
        )
        expected_compatible_verdict = "compatible-source-verified" if replay_rocq else "review-incomplete"
        if refactor_report["verdict"] != expected_compatible_verdict:
            raise ValueError(f"preserving refactor failed compatibility: {refactor_report}")
        if refactor_report["baseline_lock_sha256"] == refactor_report["candidate_lock_sha256"]:
            raise ValueError("preserving refactor did not produce fresh lock digest")
        ref_replay = cast("dict[str, object]", refactor_report["client_replay"])
        if replay_rocq and (
            ref_replay["baseline_client_replayed"] is not True
            or ref_replay["candidate_client_replayed"] is not True
            or ref_replay["baseline_kernel_assumptions"] != []
            or ref_replay["candidate_kernel_assumptions"] != []
        ):
            raise ValueError(f"opaque client failed zero-axiom replay on refactor: {ref_replay}")

        # Stale lock refusal
        stale_ws = tmp_dir / "stale"
        shutil.copytree(ref_ws, stale_ws)
        stale_service = stale_ws / "copy-service" / "v1" / "service.hf"
        stale_service.write_text(stale_service.read_text(encoding="utf-8") + "\n// stale edit\n", encoding="utf-8")
        stale_report = package_evidence.compare_locked_packages(
            root, base_ws, b_lock, stale_ws, stale_ws / "lock.json", replay_rocq=False,
        )
        if stale_report["verdict"] != "refused-stale-or-invalid":
            raise ValueError(f"stale lock was not refused: {stale_report}")

        # 3. Weakened postcondition breaks opaque caller
        weakened_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            weak_ws,
            w_lock,
            client_source=frozen_client,
            client_module="FrozenCopyClient",
            client_rocq_check=rocq_check,
            replay_rocq=replay_rocq,
        )
        expected_weakened_verdicts = {"breaking-contract-change"}
        if not replay_rocq:
            expected_weakened_verdicts.add("review-incomplete")
        if weakened_report["verdict"] not in expected_weakened_verdicts:
            raise ValueError(f"weakened postcondition did not break compatibility: {weakened_report}")
        weak_replay = cast("dict[str, object]", weakened_report["client_replay"])
        if replay_rocq and weak_replay["candidate_client_replayed"] is not False:
            raise ValueError(f"weakened postcondition did not break opaque client proof: {weak_replay}")

        # 4. Tightened precondition (limit reduced by 1: 64 -> 63) drops boundary witness
        tightened_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            tight_ws,
            t_lock,
            domain_witnesses=[boundary_witness],
            replay_rocq=replay_rocq,
        )
        if tightened_report["verdict"] != "breaking-contract-change":
            raise ValueError(f"tightened limit did not break compatibility: {tightened_report}")
        dom_checks = cast("dict[str, object]", tightened_report["domain_checks"])
        if dom_checks["dropped_witnesses"] != [boundary_witness.name]:
            raise ValueError(f"tightened limit did not drop boundary witness: {dom_checks}")

        # 5. Transitive foreign premise injection reports exact dependency path and refuses old policy
        dep_report = package_evidence.compare_locked_packages(
            root,
            base_ws,
            b_lock,
            dep_ws,
            d_lock,
            client_module="CopyService.Client",
            replay_rocq=replay_rocq,
        )
        if dep_report["verdict"] != "trust-policy-violation":
            raise ValueError(f"transitive premise injection did not trigger trust-policy-violation: {dep_report}")
        ledger = cast("dict[str, object]", dep_report["assumption_ledger"])
        added = cast("list[dict[str, object]]", ledger["added_assumptions"])
        if ledger["unchanged_signature_trust_expanded"] is not True or not added:
            raise ValueError(f"missing trust-expansion attribution: {ledger}")
        dep_path = added[0].get("dependency_path")
        if dep_path != ["copy-client", "copy-service", "copy-limits"]:
            raise ValueError(f"unexpected transitive dependency path: {dep_path!r}")

    return {
        "overlapping_sibling_refused": overlap_err,
        "release_effects": effect_receipt,
        "preserving_refactor": {
            "verdict": refactor_report["verdict"],
            "baseline_lock_sha256": refactor_report["baseline_lock_sha256"],
            "candidate_lock_sha256": refactor_report["candidate_lock_sha256"],
            "baseline_client_replayed": ref_replay["baseline_client_replayed"],
            "candidate_client_replayed": ref_replay["candidate_client_replayed"],
            "kernel_assumptions": ref_replay["candidate_kernel_assumptions"],
        },
        "stale_lock_refusal": {
            "verdict": stale_report["verdict"],
            "refusal_reasons": stale_report["refusal_reasons"],
        },
        "weakened_law_refusal": {
            "verdict": weakened_report["verdict"],
            "candidate_client_replayed": weak_replay["candidate_client_replayed"],
            "breaking_reasons": weakened_report["breaking_reasons"],
        },
        "tightened_limit_exclusion": {
            "verdict": tightened_report["verdict"],
            "dropped_witnesses": dom_checks["dropped_witnesses"],
        },
        "transitive_premise_injection": {
            "verdict": dep_report["verdict"],
            "unchanged_signature_trust_expanded": ledger["unchanged_signature_trust_expanded"],
            "dependency_path": dep_path,
        },
    }


def _compile_rocq_laws_cold_and_incremental(
    rocq_bytes: bytes,
    *,
    replay_rocq: bool,
) -> tuple[bool, list[str], float, float]:
    if not replay_rocq:
        return False, [], 0.0, 0.0

    theorem_refs = [f"CopyServiceLaws.{name}" for name in COPY_SERVICE_THEOREMS]
    compiler = [*proofenv.rocq_command(), "-q"]

    # Cold measurement: fresh isolated directory running rocq c + rocqchk directly.
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="holdfast-copy-laws-cold-") as tmp:
        tmp_dir = Path(tmp)
        (tmp_dir / "copy_service_laws.v").write_bytes(rocq_bytes)
        comp = subprocess.run(
            [*compiler, "copy_service_laws.v"],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=180,
        )
        if comp.returncode != 0:
            raise RuntimeError(f"cold Rocq compilation failed: {(comp.stderr or comp.stdout).strip()}")
        audit_src = (
            "Require Import copy_service_laws.\n"
            + "\n".join(f"Print Assumptions {ref}." for ref in theorem_refs)
            + "\n"
        )
        (tmp_dir / "AuditCopyServiceLaws.v").write_text(audit_src, encoding="utf-8")
        audit_run = subprocess.run(
            [*compiler, "AuditCopyServiceLaws.v"],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=180,
        )
        if audit_run.returncode != 0:
            raise RuntimeError(f"Rocq Print Assumptions failed: {(audit_run.stderr or audit_run.stdout).strip()}")
        axioms = rocq_cache.check_kernel(
            tmp_dir,
            ("copy_service_laws", "AuditCopyServiceLaws"),
            allowed_axioms=(),
        )
    cold_seconds = round(time.monotonic() - t0, 3)
    if axioms:
        raise ValueError(f"rocqchk reported axioms in CopyServiceLaws: {axioms}")

    # Incremental/warm measurement via rocq_cache.
    rocq_cache.verify_gallina_units(
        [("copy_service_laws.v", rocq_bytes)],
        audit_imports=("copy_service_laws",),
        theorem_refs=theorem_refs,
        module_name="CopyServiceLaws",
        audit_filename="AuditCopyServiceLaws.v",
        prefix="holdfast-copy-laws-warm-",
    )
    t1 = time.monotonic()
    warm_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("copy_service_laws.v", rocq_bytes)],
        audit_imports=("copy_service_laws",),
        theorem_refs=theorem_refs,
        module_name="CopyServiceLaws",
        audit_filename="AuditCopyServiceLaws.v",
        prefix="holdfast-copy-laws-warm-",
    )
    incremental_seconds = round(time.monotonic() - t1, 3)
    if warm_axioms:
        raise ValueError(f"warm rocqchk reported axioms in CopyServiceLaws: {warm_axioms}")
    return True, list(warm_axioms), cold_seconds, incremental_seconds


def qualify_copy_service(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Run the full Q25bb independent copy-service qualification protocol."""
    root = root.resolve(strict=True)

    laws_bytes = (root / COPY_SERVICE_LAWS_V).read_bytes()
    laws_text = laws_bytes.decode("utf-8")
    solver_ledger.check_kernel_profile(laws_text)
    if laws_ledger := solver_ledger.ledger(laws_text):
        raise ValueError(f"copy_service_laws.v must declare zero axioms, found {laws_ledger}")

    laws_verified, laws_axioms, cold_seconds, incremental_seconds = _compile_rocq_laws_cold_and_incremental(
        laws_bytes, replay_rocq=replay_rocq,
    )

    hf_path = root / COPY_SERVICE_EXAMPLE
    hf_bytes = parser.read_source(hf_path)
    hf_text = hf_bytes.decode("utf-8")
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, hf_bytes, surface=True)
    checked = elaborate.elaborate(hf_bytes, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"examples/copy_service.hf relies on solver axioms: {ledger}")

    binding = copy_live_id_binding.render_binding(parsed)
    solver_ledger.check_kernel_profile(binding)
    if binding_ledger := solver_ledger.ledger(binding):
        raise ValueError(f"live ID source binding declares solver axioms: {binding_ledger}")
    binding_bytes = binding.encode("utf-8")
    binding_refs = [f"CopyLiveIdBinding.{name}" for name in copy_live_id_binding.BINDING_THEOREMS]
    source_replay_axioms: list[str] = []
    if replay_rocq:
        rocq_mod = gallina_module_name(checked.module)
        exports = solver_ledger.math_exports(checked.gallina)
        rep_ax, _, _ = rocq_cache.verify_gallina_units(
            [
                ("CopyService.v", checked.gallina.encode("utf-8")),
                ("copy_service_laws.v", laws_bytes),
                ("CopyLiveIdBinding.v", binding_bytes),
            ],
            audit_imports=("CopyService", "CopyLiveIdBinding"),
            theorem_refs=[*(f"{rocq_mod}.{exp}" for exp in exports), *binding_refs],
            module_name=rocq_mod,
            audit_filename="AuditCopyService.v",
            prefix="holdfast-copy-svc-",
        )
        source_replay_axioms = list(rep_ax)
        if source_replay_axioms:
            raise ValueError(f"rocqchk reported axioms in copy-service source replay: {source_replay_axioms}")

    lowered = sync_lowering.lower_module(hf_bytes, parsed, checked=checked)
    c_exec = run_frozen_c_client(root, lowered, ccomp_path=ccomp_path)
    footprint_exec = run_adapter_footprint_control(lowered, ccomp_path=ccomp_path, run_ccomp=False)

    fault_workers = inner_worker_budget(4)
    if fault_workers > 1:
        with ThreadPoolExecutor(max_workers=fault_workers) as pool:
            client_futures = {
                fault_name: pool.submit(run_frozen_c_client, root, lowered, mutate_fault=fault_name)
                for fault_name in _EXPECTED_FAULT_EXITS
            }
            footprint_futures = {
                fault_name: pool.submit(run_adapter_footprint_control, lowered, mutate_fault=fault_name)
                for fault_name in _EXPECTED_FOOTPRINT_FAULT_EXITS
            }
            client_runs = {name: fut.result() for name, fut in client_futures.items()}
            footprint_runs = {name: fut.result() for name, fut in footprint_futures.items()}
    else:
        client_runs = {
            fault_name: run_frozen_c_client(root, lowered, mutate_fault=fault_name)
            for fault_name in _EXPECTED_FAULT_EXITS
        }
        footprint_runs = {
            fault_name: run_adapter_footprint_control(lowered, mutate_fault=fault_name)
            for fault_name in _EXPECTED_FOOTPRINT_FAULT_EXITS
        }

    fault_controls: dict[str, dict[str, object]] = {}
    for fault_name, expected_exit in _EXPECTED_FAULT_EXITS.items():
        fault_run = client_runs[fault_name]
        opts = cast("dict[str, dict[str, object]]", fault_run["optimizations"])
        for opt in ("-O0", "-O2"):
            actual_exit = opts[opt]["returncode"]
            if actual_exit != expected_exit:
                raise AssertionError(
                    f"fault control {fault_name!r} at {opt}: expected exit {expected_exit}, got {actual_exit}"
                )
        fault_controls[fault_name] = {
            "expected_exit": expected_exit,
            "observed_o0": opts["-O0"]["returncode"],
            "observed_o2": opts["-O2"]["returncode"],
            "caught": True,
        }

    footprint_fault_controls: dict[str, dict[str, object]] = {}
    for fault_name, expected_exit in _EXPECTED_FOOTPRINT_FAULT_EXITS.items():
        fault_run = footprint_runs[fault_name]
        opts = cast("dict[str, dict[str, object]]", fault_run["optimizations"])
        for opt in ("-O0", "-O2"):
            actual_exit = opts[opt]["returncode"]
            if actual_exit != expected_exit:
                raise AssertionError(
                    f"footprint fault control {fault_name!r} at {opt}: expected exit {expected_exit}, got {actual_exit}"
                )
        footprint_fault_controls[fault_name] = {
            "expected_exit": expected_exit,
            "observed_o0": opts["-O0"]["returncode"],
            "observed_o2": opts["-O2"]["returncode"],
            "caught": True,
        }

    ccomp_report = cast("dict[str, object]", c_exec["compcert"])
    compcert_replayed = ccomp_report.get("available") is True
    revised_adapter_target_replay: dict[str, object] = {
        "replay_mode": "compcert-3.17-replayed" if compcert_replayed else "host-only",
        "compcert_replayed": compcert_replayed,
        "host_only": not compcert_replayed,
        "ccomp": ccomp_report.get("ccomp") if compcert_replayed else None,
        "ccomp_sha256": ccomp_report.get("ccomp_sha256") if compcert_replayed else None,
        "adapter_sha256": c_exec["adapter_sha256"],
        "assembly_sha256": ccomp_report.get("assembly_sha256") if compcert_replayed else None,
        "assembly_line_count": ccomp_report.get("assembly_line_count") if compcert_replayed else None,
        "footprint_assembly_sha256": (
            ccomp_report.get("footprint_assembly_sha256") if compcert_replayed else None
        ),
        "footprint_assembly_line_count": (
            ccomp_report.get("footprint_assembly_line_count") if compcert_replayed else None
        ),
        "footprint_controls": {
            "positive": {
                "footprint_c_sha256": footprint_exec["footprint_c_sha256"],
                "optimizations": footprint_exec["optimizations"],
                "checks": footprint_exec["checks"],
                "passed": True,
            },
            "negative_controls": footprint_fault_controls,
        },
        "installed_admission_claimed": False,
        "pending_external_producers": sorted(PENDING_EXTERNAL_PRODUCERS),
    }

    evolution = run_package_evolution_protocol(root, replay_rocq=replay_rocq)
    metrics = _count_source_metrics(hf_text)
    measurements: dict[str, object] = {
        **metrics,
        "rocq_laws_theorem_count": len(COPY_SERVICE_THEOREMS),
        "cold_replay_seconds": cold_seconds,
        "incremental_replay_seconds": incremental_seconds,
        "lowered_c_bytes": len(lowered.c_source.encode("utf-8")),
        "source_map_count": len(lowered.source_map),
    }

    return {
        "schema": 1,
        "item": "Q25bb",
        "accepted": True,
        "rocq_laws_verified": laws_verified,
        "rocq_laws_axioms": laws_axioms,
        "rocq_laws_theorems": list(COPY_SERVICE_THEOREMS),
        "source_example": {
            "module": lowered.module_name,
            "source_sha256": checked.source_sha256,
            "gallina_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
            "solver_ledger": [],
            "rocq_replayed": replay_rocq,
            "rocq_axioms": source_replay_axioms,
            "live_id_binding": {
                "binding_sha256": sha256_bytes(binding_bytes),
                "laws_sha256": sha256_bytes(laws_bytes),
                "theorems": binding_refs,
                "rocq_replayed": replay_rocq,
            },
            "lowered_receipt": lowered.receipt,
        },
        "frozen_c_client": c_exec,
        "fault_controls": fault_controls,
        "revised_adapter_target_replay": revised_adapter_target_replay,
        "package_evolution": evolution,
        "measurements": measurements,
        "pending_external_producers": dict(PENDING_EXTERNAL_PRODUCERS),
    }


def main(argv: list[str] | None = None) -> int:
    argp = argparse.ArgumentParser(description="Run Q25bb independent copy-service trial")
    argp.add_argument("--ccomp", type=Path, default=None, help="Optional path to VerifiedOS ccomp executable")
    argp.add_argument("--skip-rocq", action="store_true", help="Skip Rocq compilation/rocqchk replay")
    parsed_args = argp.parse_args(argv)
    root = Path(__file__).resolve().parents[2]
    report = qualify_copy_service(
        root,
        ccomp_path=parsed_args.ccomp,
        replay_rocq=not parsed_args.skip_rocq,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
