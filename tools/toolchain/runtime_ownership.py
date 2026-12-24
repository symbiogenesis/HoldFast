# SPDX-License-Identifier: Apache-2.0
"""Represented sequence, Slots<T, capacity>, bounded iteration, and relocation laws (Q25ay).

Contract owners:
- [Ownership libraries](../../docs/language/first-release.md#ownership-libraries)
- [Qualification](../../docs/language/first-release.md#qualification)
- [Q25ay](../../PLAN.md#q25ay)
"""

from __future__ import annotations

import json
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Final

from toolchain import HoldFastError, elaborate, parser, rocq_cache, solver_ledger
from toolchain.elaborate_types import _INT_SPECS, _int_term
from toolchain.hashing import sha256_bytes

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
RUNTIME_OWNERSHIP_V: Final = TOOLS_DIR / "rocq" / "runtime_ownership.v"

RUNTIME_OWNERSHIP_THEOREMS: Final[tuple[str, ...]] = (
    "seq_take_skip_reconstruct",
    "seq_take_succ_at",
    "slots_alloc_vacant_wf",
    "slots_disjoint_test_exact",
    "slots_read_live_prefix",
    "slots_write_vacant_extends_live",
    "copy_representation_preserves_vacant_and_establishes_rep_eq",
    "transfer_type_moves_ownership_and_vacates_source",
    "transfer_without_copy_refused",
    "bounded_iter_step_laws",
    "selective_invariant_lift_restoration",
    "slots_capacity_invariant_relocation",
    "capacity_invariance_4",
    "capacity_invariance_billion",
)

CAPACITY_GALLINA_MAX_BYTES: Final = 4 * 1024 * 1024
CAPACITY_REPLAY_MAX_SECONDS: Final = 120.0


@dataclass(frozen=True, slots=True)
class OwnershipLaw:
    """Published mapping from a HoldFast ownership operation to its C symbol and Rocq theorem."""

    holdfast_op: str
    c_type: str
    c_symbol: str
    rocq_theorem: str

    def as_json(self) -> dict[str, str]:
        return {
            "holdfast_op": self.holdfast_op,
            "c_type": self.c_type,
            "c_symbol": self.c_symbol,
            "rocq_theorem": self.rocq_theorem,
        }


OWNERSHIP_REPRESENTATIONS: Final[dict[str, OwnershipLaw]] = {
    "type:Slots": OwnershipLaw(
        "Slots<T, capacity>",
        "struct holdfast_slots_u32",
        "holdfast_slots_u32",
        "RuntimeOwnership.slots_alloc_vacant_wf",
    ),
    "Slots.AllocVacant": OwnershipLaw(
        "Slots.AllocVacant",
        "struct holdfast_slots_u32",
        "holdfast_slots_u32_init",
        "RuntimeOwnership.slots_alloc_vacant_wf",
    ),
    "Slots.Read": OwnershipLaw(
        "Slots.Read",
        "unsigned int",
        "holdfast_slots_u32_read",
        "RuntimeOwnership.slots_read_live_prefix",
    ),
    "Slots.Push": OwnershipLaw(
        "Slots.Push",
        "int",
        "holdfast_slots_u32_push",
        "RuntimeOwnership.slots_write_vacant_extends_live",
    ),
    "Slots.Write": OwnershipLaw(
        "Slots.Write",
        "int",
        "holdfast_slots_u32_push",
        "RuntimeOwnership.slots_write_vacant_extends_live",
    ),
    "Slots.Disjoint": OwnershipLaw(
        "Slots.Disjoint",
        "int",
        "holdfast_slots_u32_disjoint",
        "RuntimeOwnership.slots_disjoint_test_exact",
    ),
    "Slots.CopyRepresentation": OwnershipLaw(
        "Slots.CopyRepresentation",
        "int",
        "holdfast_slots_u32_copy_representation",
        "RuntimeOwnership.copy_representation_preserves_vacant_and_establishes_rep_eq",
    ),
    "Slots.TransferType": OwnershipLaw(
        "Slots.TransferType",
        "int",
        "holdfast_slots_u32_transfer_type",
        "RuntimeOwnership.transfer_type_moves_ownership_and_vacates_source",
    ),
    "IBoundedIterable.Step": OwnershipLaw(
        "IBoundedIterable.Step",
        "int",
        "holdfast_slots_u32_iter_step",
        "RuntimeOwnership.bounded_iter_step_laws",
    ),
    "open.lifts": OwnershipLaw(
        "open (...) lifts ...",
        "int",
        "holdfast_invariant_guard",
        "RuntimeOwnership.selective_invariant_lift_restoration",
    ),
}

RUNTIME_OWNERSHIP_C_PREAMBLE: Final[str] = """\
#ifndef HOLDFAST_RUNTIME_OWNERSHIP_H
#define HOLDFAST_RUNTIME_OWNERSHIP_H

/* Freestanding HoldFast Q25ay ownership & Slots<u32, capacity> runtime helpers. */
struct holdfast_slots_u32 {
    unsigned long base;
    unsigned long capacity;
    unsigned long live_count;
    int tag;
    int perm_read;
    int perm_write;
    unsigned int *data;
    unsigned int *rep_staging;
    int has_rep_copy;
    unsigned long rep_copied_from_base;
    unsigned long rep_copied_count;
};

static inline struct holdfast_slots_u32 holdfast_slots_u32_init(
    unsigned long base, unsigned long capacity, unsigned int *data, unsigned int *rep_staging) {
    struct holdfast_slots_u32 s;
    s.base = base;
    s.capacity = capacity;
    s.live_count = 0UL;
    s.tag = 1;
    s.perm_read = 1;
    s.perm_write = 1;
    s.data = data;
    s.rep_staging = rep_staging;
    s.has_rep_copy = 0;
    s.rep_copied_from_base = 0UL;
    s.rep_copied_count = 0UL;
    return s;
}

static inline int holdfast_extents_disjoint(unsigned long a, unsigned long a_len,
                                           unsigned long b, unsigned long b_len) {
    if (a_len == 0UL || b_len == 0UL) return 1;
    if (a <= b) return a_len <= b - a;
    return b_len <= a - b;
}

static inline int holdfast_slots_u32_disjoint(
    const struct holdfast_slots_u32 *a, const struct holdfast_slots_u32 *b) {
    return holdfast_extents_disjoint(a->base, a->capacity, b->base, b->capacity);
}

static inline unsigned int holdfast_slots_u32_read(
    const struct holdfast_slots_u32 *s, unsigned long idx) {
    if (!s->tag || !s->perm_read || idx >= s->live_count) return 0U;
    return s->data[idx];
}

static inline int holdfast_slots_u32_push(
    struct holdfast_slots_u32 *s, unsigned int val) {
    if (!s->tag || !s->perm_write || s->live_count >= s->capacity) return -1;
    s->data[s->live_count] = val;
    s->live_count += 1UL;
    s->has_rep_copy = 0;
    return 0;
}

static inline int holdfast_slots_u32_copy_representation(
    const struct holdfast_slots_u32 *src, struct holdfast_slots_u32 *dst, unsigned long count) {
    unsigned long i;
    if (!src->tag || !src->perm_read || !dst->tag || !dst->perm_write) return -1;
    if (!holdfast_slots_u32_disjoint(src, dst)) return -1;
    if (count > src->live_count || dst->live_count + count > dst->capacity) return -1;
    for (i = 0UL; i < count; i += 1UL) {
        dst->rep_staging[i] = src->data[i];
    }
    dst->has_rep_copy = 1;
    dst->rep_copied_from_base = src->base;
    dst->rep_copied_count = count;
    return 0;
}

static inline int holdfast_slots_u32_transfer_type(
    struct holdfast_slots_u32 *src, struct holdfast_slots_u32 *dst, unsigned long count) {
    unsigned long i;
    if (!src->tag || !src->perm_write || !dst->tag || !dst->perm_write) return -1;
    if (!holdfast_slots_u32_disjoint(src, dst)) return -1;
    if (count != src->live_count || dst->live_count + count > dst->capacity) return -1;
    if (!dst->has_rep_copy || dst->rep_copied_from_base != src->base || dst->rep_copied_count != count) {
        return -1;
    }
    for (i = 0UL; i < count; i += 1UL) {
        dst->data[dst->live_count + i] = dst->rep_staging[i];
    }
    dst->live_count += count;
    dst->has_rep_copy = 0;
    dst->rep_copied_from_base = 0UL;
    dst->rep_copied_count = 0UL;
    src->live_count = 0UL;
    src->has_rep_copy = 0;
    src->rep_copied_from_base = 0UL;
    src->rep_copied_count = 0UL;
    return 0;
}

static inline int holdfast_slots_u32_iter_step(
    const struct holdfast_slots_u32 *s, unsigned long idx, unsigned int *out_elem) {
    if (!s->tag || !s->perm_read || idx >= s->live_count) return 0;
    *out_elem = s->data[idx];
    return 1;
}

#endif /* HOLDFAST_RUNTIME_OWNERSHIP_H */
"""


def _capacity_fixture(capacity_literal: str) -> bytes:
    source = f"""module HoldFastOwnershipCap;

public Unit RelocateBounded<ghost usize M, ghost usize N>(
    ref Slots<u32, M> dst, ref Slots<u32, N> src, usize count)
    requires Slots.Disjoint(dst, src)
    requires M == {capacity_literal}
    requires N == {capacity_literal}
    requires count <= N
    requires count <= M
    requires src.CanWrite
    requires dst.CanRead
    requires LivePrefix(src, count)
    requires VacantSuffix(src, count)
    requires VacantRange(dst, 0usize, M)
    ensures LivePrefix(dst, count)
    ensures VacantSuffix(dst, count)
    ensures VacantRange(src, 0usize, N)
    ensures PrefixModel(dst, count) == old(PrefixModel(src, count))
{{
    CopyRepresentation(src, ref dst, count);
    TransferType<u32>(ref src, ref dst, count);
    return ();
}}
"""
    return source.encode("utf-8")


def check_capacity_structure(
    small_state: elaborate._Elaborator,
    large_state: elaborate._Elaborator,
) -> None:
    """Verify identical obligation/proof structure after substituting the usize capacity literal."""
    small_literal = small_state.render(_int_term(_INT_SPECS["usize"], 4))
    large_literal = large_state.render(_int_term(_INT_SPECS["usize"], 1_000_000_000))
    if not any(large_literal in decl for decl in large_state.output):
        raise ValueError("capacity-invariance gate did not exercise the 10^9 capacity numeral")
    if small_state.output != [decl.replace(large_literal, small_literal) for decl in large_state.output]:
        raise ValueError("capacity-invariance gate changed proof structure beyond the capacity literal")


def run_capacity_invariance_gate(root: Path, *, verify_rocq: bool = True) -> dict[str, object]:
    """Run the Q25ay capacity-invariance gate at 4usize and 1_000_000_000usize."""
    small_src = _capacity_fixture("4usize")
    large_src = _capacity_fixture("1_000_000_000usize")
    with parser.cached_build(root) as compiled:
        small_parsed = parser.parse_source(compiled, small_src, surface=True)
        large_parsed = parser.parse_source(compiled, large_src, surface=True)

    small_elab, small_state = elaborate._checked_elaboration(small_src, small_parsed)
    large_elab, large_state = elaborate._checked_elaboration(large_src, large_parsed)

    if ledger := solver_ledger.ledger(small_elab.gallina):
        raise ValueError(f"capacity small fixture must declare zero axioms, found {ledger}")
    if ledger := solver_ledger.ledger(large_elab.gallina):
        raise ValueError(f"capacity large fixture must declare zero axioms, found {ledger}")

    small_work = elaborate.MAX_WORK - small_state.work
    large_work = elaborate.MAX_WORK - large_state.work
    small_red = elaborate.MAX_REDUCTIONS - small_state.reductions
    large_red = elaborate.MAX_REDUCTIONS - large_state.reductions

    if len(small_state.output) != len(large_state.output):
        raise ValueError(
            f"capacity-invariance gate failed: obligation count differs ({len(small_state.output)} vs {len(large_state.output)})"
        )
    if small_work != large_work or small_red != large_red:
        raise ValueError(
            f"capacity-invariance gate failed: work/reduction profile differs "
            f"(small={small_work}/{small_red}, large={large_work}/{large_red})"
        )
    check_capacity_structure(small_state, large_state)
    if len(small_elab.gallina) != len(large_elab.gallina):
        raise ValueError(
            f"capacity-invariance gate failed: Gallina byte length differs ({len(small_elab.gallina)} vs {len(large_elab.gallina)})"
        )
    if len(small_elab.gallina.encode("utf-8")) > CAPACITY_GALLINA_MAX_BYTES:
        raise ValueError(f"capacity-invariance Gallina exceeded 4 MiB budget: {len(small_elab.gallina)}")

    rocq_verified = False
    replay_seconds = 0.0
    if verify_rocq:
        start = time.monotonic()
        small_axioms, _, _ = rocq_cache.verify_gallina_units(
            [("HoldFastOwnershipCap.v", small_elab.gallina.encode("utf-8"))],
            audit_imports=("HoldFastOwnershipCap",),
            theorem_refs=[],
            module_name="HoldFastOwnershipCap",
            audit_filename="AuditOwnershipCapSmall.v",
            prefix="holdfast-ownership-cap-small-",
        )
        large_axioms, _, _ = rocq_cache.verify_gallina_units(
            [("HoldFastOwnershipCap.v", large_elab.gallina.encode("utf-8"))],
            audit_imports=("HoldFastOwnershipCap",),
            theorem_refs=[],
            module_name="HoldFastOwnershipCap",
            audit_filename="AuditOwnershipCapLarge.v",
            prefix="holdfast-ownership-cap-large-",
        )
        replay_seconds = round(time.monotonic() - start, 3)
        if small_axioms or large_axioms:
            raise ValueError(f"capacity-invariance gate reported axioms: small={small_axioms}, large={large_axioms}")
        if replay_seconds > CAPACITY_REPLAY_MAX_SECONDS:
            raise ValueError(f"capacity-invariance replay exceeded 120s budget: {replay_seconds}s")
        rocq_verified = True

    return {
        "small_capacity": "4usize",
        "large_capacity": "1_000_000_000usize",
        "obligation_count": len(small_state.output),
        "work_steps": small_work,
        "reduction_steps": small_red,
        "gallina_bytes": len(small_elab.gallina.encode("utf-8")),
        "replay_seconds": replay_seconds,
        "rocq_verified": rocq_verified,
        "axioms": [],
    }


def run_relocation_loan_pair(root: Path) -> dict[str, object]:
    """Verify the Q25ay element-loan and relocation positive/negative pair."""
    base_decl = b"""module HoldFastRelocationPair;
public bool Relocate(ref Slots<u32, 4> src, ref Slots<u32, 4> dst)
    requires src.CanWrite && dst.CanRead
    requires src.LivePrefix(1usize) && dst.VacantRange(0usize, 1usize)
    requires src.VacantRange(1usize, 4usize)
    requires Slots.Disjoint(src, dst)
    ensures dst.LivePrefix(1usize)
    ensures src.VacantRange(0usize, 4usize)
{
    CopyRepresentation(src, ref dst, 1usize);
    TransferType<u32>(ref src, ref dst, 1usize);
    return true;
}
public u32 Observe(in u32 value, bool relocated) ensures result == value { return value; }
public u32 Client(ref Slots<u32, 4> src, ref Slots<u32, 4> dst)
    requires src.CanWrite && src.CanRead && dst.CanRead
    requires 0usize < src.LiveCount
    requires src.LivePrefix(1usize) && dst.VacantRange(0usize, 1usize)
    requires src.VacantRange(1usize, 4usize)
    requires Slots.Disjoint(src, dst)
    ensures result == old(src[0usize])
{
"""
    invalid_src = base_decl + b"    return Observe(in src[0usize],\n        Relocate(ref src, ref dst));\n}"
    valid_src = base_decl + b"    let saved = src[0usize];\n    return Observe(in saved,\n        Relocate(ref src, ref dst));\n}"

    with parser.cached_build(root) as compiled:
        invalid_tree = parser.parse_source(compiled, invalid_src, surface=True)
        valid_tree = parser.parse_source(compiled, valid_src, surface=True)

    try:
        elaborate.elaborate(invalid_src, invalid_tree)
    except HoldFastError as exc:
        if "competing-loans" not in exc.message or "live shared loan" not in exc.message:
            raise ValueError(f"unexpected relocation loan error: {exc.message}") from exc
        refusal_record = {
            "line": exc.line,
            "column": exc.column,
            "message": exc.message,
        }
    else:
        raise AssertionError("element loan across relocation unexpectedly succeeded")

    checked = elaborate.elaborate(valid_src, valid_tree)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"valid relocation snapshot relies on solver axioms: {ledger}")

    return {
        "invalid_refused": refusal_record,
        "valid_gallina_sha256": sha256_bytes(checked.gallina.encode("utf-8")),
        "valid_axioms": [],
    }


def _run_ownership_c_oracle(*, mutate_fault: str | None = None) -> dict[str, object]:
    preamble = RUNTIME_OWNERSHIP_C_PREAMBLE
    if mutate_fault == "transfer_without_copy":
        target = "    if (!dst->has_rep_copy || dst->rep_copied_from_base != src->base || dst->rep_copied_count != count) {\n        return -1;\n    }"
        replacement = "    if (0 && (!dst->has_rep_copy || dst->rep_copied_from_base != src->base || dst->rep_copied_count != count)) {\n        return -1;\n    }"
        if target not in preamble:
            raise ValueError("failed to inject transfer_without_copy fault")
        preamble = preamble.replace(target, replacement, 1)
    elif mutate_fault == "oob_slot_write":
        target = "    if (!s->tag || !s->perm_write || s->live_count >= s->capacity) return -1;"
        replacement = "    if (!s->tag || !s->perm_write || s->live_count > s->capacity) return -1;"
        if target not in preamble:
            raise ValueError("failed to inject oob_slot_write fault")
        preamble = preamble.replace(target, replacement, 1)
    elif mutate_fault == "unvacated_source":
        target = "    src->live_count = 0UL;"
        replacement = "    /* keep src->live_count unvacated */"
        if target not in preamble:
            raise ValueError("failed to inject unvacated_source fault")
        preamble = preamble.replace(target, replacement, 1)

    c_driver = f"""#include <stdio.h>
{preamble}
int main(void) {{
    unsigned int src_buf[8] = {{0U}};
    unsigned int dst_buf[8] = {{0U}};
    unsigned int dst_rep[8] = {{0U}};
    struct holdfast_slots_u32 src = holdfast_slots_u32_init(0x1000UL, 4UL, src_buf, src_buf);
    struct holdfast_slots_u32 dst = holdfast_slots_u32_init(0x2000UL, 4UL, dst_buf, dst_rep);
    int p1 = holdfast_slots_u32_push(&src, 42U);
    int p2 = holdfast_slots_u32_push(&src, 99U);
    int tr_early = holdfast_slots_u32_transfer_type(&src, &dst, 2UL);
    int cp = holdfast_slots_u32_copy_representation(&src, &dst, 2UL);
    unsigned long dst_live_mid = dst.live_count;
    unsigned int saved = holdfast_slots_u32_read(&src, 0UL);
    int tr_ok = holdfast_slots_u32_transfer_type(&src, &dst, 2UL);
    unsigned int iter_sum = 0U;
    unsigned long idx;
    for (idx = 0UL; idx < dst.live_count; idx += 1UL) {{
        unsigned int elem = 0U;
        if (!holdfast_slots_u32_iter_step(&dst, idx, &elem)) break;
        iter_sum += elem;
        if (idx == 0UL) continue;
        break;
    }}
    int p_full = 0;
    holdfast_slots_u32_push(&dst, 7U);
    holdfast_slots_u32_push(&dst, 8U);
    p_full = holdfast_slots_u32_push(&dst, 9U);
    printf("push=%d,%d tr_early=%d cp=%d mid=%lu saved=%u tr_ok=%d src_live=%lu dst_live=%lu dst=%u,%u sum=%u oob=%d\\n",
           p1, p2, tr_early, cp, dst_live_mid, saved, tr_ok, src.live_count, dst.live_count,
           holdfast_slots_u32_read(&dst, 0UL), holdfast_slots_u32_read(&dst, 1UL), iter_sum, p_full);
    return 0;
}}
"""
    expected = "push=0,0 tr_early=-1 cp=0 mid=0 saved=42 tr_ok=0 src_live=0 dst_live=4 dst=42,99 sum=141 oob=-1\n"

    opt_results: dict[str, dict[str, object]] = {}
    with tempfile.TemporaryDirectory(prefix="holdfast-ownership-c-") as tmp:
        tmp_dir = Path(tmp)
        c_path = tmp_dir / "ownership_oracle.c"
        c_path.write_text(c_driver, encoding="utf-8")
        for opt in ("-O0", "-O2"):
            exe_path = tmp_dir / f"ownership_oracle_{opt[1:]}"
            comp = subprocess.run(
                ["cc", "-std=c11", opt, "-Wall", "-Wextra", "-Werror", str(c_path), "-o", str(exe_path)],
                capture_output=True,
                text=True,
                check=False,
                timeout=30,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"C11 ownership oracle failed to compile at {opt}: {comp.stderr.strip()}")
            run = subprocess.run([str(exe_path)], cwd=exe_path.parent, capture_output=True, text=True, check=False, timeout=30)
            if run.returncode != 0:
                raise RuntimeError(f"C11 ownership oracle exited {run.returncode} at {opt}: {run.stderr.strip()}")
            if run.stdout != expected:
                raise ValueError(f"ownership oracle mismatch at {opt}: expected {expected!r}, got {run.stdout!r}")
            opt_results[opt] = {
                "returncode": run.returncode,
                "stdout_sha256": sha256_bytes(run.stdout.encode("utf-8")),
            }
    return {"optimizations": opt_results, "output": expected.strip()}


def qualify_ownership(root: Path, *, verify_rocq: bool = True) -> dict[str, object]:
    """Qualify Q25ay represented sequence, Slots, bounded iteration, and relocation laws."""
    rocq_text = RUNTIME_OWNERSHIP_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"runtime_ownership.v must declare zero axioms, found {ledger}")

    axioms: list[str] = []
    rocq_verified = False
    if verify_rocq:
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            [("runtime_ownership.v", rocq_text.encode("utf-8"))],
            audit_imports=("runtime_ownership",),
            theorem_refs=[f"RuntimeOwnership.{name}" for name in RUNTIME_OWNERSHIP_THEOREMS],
            module_name="RuntimeOwnership",
            audit_filename="AuditRuntimeOwnership.v",
            prefix="holdfast-runtime-ownership-",
        )
        axioms = list(reported_axioms)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in RuntimeOwnership: {axioms}")
        rocq_verified = True

    capacity_gate = run_capacity_invariance_gate(root, verify_rocq=verify_rocq)
    relocation_pair = run_relocation_loan_pair(root)
    c_oracle = _run_ownership_c_oracle()

    fault_controls: dict[str, str] = {}
    for fault in ("transfer_without_copy", "oob_slot_write", "unvacated_source"):
        try:
            _run_ownership_c_oracle(mutate_fault=fault)
        except ValueError as exc:
            fault_controls[fault] = f"caught: {exc}"
        else:
            raise AssertionError(f"ownership fault control {fault!r} unexpectedly passed")

    return {
        "schema": 1,
        "item": "Q25ay",
        "accepted": True,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(RUNTIME_OWNERSHIP_THEOREMS),
        "c_preamble_sha256": sha256_bytes(RUNTIME_OWNERSHIP_C_PREAMBLE.encode("utf-8")),
        "capacity_invariance_gate": capacity_gate,
        "relocation_loan_pair": relocation_pair,
        "c_oracle": c_oracle,
        "fault_controls": fault_controls,
        "operation_receipts": [law.as_json() for law in OWNERSHIP_REPRESENTATIONS.values()],
        "pending_external_producers": {
            "Q25ba": "accepted packet validator receipt for production release",
            "Q25an": "concrete CHERI-RISC-V byte and scoped-resource laws over canonical Sail",
            "Q25ao": "retained source-to-target compiler refinement through CHERI-CompCert",
        },
    }


def main(argv: list[str] | None = None) -> int:
    _ = argv
    root = Path(__file__).resolve().parents[2]
    report = qualify_ownership(root, verify_rocq=True)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0
