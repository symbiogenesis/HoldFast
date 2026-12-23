# SPDX-License-Identifier: Apache-2.0
"""Q25cd two-phase receiver lowering qualification and Rocq/C11 verification.

Contract owners:
- [Two-phase receiver borrows](../../docs/language/core-design.md#two-phase-receiver-borrows)
- [Receiver qualification](../../docs/language/loan-analysis.md#two-phase-receiver-trial)
- [Q25cd](../../PLAN.md#q25cd)
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Final, cast

from toolchain import (
    HoldFastError,
    elaborate,
    first_slice,
    parser,
    receiver_transfer,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)

TOOLS_DIR: Final = Path(__file__).resolve().parents[1]
TWO_PHASE_LOWERING_V: Final = TOOLS_DIR / "rocq" / "two_phase_lowering.v"

TWO_PHASE_LOWERING_THEOREMS: Final[tuple[str, ...]] = (
    "reserve_allows_shared_arg_read",
    "args_eval_left_to_right",
    "early_error_cancels_reservation_unchanged",
    "activation_updates_and_restores",
    "compound_field_view_frames_siblings",
    "conflicting_mutation_refused",
    "computed_receiver_evaluated_once",
    "lowered_two_phase_agrees_with_source",
    "value_arguments_agree",
    "read_before_bump",
)

QUALIFICATION_SOURCE: Final[bytes] = b"""// SPDX-License-Identifier: Apache-2.0
module TwoPhaseLoweringTrial;

public record ByteBox(byte Count, byte Accum);

public interface CounterOps {
    public byte ReadCount(in This self);
    public byte ReadWithDelta(in This self, byte delta);
    public byte MutateCount(ref This self);
    public Unit Update(ref This self, byte delta);
    public Unit UpdatePair(ref This self, byte step, byte delta);
    public Unit UpdateFromView(ref This self, in byte delta);
}

public impl ByteBox : CounterOps {
    public byte ReadCount(in ByteBox self) {
        return self.Count;
    }

    public byte ReadWithDelta(in ByteBox self, byte delta) {
        return self.Accum.WrappingAdd(delta);
    }

    public byte MutateCount(ref ByteBox self) {
        self = ByteBox(self.Count.WrappingAdd(2u8), self.Accum);
        return self.Count;
    }

    public Unit Update(ref ByteBox self, byte delta) {
        self = ByteBox(self.Count.WrappingAdd(1u8), self.Accum.WrappingAdd(delta));
        return ();
    }

    public Unit UpdatePair(ref ByteBox self, byte step, byte delta) {
        self = ByteBox(self.Count.WrappingAdd(step), self.Accum.WrappingAdd(delta));
        return ();
    }

    public Unit UpdateFromView(ref ByteBox self, in byte delta) {
        self = ByteBox(self.Count.WrappingAdd(1u8), self.Accum.WrappingAdd(delta));
        return ();
    }
}

public interface FieldOps {
    public Unit AddCount(ref This self, in byte count);
}

public impl byte : FieldOps {
    public Unit AddCount(ref byte self, in byte count) {
        self = self.WrappingAdd(count);
        return ();
    }
}

private byte BumpOther(ref ByteBox other) {
    other = ByteBox(other.Count.WrappingAdd(10u8), other.Accum);
    return other.Count;
}

private ByteBox MakeTrackedBox(ref ByteBox tracker, byte accum) {
    tracker = ByteBox(tracker.Count.WrappingAdd(1u8), tracker.Accum);
    return ByteBox(tracker.Count, accum);
}

public Result<byte, ArithmeticError> FallibleStep(byte x) {
    return u8.CheckedAdd(x, 1u8);
}

public ByteBox TwoPhaseSelfRead(ref ByteBox buf) {
    buf.Update(buf.ReadCount());
    return buf;
}

public ByteBox TwoPhaseEffectfulArg(ref ByteBox buf, ref ByteBox other) {
    buf.Update(BumpOther(ref other));
    return buf;
}

public ByteBox TwoPhaseLeftToRightPair(ref ByteBox buf, ref ByteBox other1, ref ByteBox other2) {
    buf.UpdatePair(BumpOther(ref other1), BumpOther(ref other2));
    return buf;
}

public Result<ByteBox, ArithmeticError> TwoPhaseCancelOnError(ref ByteBox buf, byte x) {
    let step = FallibleStep(x);
    buf.Update(step?);
    return Ok(buf);
}

public ByteBox TwoPhaseDisjointFieldView(ref ByteBox buf) {
    buf.Accum.AddCount(in buf.Count);
    return buf;
}

public byte TwoPhaseComputedReceiver(ref ByteBox tracker, ref ByteBox other) {
    return MakeTrackedBox(ref tracker, 40u8).ReadWithDelta(BumpOther(ref other));
}
"""

NEGATIVE_CASES: Final[tuple[tuple[str, bytes, bytes, bytes, str], ...]] = (
    (
        "conflicting_ref_arg",
        b"    buf.Update(buf.ReadCount());",
        b"    buf.Update(BumpOther(ref buf));",
        b"ref buf",
        "conflicting-receiver-reservation",
    ),
    (
        "conflicting_mutating_method_arg",
        b"    buf.Update(buf.ReadCount());",
        b"    buf.Update(buf.MutateCount());",
        b"buf.MutateCount()",
        "conflicting-receiver-reservation",
    ),
    (
        "competing_in_view_arg",
        b"    buf.Update(buf.ReadCount());",
        b"    buf.UpdateFromView(in buf.Count);",
        b"buf.UpdateFromView",
        "competing-loans",
    ),
    (
        "competing_compound_field_view_arg",
        b"    buf.Accum.AddCount(in buf.Count);",
        b"    buf.Accum.AddCount(in buf.Accum);",
        b"buf.Accum.AddCount",
        "competing-loans",
    ),
)

_QUALIFICATION_DRIVER_C: Final[str] = """\
#include <stdio.h>
int main(void) {
    struct holdfast_ByteBox b1 = {5U, 100U}, r1 = {0};
    TwoPhaseSelfRead(&r1, &b1);

    struct holdfast_ByteBox b2 = {5U, 100U}, o2 = {7U, 50U}, r2 = {0};
    TwoPhaseEffectfulArg(&r2, &b2, &o2);

    struct holdfast_ByteBox b_ltr = {1U, 2U}, o_l = {3U, 0U}, o_r = {4U, 0U}, r_ltr = {0};
    TwoPhaseLeftToRightPair(&r_ltr, &b_ltr, &o_l, &o_r);

    struct holdfast_ByteBox b3_ok = {5U, 100U};
    struct holdfast_result_ByteBox__ArithmeticError res_ok = {0};
    TwoPhaseCancelOnError(&res_ok, &b3_ok, 10U);

    struct holdfast_ByteBox b3_err = {5U, 100U};
    struct holdfast_result_ByteBox__ArithmeticError res_err = {0};
    TwoPhaseCancelOnError(&res_err, &b3_err, 255U);

    struct holdfast_ByteBox b4 = {5U, 100U}, r4 = {0};
    TwoPhaseDisjointFieldView(&r4, &b4);

    struct holdfast_ByteBox trk = {0U, 0U}, oth = {2U, 0U};
    unsigned char r5 = TwoPhaseComputedReceiver(&trk, &oth);

    printf("sr=%u,%u eff=%u,%u:%u,%u ltr=%u,%u:%u,%u ok=%d:%u,%u err=%d:%d:%u,%u fv=%u,%u comp=%u:%u,%u\\n",
           r1.Count, r1.Accum,
           r2.Count, r2.Accum, o2.Count, o2.Accum,
           r_ltr.Count, r_ltr.Accum, o_l.Count, o_r.Count,
           res_ok.is_ok, b3_ok.Count, b3_ok.Accum,
           res_err.is_ok, res_err.err, b3_err.Count, b3_err.Accum,
           r4.Count, r4.Accum,
           r5, trk.Count, oth.Count);
    return 0;
}
"""

_EXPECTED_STDOUT: Final[str] = (
    "sr=6,105 eff=6,117:17,50 ltr=14,16:13,14 ok=1:6,111 err=0:1:5,100 fv=5,105 comp=52:1,12\n"
)

_CCOMP_QUALIFICATION_DRIVER_C: Final[str] = """\
int main(void) {
    struct holdfast_ByteBox b1 = {5U, 100U}, r1 = {0};
    TwoPhaseSelfRead(&r1, &b1);
    if (r1.Count != 6U || r1.Accum != 105U) return 1;

    struct holdfast_ByteBox b2 = {5U, 100U}, o2 = {7U, 50U}, r2 = {0};
    TwoPhaseEffectfulArg(&r2, &b2, &o2);
    if (r2.Count != 6U || r2.Accum != 117U || o2.Count != 17U || o2.Accum != 50U) return 2;

    struct holdfast_ByteBox b_ltr = {1U, 2U}, o_l = {3U, 0U}, o_r = {4U, 0U}, r_ltr = {0};
    TwoPhaseLeftToRightPair(&r_ltr, &b_ltr, &o_l, &o_r);
    if (r_ltr.Count != 14U || r_ltr.Accum != 16U || o_l.Count != 13U || o_r.Count != 14U) return 3;

    struct holdfast_ByteBox b3_ok = {5U, 100U};
    struct holdfast_result_ByteBox__ArithmeticError res_ok = {0};
    TwoPhaseCancelOnError(&res_ok, &b3_ok, 10U);
    if (!res_ok.is_ok || b3_ok.Count != 6U || b3_ok.Accum != 111U) return 4;

    struct holdfast_ByteBox b3_err = {5U, 100U};
    struct holdfast_result_ByteBox__ArithmeticError res_err = {0};
    TwoPhaseCancelOnError(&res_err, &b3_err, 255U);
    if (res_err.is_ok || res_err.err != 1 || b3_err.Count != 5U || b3_err.Accum != 100U) return 5;

    struct holdfast_ByteBox b4 = {5U, 100U}, r4 = {0};
    TwoPhaseDisjointFieldView(&r4, &b4);
    if (r4.Count != 5U || r4.Accum != 105U) return 6;

    struct holdfast_ByteBox trk = {0U, 0U}, oth = {2U, 0U};
    unsigned char r5 = TwoPhaseComputedReceiver(&trk, &oth);
    if (r5 != 52U || trk.Count != 1U || oth.Count != 12U) return 7;
    return 0;
}
"""


def _check_negative_neighbors(compiled: parser.Build) -> list[dict[str, object]]:
    results: list[dict[str, object]] = []
    for name, old_stmt, new_stmt, column_needle, message in NEGATIVE_CASES:
        invalid = QUALIFICATION_SOURCE.replace(old_stmt, new_stmt)
        parsed = parser.parse_source(compiled, invalid, surface=True)
        try:
            elaborate.elaborate(invalid, parsed)
        except HoldFastError as error:
            target_line = next(num for num, line in enumerate(invalid.splitlines(), 1) if new_stmt in line)
            target_col = invalid.splitlines()[target_line - 1].index(column_needle) + 1
            if error.kind != "type" or (error.line, error.column) != (target_line, target_col) or message not in error.message:
                raise ValueError(
                    f"negative case '{name}' rejected with wrong error: "
                    f"{error.kind}:{error.line}:{error.column}: {error.message}"
                ) from error
            results.append({
                "name": name,
                "kind": error.kind,
                "line": error.line,
                "column": error.column,
                "message": error.message,
            })
        else:
            raise AssertionError(f"negative case '{name}' unexpectedly passed elaboration")
    return results


def _verify_two_phase_receipts(lowered: sync_lowering.LoweredModule) -> list[dict[str, object]]:
    two_phase_calls = cast("list[dict[str, object]]", lowered.receipt["two_phase_calls"])
    expected_callers = {
        ("TwoPhaseSelfRead", "ReadCount", "in"),
        ("TwoPhaseSelfRead", "Update", "ref"),
        ("TwoPhaseEffectfulArg", "Update", "ref"),
        ("TwoPhaseLeftToRightPair", "UpdatePair", "ref"),
        ("TwoPhaseCancelOnError", "Update", "ref"),
        ("TwoPhaseDisjointFieldView", "AddCount", "ref"),
        ("TwoPhaseComputedReceiver", "ReadWithDelta", "in"),
    }
    observed = {(c["caller"], c["method"], c["mode"]) for c in two_phase_calls}
    if not expected_callers <= observed:
        raise ValueError(f"missing expected two_phase_calls entries: {expected_callers - observed!r}")

    for call_rec in two_phase_calls:
        c_start = cast("int", call_rec["c_start_line"])
        c_end = cast("int", call_rec["c_end_line"])
        if c_start < 1 or c_end < c_start:
            raise ValueError(f"invalid C line span in two_phase_calls: {call_rec!r}")
        hit = sync_lowering.lookup_source_for_c_line(lowered.source_map, c_start)
        if hit is None or hit.get("rule_family") != "two_phase_receiver":
            raise ValueError(f"source_map at C line {c_start} missing two_phase_receiver: {hit!r}")

    fv_call = next(c for c in two_phase_calls if c["caller"] == "TwoPhaseDisjointFieldView")
    if fv_call["field_path"] != ["Accum"] or fv_call["receiver_expr"] != "buf.Accum":
        raise ValueError(f"unexpected compound field receiver receipt: {fv_call!r}")
    return two_phase_calls


def qualify_two_phase_lowering(
    root: Path,
    *,
    ccomp_path: Path | None = None,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Qualify Q25cd two-phase receiver lowering with Rocq 9.3.0/rocqchk and C11 execution."""
    resolved_ccomp = first_slice._resolve_ccomp(ccomp_path)
    rocq_text = TWO_PHASE_LOWERING_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    if ledger := solver_ledger.ledger(rocq_text):
        raise ValueError(f"two_phase_lowering.v must declare zero axioms, found {ledger}")

    axioms: list[str] = []
    rocq_verified = False
    if replay_rocq:
        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            [("two_phase_lowering.v", rocq_text.encode("utf-8"))],
            audit_imports=("two_phase_lowering",),
            theorem_refs=[f"TwoPhaseLowering.{name}" for name in TWO_PHASE_LOWERING_THEOREMS],
            module_name="TwoPhaseLowering",
            audit_filename="AuditTwoPhaseLowering.v",
            prefix="holdfast-two-phase-lowering-",
        )
        axioms = list(reported_axioms)
        if axioms:
            raise ValueError(f"rocqchk reported axioms in TwoPhaseLowering: {axioms}")
        rocq_verified = True

    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, QUALIFICATION_SOURCE, surface=True)
        negative_controls = _check_negative_neighbors(compiled)

    checked = elaborate.elaborate(QUALIFICATION_SOURCE, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    if ledger := solver_ledger.ledger(checked.gallina):
        raise ValueError(f"two-phase qualification module relies on solver axioms: {ledger}")

    lowered = sync_lowering.lower_module(QUALIFICATION_SOURCE, parsed, checked=checked)
    two_phase_calls = _verify_two_phase_receipts(lowered)

    exec_report = sync_lowering.verify_lowered_c(
        lowered,
        _QUALIFICATION_DRIVER_C,
        ccomp_path=resolved_ccomp,
        ccomp_driver_c=_CCOMP_QUALIFICATION_DRIVER_C,
    )
    if exec_report["stdout"] != _EXPECTED_STDOUT:
        raise ValueError(
            f"two-phase qualification C11 output mismatch:\n"
            f"expected: {_EXPECTED_STDOUT!r}\ngot:      {exec_report['stdout']!r}"
        )

    return {
        "schema": 1,
        "item": "Q25cd",
        "transfer": receiver_transfer.qualify(root, resolved_ccomp, replay_rocq=replay_rocq),
        "accepted": True,
        "module": lowered.module_name,
        "rocq_verified": rocq_verified,
        "axioms": axioms,
        "theorems": list(TWO_PHASE_LOWERING_THEOREMS),
        "two_phase_calls": two_phase_calls,
        "execution": exec_report,
        "negative_controls": negative_controls,
        "receipt": lowered.receipt,
        "pending_external_producers": dict(sync_lowering.PENDING_EXTERNAL_PRODUCERS),
    }


def main(argv: list[str] | None = None) -> int:
    _ = argv
    root = Path(__file__).resolve().parents[2]
    report = qualify_two_phase_lowering(root, replay_rocq=True)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0
