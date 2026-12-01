# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25cd two-phase receiver lowering, Rocq proofs, receipts, and C11 execution."""

from __future__ import annotations

from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    elaborate,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
    two_phase_lowering,
)

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _parse_and_elaborate(source: bytes) -> tuple[object, elaborate.CheckedElaboration]:
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    return parsed, checked


def _rocq_proofs_case() -> None:
    rocq_text = two_phase_lowering.TWO_PHASE_LOWERING_V.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_text)
    ensure(not solver_ledger.ledger(rocq_text), "two_phase_lowering.v must declare zero axioms")
    ensure(len(two_phase_lowering.TWO_PHASE_LOWERING_THEOREMS) >= 8, "expected at least 8 theorems")

    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("two_phase_lowering.v", rocq_text.encode("utf-8"))],
        audit_imports=("two_phase_lowering",),
        theorem_refs=[
            f"TwoPhaseLowering.{name}" for name in two_phase_lowering.TWO_PHASE_LOWERING_THEOREMS
        ],
        module_name="TwoPhaseLowering",
        audit_filename="AuditTwoPhaseLoweringTest.v",
        prefix="holdfast-two-phase-test-rocq-",
    )
    ensure(axioms == [], f"expected 0 axioms under rocqchk, got {axioms!r}")


def _qualify_end_to_end_case() -> None:
    report = two_phase_lowering.qualify_two_phase_lowering(ROOT, replay_rocq=True)
    ensure(report.get("schema") == 1, f"unexpected schema: {report.get('schema')!r}")
    ensure(report.get("item") == "Q25cd", f"unexpected item: {report.get('item')!r}")
    ensure(report.get("accepted") is True, f"expected accepted=True: {report!r}")
    ensure(report.get("rocq_verified") is True, "expected rocq_verified=True")
    ensure(report.get("axioms") == [], f"unexpected axioms: {report.get('axioms')!r}")

    pending = report.get("pending_external_producers")
    ensure(
        isinstance(pending, dict) and {"Q25am", "Q25an", "Q25ao", "Q25aq"} <= set(pending),
        f"missing pending_external_producers: {pending!r}",
    )
    neg = report.get("negative_controls")
    ensure(isinstance(neg, list) and len(neg) == 4, f"expected 4 negative controls, got {neg!r}")

    exec_rep = cast("dict[str, object]", report["execution"])
    opts = cast("dict[str, dict[str, object]]", exec_rep["optimizations"])
    ensure("-O0" in opts and "-O2" in opts, f"expected -O0 and -O2 execution results: {opts!r}")
    ensure(
        opts["-O0"]["stdout_sha256"] == opts["-O2"]["stdout_sha256"],
        "C11 output differed between -O0 and -O2",
    )


def _two_phase_order_cancellation_and_computed_receiver_case() -> None:
    source = b"""// SPDX-License-Identifier: Apache-2.0
module TwoPhaseOrderAndCancel;

public record ByteBox(byte Count, byte Accum);

public interface CounterOps {
    public byte ReadCount(in This self);
    public byte ReadWithDelta(in This self, byte delta);
    public Unit UpdatePair(ref This self, byte step, byte delta);
}

public impl ByteBox : CounterOps {
    public byte ReadCount(in ByteBox self) {
        return self.Count;
    }

    public byte ReadWithDelta(in ByteBox self, byte delta) {
        return self.Accum.WrappingAdd(delta);
    }

    public Unit UpdatePair(ref ByteBox self, byte step, byte delta) {
        self = ByteBox(self.Count.WrappingAdd(step), self.Accum.WrappingAdd(delta));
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

public Result<ByteBox, ArithmeticError> Arg0CancelBeforeArg1(ref ByteBox buf, ref ByteBox other, byte x) {
    let step = FallibleStep(x);
    buf.UpdatePair(step?, BumpOther(ref other));
    return Ok(buf);
}

public byte ComputedReceiverOnce(ref ByteBox tracker, ref ByteBox other) {
    return MakeTrackedBox(ref tracker, 40u8).ReadWithDelta(BumpOther(ref other));
}
"""
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)

    # Verify C phase order inside Arg0CancelBeforeArg1: Reserve -> Arg0 (?) -> Arg1 (BumpOther) -> Activate (UpdatePair)
    def _fn_body(name: str) -> str:
        c_lines = lowered.c_source.splitlines()
        start = next(i for i, ln in enumerate(c_lines) if f" {name}(" in ln and ln.rstrip().endswith("{"))
        end = next(i for i in range(start + 1, len(c_lines)) if c_lines[i] == "}")
        return "\n".join(c_lines[start:end + 1])

    fn_body = _fn_body("Arg0CancelBeforeArg1")
    idx_recv = fn_body.index("_hf_recv_0 = buf;")
    idx_cancel = fn_body.index("if (!hf_tmp_")
    idx_bump = fn_body.index("BumpOther(other);")
    idx_activate = fn_body.index("hf_impl_ByteBox__CounterOps__UpdatePair(_hf_recv_0")
    ensure(
        idx_recv < idx_cancel < idx_bump < idx_activate,
        f"two-phase order violated in lowered C:\n{fn_body}",
    )

    # Verify computed receiver evaluates MakeTrackedBox once before BumpOther
    comp_body = _fn_body("ComputedReceiverOnce")
    ensure(comp_body.count("MakeTrackedBox(") == 1, f"computed receiver evaluated more than once:\n{comp_body}")
    ensure(
        comp_body.index("MakeTrackedBox(") < comp_body.index("_hf_recv_0 = &") < comp_body.index("BumpOther(")
        < comp_body.index("hf_impl_ByteBox__CounterOps__ReadWithDelta(_hf_recv_0"),
        f"computed receiver / arg / activate order violated:\n{comp_body}",
    )

    driver_c = """\
#include <stdio.h>
int main(void) {
    struct holdfast_ByteBox b_ok = {5U, 100U}, o_ok = {3U, 0U};
    struct holdfast_result_ByteBox__ArithmeticError r_ok = {0};
    Arg0CancelBeforeArg1(&r_ok, &b_ok, &o_ok, 10U);

    struct holdfast_ByteBox b_err = {5U, 100U}, o_err = {3U, 0U};
    struct holdfast_result_ByteBox__ArithmeticError r_err = {0};
    Arg0CancelBeforeArg1(&r_err, &b_err, &o_err, 255U);

    struct holdfast_ByteBox trk = {0U, 0U}, oth = {2U, 0U};
    unsigned char comp = ComputedReceiverOnce(&trk, &oth);

    printf("ok=%d:%u,%u:%u err=%d:%u,%u:%u comp=%u:%u,%u\\n",
           r_ok.is_ok, b_ok.Count, b_ok.Accum, o_ok.Count,
           r_err.is_ok, b_err.Count, b_err.Accum, o_err.Count,
           comp, trk.Count, oth.Count);
    return 0;
}
"""
    exec_rep = sync_lowering.verify_lowered_c(lowered, driver_c)
    expected = "ok=1:16,113:13 err=0:5,100:3 comp=52:1,12\n"
    ensure(exec_rep["stdout"] == expected, f"execution mismatch: {exec_rep['stdout']!r}")


def _compound_receiver_view_and_field_path_case() -> None:
    source = (ROOT / "tools" / "tests" / "fixtures" / "compound-receiver-view.hf").read_bytes()
    parsed, checked = _parse_and_elaborate(source)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)

    tp_calls = cast("list[dict[str, object]]", lowered.receipt["two_phase_calls"])
    ensure(len(tp_calls) == 6, f"expected 6 two_phase_calls in compound-receiver-view.hf, got {len(tp_calls)}")
    for entry in tp_calls:
        hit = sync_lowering.lookup_source_for_c_line(lowered.source_map, cast("int", entry["c_start_line"]))
        ensure(
            hit is not None and hit.get("rule_family") == "two_phase_receiver",
            f"missing two_phase_receiver source_map hit for {entry!r}: {hit!r}",
        )

    driver_c = """\
#include <stdio.h>
int main(void) {
    struct holdfast_Buffer b1 = {10U, 20U, 7U};
    unsigned char a1 = UpdateWithRetainedAudit(&b1);

    struct holdfast_Buffer b2 = {10U, 20U, 7U};
    unsigned char a2 = ReadPayload(&b2, 99U);

    struct holdfast_Buffer b3 = {10U, 20U, 7U};
    ReadBeforeActivation(&b3);

    struct holdfast_Buffer b4 = {10U, 20U, 7U};
    PreserveArgumentWrite(&b4);

    struct holdfast_Buffer b5_err = {10U, 20U, 7U};
    struct holdfast_result_u8__bool r_err = {0};
    struct holdfast_result_u8__bool sel_err = {0, 1, 0U};
    CancelOrActivate(&r_err, &b5_err, &sel_err);

    struct holdfast_Buffer b5_ok = {10U, 20U, 7U};
    struct holdfast_result_u8__bool r_ok = {0};
    struct holdfast_result_u8__bool sel_ok = {1, 0, 42U};
    CancelOrActivate(&r_ok, &b5_ok, &sel_ok);

    printf("u=%u:%u,%u,%u r=%u:%u,%u,%u act=%u,%u,%u wr=%u,%u,%u cerr=%d:%u,%u,%u cok=%d:%u:%u,%u,%u\\n",
           a1, b1.Left, b1.Right, b1.Audit,
           a2, b2.Left, b2.Right, b2.Audit,
           b3.Left, b3.Right, b3.Audit,
           b4.Left, b4.Right, b4.Audit,
           r_err.is_ok, b5_err.Left, b5_err.Right, b5_err.Audit,
           r_ok.is_ok, r_ok.ok, b5_ok.Left, b5_ok.Right, b5_ok.Audit);
    return 0;
}
"""
    exec_rep = sync_lowering.verify_lowered_c(lowered, driver_c)
    expected = "u=7:17,27,7 r=30:10,20,99 act=30,30,7 wr=8,8,8 cerr=0:10,20,7 cok=1:7:42,42,7\n"
    ensure(exec_rep["stdout"] == expected, f"compound-receiver-view mismatch: {exec_rep['stdout']!r}")


def _negative_conflicts_refused_before_lowering_case() -> None:
    with parser.cached_build(ROOT) as compiled:
        for name, old_stmt, new_stmt, column_needle, message in two_phase_lowering.NEGATIVE_CASES:
            invalid = two_phase_lowering.QUALIFICATION_SOURCE.replace(old_stmt, new_stmt)
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg=f"{name} reached lowering unexpectedly") as failure:
                elaborate.elaborate(invalid, parsed)
            error = failure.exception
            target_line = next(num for num, line in enumerate(invalid.splitlines(), 1) if new_stmt in line)
            target_col = invalid.splitlines()[target_line - 1].index(column_needle) + 1
            ensure(
                error.kind == "type" and (error.line, error.column) == (target_line, target_col) and message in error.message,
                f"wrong rejection for {name}: {error.line}:{error.column}: {error}",
            )

    with raises(ValueError, msg="missing explicit ccomp_path must be refused"):
        two_phase_lowering.qualify_two_phase_lowering(
            ROOT,
            ccomp_path=ROOT / "nonexistent-ccomp-binary",
            replay_rocq=False,
        )


def cases() -> list[Case]:
    return [
        Case("Q25cd Rocq two-phase lowering proofs (0 axioms under rocqchk)", _rocq_proofs_case, lane="toolchain"),
        Case("Q25cd qualify_two_phase_lowering end-to-end", _qualify_end_to_end_case, lane="toolchain"),
        Case("Q25cd two-phase order, ? cancellation, and computed receiver", _two_phase_order_cancellation_and_computed_receiver_case, lane="toolchain"),
        Case("Q25cd compound receiver view, field_path receipts, and C11 execution", _compound_receiver_view_and_field_path_case, lane="toolchain"),
        Case("Q25cd negative two-phase conflicts refused before lowering", _negative_conflicts_refused_before_lowering_case, lane="toolchain"),
    ]
