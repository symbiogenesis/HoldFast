# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25fa carried-loan and lending-loop lowering, Rocq proofs, and C11 execution."""

from __future__ import annotations

from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    elaborate,
    env,
    lending_loop_lowering,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _parse_elaborate_lower(source: bytes) -> sync_lowering.LoweredModule:
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    ensure(not solver_ledger.ledger(checked.gallina), "emitted Gallina must declare zero solver axioms")
    return sync_lowering.lower_module(source, parsed, checked=checked)


def _rocq_proofs_case() -> None:
    rocq_text = lending_loop_lowering.LENDING_LOOP_LOWERING_V.read_text(encoding="utf-8")
    ensure(not solver_ledger.ledger(rocq_text), "lending_loop_lowering.v must declare zero axioms")
    ensure(len(lending_loop_lowering.LENDING_LOOP_LOWERING_THEOREMS) >= 10, "expected at least 10 theorems")

    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("lending_loop_lowering.v", rocq_text.encode("utf-8"))],
        audit_imports=("lending_loop_lowering",),
        theorem_refs=[
            f"LendingLoopLowering.{name}"
            for name in lending_loop_lowering.LENDING_LOOP_LOWERING_THEOREMS
        ],
        module_name="LendingLoopLowering",
        audit_filename="AuditLendingLoopLoweringTest.v",
        prefix="holdfast-lending-loop-test-rocq-",
    )
    ensure(axioms == [], f"expected 0 axioms under rocqchk, got {axioms!r}")


def _qualify_end_to_end_case() -> None:
    report = lending_loop_lowering.qualify_lending_loop_lowering(ROOT, replay_rocq=True)
    ensure(report.get("schema") == 1, f"unexpected schema: {report.get('schema')!r}")
    ensure(report.get("item") == "Q25fa", f"unexpected item: {report.get('item')!r}")
    ensure(report.get("accepted") is True, f"expected accepted=True: {report!r}")
    ensure(report.get("rocq_verified") is True, "expected rocq_verified=True")
    ensure(report.get("axioms") == [], f"unexpected axioms: {report.get('axioms')!r}")
    ensure(
        report.get("resource_theorems") == [
            "LendingResources.correspondence", "LendingResources.resume", "LendingResources.budget",
            "LendingResources.Trial.inhabited", "LendingResources.Trial.handoff_and_controls",
            "LendingCursor.carried",
        ],
        "missing filter execution, caller restoration or budget audit",
    )
    replay = cast("dict[str, list[str]]", report["safety_replay"])
    ensure(
        {"ExclusiveReview.decision", "ExclusiveReview.writeback", "ExclusiveReview.controls"}
        <= set(replay["audited"]),
        "missing exclusive access review",
    )

    theorems = report.get("theorems")
    trace = cast("dict[str, object]", report["filter_trace"])
    ensure(
        trace["kernel_theorem"] == "LendingReplay.executions"
        and trace["optimizations"] == ["-O0", "-O2"] and trace["calls_per_build"] == 258,
        f"incomplete filter comparison: {trace}",
    )
    ensure(
        isinstance(theorems, list) and len(theorems) >= 10,
        f"expected >= 10 theorems, got {theorems!r}",
    )

    pending = report.get("pending_external_producers")
    ensure(
        isinstance(pending, dict) and {"Q25am", "Q25an", "Q25ao", "Q25aq"} <= set(pending),
        f"missing pending_external_producers: {pending!r}",
    )

    neg = report.get("negative_source_controls")
    ensure(isinstance(neg, list) and len(neg) == 6, f"expected 6 negative controls, got {neg!r}")

    faults = report.get("fault_injection_controls")
    ensure(
        isinstance(faults, list)
        and len(faults) == 3
        and all(isinstance(f, dict) and f.get("detected") is True for f in faults),
        f"expected 3 detected fault-injection controls, got {faults!r}",
    )

    exec_rep = cast("dict[str, object]", report["execution"])
    opts = cast("dict[str, dict[str, object]]", exec_rep["optimizations"])
    ensure("-O0" in opts and "-O2" in opts, f"expected -O0 and -O2 execution results: {opts!r}")
    ensure(
        opts["-O0"]["stdout_sha256"] == opts["-O2"]["stdout_sha256"],
        "C11 output differed between -O0 and -O2",
    )

    if env.resolve_ccomp() is not None:
        compcert_sail = cast("dict[str, object]", exec_rep["compcert_sail"])
        ensure(
            compcert_sail.get("available") is True and compcert_sail.get("exit_code") == 0,
            f"expected FreeHold ccomp compile success, got {compcert_sail!r}",
        )


def _existing_lending_fixtures_lowering_case() -> None:
    fixtures_dir = ROOT / "tools" / "tests" / "fixtures"

    # 1. lending-range-exits.hf: all 4 exits (hit, break, exhaustion, empty range)
    range_low = _parse_elaborate_lower((fixtures_dir / "lending-range-exits.hf").read_bytes())
    range_driver = """\
#include <stdio.h>
int main(void) {
    unsigned char b_hit[6] = {44U, 0U, 7U, 31U, 61U, 99U};
    struct holdfast_span_byte s_hit = {0UL, 19UL, 4UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool r_hit = {0};
    MarkUntilNonZero(b_hit, &r_hit, &s_hit, 1UL, 1);

    unsigned char b_brk[6] = {44U, 0U, 7U, 31U, 61U, 99U};
    struct holdfast_span_byte s_brk = {0UL, 19UL, 4UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool r_brk = {0};
    MarkUntilNonZero(b_brk, &r_brk, &s_brk, 1UL, 0);

    unsigned char b_exh[6] = {44U, 0U, 0U, 0U, 61U, 99U};
    struct holdfast_span_byte s_exh = {0UL, 19UL, 4UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool r_exh = {0};
    MarkUntilNonZero(b_exh, &r_exh, &s_exh, 1UL, 1);

    unsigned char b_emp[6] = {44U, 0U, 7U, 31U, 61U, 99U};
    struct holdfast_span_byte s_emp = {0UL, 19UL, 4UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool r_emp = {0};
    MarkUntilNonZero(b_emp, &r_emp, &s_emp, 4UL, 1);

    printf("hit=%d:%u:%u,%u,%u,%u,%u brk=%d:%u,%u,%u,%u,%u exh=%d:%u,%u,%u,%u,%u emp=%d:%u,%u,%u,%u,%u\\n",
           r_hit.is_ok, b_hit[r_hit.ok.Bytes.cursor], b_hit[0], b_hit[1], b_hit[2], b_hit[3], b_hit[4],
           r_brk.is_ok, b_brk[0], b_brk[1], b_brk[2], b_brk[3], b_brk[4],
           r_exh.is_ok, b_exh[0], b_exh[1], b_exh[2], b_exh[3], b_exh[4],
           r_emp.is_ok, b_emp[0], b_emp[1], b_emp[2], b_emp[3], b_emp[4]);
    return 0;
}
"""
    range_rep = sync_lowering.verify_lowered_c(range_low, range_driver)
    ensure(
        range_rep["stdout"] == "hit=1:7:44,9,7,31,61 brk=0:44,9,7,31,61 exh=0:44,9,9,9,61 emp=0:44,0,7,31,61\n",
        f"lending-range-exits mismatch: {range_rep['stdout']!r}",
    )

    # 2. lending-filter-out.hf: borrowed-view return + out parameter initialization
    out_low = _parse_elaborate_lower((fixtures_dir / "lending-filter-out.hf").read_bytes())
    out_driver = """\
#include <stdio.h>
int main(void) {
    unsigned char b1[4] = {0U, 0U, 7U, 61U};
    struct holdfast_span_byte s1 = {0UL, 19UL, 3UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool r1 = {0};
    unsigned long idx1 = 99UL;
    FirstNonZeroAndIndex(b1, &r1, &s1, &idx1);

    unsigned char b2[4] = {0U, 0U, 0U, 61U};
    struct holdfast_span_byte s2 = {0UL, 19UL, 3UL, 1, 1, 1};
    struct holdfast_result_ByteView__bool r2 = {0};
    unsigned long idx2 = 99UL;
    FirstNonZeroAndIndex(b2, &r2, &s2, &idx2);

    unsigned char out_e = 0U, out_o = 0U, out_z = 0U;
    unsigned char w_e = WriteOrFallback(&out_e, 3UL, 1);
    unsigned char w_o = WriteOrFallback(&out_o, 3UL, 0);
    unsigned char w_z = WriteOrFallback(&out_z, 0UL, 1);

    printf("f1=%d:%lu:%u,%u,%u,%u f2=%d:%lu:%u,%u,%u,%u w=%u:%u,%u:%u,%u:%u\\n",
           r1.is_ok, idx1, b1[0], b1[1], b1[2], b1[3],
           r2.is_ok, idx2, b2[0], b2[1], b2[2], b2[3],
           w_e, out_e, w_o, out_o, w_z, out_z);
    return 0;
}
"""
    out_rep = sync_lowering.verify_lowered_c(out_low, out_driver)
    ensure(
        out_rep["stdout"] == "f1=1:2:9,9,7,61 f2=0:3:9,9,9,61 w=3:7,4:9,4:9\n",
        f"lending-filter-out mismatch: {out_rep['stdout']!r}",
    )

    # 3. loop-mutable-cursor.hf + returning-while-view.hf
    cur_low = _parse_elaborate_lower((fixtures_dir / "loop-mutable-cursor.hf").read_bytes())
    cur_driver = """\
#include <stdio.h>
int main(void) {
    struct holdfast_OuterBox a = {{254U, 71U}, 42U};
    unsigned char r0 = WriteAfterWalk(&a, 0UL, 0);
    struct holdfast_OuterBox b = {{254U, 71U}, 42U};
    unsigned char r1 = WriteAfterWalk(&b, 3UL, 1);
    struct holdfast_OuterBox c = {{254U, 71U}, 42U};
    unsigned char r2 = WriteAfterWalk(&c, 3UL, 0);
    printf("%u:%u,%u,%u|%u:%u,%u,%u|%u:%u,%u,%u\\n",
           r0, a.Inner.Leaf, a.Inner.Tag, a.Flag,
           r1, b.Inner.Leaf, b.Inner.Tag, b.Flag,
           r2, c.Inner.Leaf, c.Inner.Tag, c.Flag);
    return 0;
}
"""
    cur_rep = sync_lowering.verify_lowered_c(cur_low, cur_driver)
    ensure(
        cur_rep["stdout"] == "254:254,72,42|255:255,72,42|1:1,72,42\n",
        f"loop-mutable-cursor mismatch: {cur_rep['stdout']!r}",
    )

    sh_low = _parse_elaborate_lower((fixtures_dir / "returning-while-view.hf").read_bytes())
    sh_driver = """\
#include <stdio.h>
int main(void) {
    struct holdfast_Pair p0 = {254U, 61U};
    unsigned char s0 = SelectFirst(5U, 9U, &p0, 0UL, 0);
    struct holdfast_Pair p1 = {254U, 61U};
    unsigned char s1 = SelectFirst(5U, 9U, &p1, 3UL, 1);
    struct holdfast_Pair p2 = {254U, 61U};
    unsigned char s2 = SelectFirst(5U, 9U, &p2, 3UL, 0);
    printf("%u:%u,%u|%u:%u,%u|%u:%u,%u\\n",
           s0, p0.Count, p0.Frame,
           s1, p1.Count, p1.Frame,
           s2, p2.Count, p2.Frame);
    return 0;
}
"""
    sh_rep = sync_lowering.verify_lowered_c(sh_low, sh_driver)
    ensure(
        sh_rep["stdout"] == "5:254,61|5:255,61|5:1,61\n",
        f"returning-while-view mismatch: {sh_rep['stdout']!r}",
    )


def _trace_controls() -> None:
    lowered = _parse_elaborate_lower(lending_loop_lowering.QUALIFICATION_SOURCE)
    for site, mutation in (
        ("exitPos = i;", "exitPos = i; (void)holdfast_span_read(backing, buf, i);"),
        ("holdfast_span_copy_meta(&out->ok.Bytes, &selected);",
         "holdfast_span_copy_meta(&out->ok.Bytes, &selected); out->ok.Bytes.cursor = i;"),
        ("(*selectedIndex) = exitPos;", "(*selectedIndex) = len;"),
    ):
        ensure(lowered.c_source.count(site) == 1, f"filter control site changed: {site}")
        with raises(ValueError, msg=f"accepted {mutation}") as failure:
            lending_loop_lowering._filter_rows(lowered.c_source.replace(site, mutation))
        message = "missing filter probe" if site.startswith("(*") else "filter trace at -O0"
        ensure(message in str(failure.exception), f"unexpected failure: {failure.exception}")


def _negative_controls_and_ccomp_refusal_case() -> None:
    with parser.cached_build(ROOT) as compiled:
        for name, anchor, replacement, column_needle, expected_kind, expected_msg in (
            lending_loop_lowering.NEGATIVE_SOURCE_CONTROLS
        ):
            invalid = lending_loop_lowering.QUALIFICATION_SOURCE.replace(anchor, replacement)
            try:
                parsed = parser.parse_source(compiled, invalid, surface=True)
            except HoldFastError as parse_err:
                raise AssertionError(
                    f"negative control {name!r} failed to parse at {parse_err.line}:{parse_err.column}: {parse_err.message}"
                ) from parse_err
            with raises(HoldFastError, msg=f"{name} reached lowering unexpectedly") as failure:
                elaborate.elaborate(invalid, parsed)
            error = failure.exception
            target_line = next(
                num for num, line in enumerate(invalid.splitlines(), 1) if column_needle in line
            )
            target_col = invalid.splitlines()[target_line - 1].index(column_needle) + 1
            ensure(
                error.kind == expected_kind
                and (error.line, error.column) == (target_line, target_col)
                and expected_msg in error.message,
                f"wrong rejection for {name}: {error.kind}:{error.line}:{error.column}: {error}",
            )

    with raises(ValueError, msg="missing explicit ccomp_path must be refused"):
        lending_loop_lowering.qualify_lending_loop_lowering(
            ROOT,
            ccomp_path=ROOT / "nonexistent-ccomp-binary",
            replay_rocq=False,
        )


def cases() -> list[Case]:
    return [
        Case("Q25fa Rocq lending-loop lowering proofs (0 axioms under rocqchk)", _rocq_proofs_case, lane="toolchain"),
        Case("Q25fa qualify_lending_loop_lowering end-to-end", _qualify_end_to_end_case, lane="toolchain"),
        Case("Lending filter rejects an extra read, wrong cursor and lost output site", _trace_controls, lane="toolchain"),
        Case("Q25fa held-out lending fixture parity across C11 -O0/-O2", _existing_lending_fixtures_lowering_case, lane="toolchain"),
        Case("Q25fa negative source controls and ccomp path refusal", _negative_controls_and_ccomp_refusal_case, lane="toolchain"),
    ]
