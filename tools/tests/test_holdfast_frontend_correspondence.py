# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25at checked synchronous frontend correspondence, Rocq proofs, and C11 execution."""

from __future__ import annotations

import copy
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    elaborate,
    env,
    frontend_correspondence,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.elaborate_types import CheckedElaboration
from toolchain.source import SourceIndex

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _rocq_proofs_case() -> None:
    rocq_text = frontend_correspondence.FRONTEND_CORRESPONDENCE_V.read_text(encoding="utf-8")
    ensure(
        not solver_ledger.ledger(rocq_text),
        "frontend_correspondence.v must declare zero axioms",
    )
    ensure(
        len(frontend_correspondence.FRONTEND_CORRESPONDENCE_THEOREMS) >= 8,
        "expected at least 8 theorems in FrontendCorrespondence",
    )

    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("frontend_correspondence.v", rocq_text.encode("utf-8"))],
        audit_imports=("frontend_correspondence",),
        theorem_refs=[
            f"FrontendCorrespondence.{name}"
            for name in frontend_correspondence.FRONTEND_CORRESPONDENCE_THEOREMS
        ],
        module_name="FrontendCorrespondence",
        audit_filename="AuditFrontendCorrespondenceTest.v",
        prefix="holdfast-frontend-corr-test-",
    )
    ensure(axioms == [], f"expected 0 axioms under rocqchk, got {axioms!r}")


def _examples_module_correspondence_case() -> None:
    optional_ccomp = env.resolve_ccomp()

    fs_rep = frontend_correspondence.check_module_correspondence(
        ROOT, ROOT / "examples" / "first_slice.hf", replay_rocq=False, ccomp_path=optional_ccomp,
    )
    ensure(fs_rep.get("c11_lowering_applicable") is True, f"first_slice lowering failed: {fs_rep!r}")
    fs_guards = cast("list[dict[str, object]]", fs_rep["partial_word_guards"])
    ensure(len(fs_guards) >= 3, f"expected >= 3 partial word guards in first_slice.hf, got {len(fs_guards)}")
    ensure(
        all(g["guard_proved"] is True and g["width"] == "usize" for g in fs_guards),
        f"unexpected first_slice partial word guards: {fs_guards!r}",
    )
    fs_erased = cast("list[dict[str, object]]", fs_rep["erased_proof_sites"])
    ensure(len(fs_erased) >= 20, f"expected >= 20 erased proof sites in first_slice.hf, got {len(fs_erased)}")

    cs_rep = frontend_correspondence.check_module_correspondence(
        ROOT, ROOT / "examples" / "copy_service.hf", replay_rocq=False, ccomp_path=optional_ccomp,
    )
    ensure(cs_rep.get("c11_lowering_applicable") is True, f"copy_service lowering failed: {cs_rep!r}")
    cs_guards = cast("list[dict[str, object]]", cs_rep["partial_word_guards"])
    cs_ops = {cast("str", g["operator"]) for g in cs_guards}
    ensure(
        {"+", "*", "ShiftLeft", "ShiftRight"} <= cs_ops,
        f"copy_service missing expected partial word ops: {cs_ops!r}",
    )
    cs_calls = cast("list[dict[str, object]]", cs_rep["resolved_calls"])
    ensure(len(cs_calls) >= 5, f"expected resolved calls in copy_service.hf, got {cs_calls!r}")

    wc_rep = frontend_correspondence.check_module_correspondence(
        ROOT, ROOT / "examples" / "word_count.hf", replay_rocq=False, ccomp_path=optional_ccomp,
    )
    ensure(
        wc_rep.get("c11_lowering_applicable") is False
        and "Nat" in cast("str", wc_rep.get("c11_lowering_refusal", "")),
        f"word_count.hf should report Nat refusal for C11 lowering: {wc_rep!r}",
    )
    wc_lemmas = cast("list[str]", wc_rep.get("word_proof_lemmas", []))
    ensure(len(wc_lemmas) >= 1, f"expected word_proof_lemmas for word_count.hf: {wc_lemmas!r}")

    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "mixed.hf"
        path.write_bytes("module Mixed;\r\npublic u32 Sub(u32 a, u32 b) requires a >= b\r    => a - b;\n".encode())
        mixed = frontend_correspondence.check_module_correspondence(ROOT, path, replay_rocq=False)
        guard, = cast("list[dict[str, object]]", mixed["partial_word_guards"])
        ensure((guard["source_line"], guard["source_column"]) == (3, 8), "incorrect mixed-newline guard site")


def _qualify_end_to_end_case() -> None:
    optional_ccomp = env.resolve_ccomp()
    packet = (ROOT / "examples/first_slice.hf").read_bytes()
    with (
        patch.object(parser, "parse_source", wraps=parser.parse_source) as parse,
        patch.object(elaborate, "elaborate", wraps=elaborate.elaborate) as check,
        patch.object(sync_lowering, "lower_module", wraps=sync_lowering.lower_module) as lower,
    ):
        report = frontend_correspondence.qualify_frontend_correspondence(
            ROOT, replay_rocq=True, ccomp_path=optional_ccomp,
        )
    ensure(sum(call.args[1] == packet for call in parse.call_args_list) == 1,
           "reparsed the inferred packet")
    ensure(sum(call.args[0] == packet for call in check.call_args_list) == 1,
           "rechecked the inferred packet")
    ensure(sum((value.source if isinstance(value, SourceIndex) else value) == packet
               for value, *_ in (call.args for call in lower.call_args_list)) == 1,
           "lowered the inferred packet more than once")
    ensure(report.get("schema") == 1, f"unexpected schema: {report.get('schema')!r}")
    ensure(report.get("item") == "Q25at", f"unexpected item: {report.get('item')!r}")
    ensure(report.get("accepted") is True, f"expected accepted=True: {report!r}")
    ensure(report.get("rocq_verified") is True, "expected rocq_verified=True")
    ensure(report.get("axioms") == [], f"unexpected axioms: {report.get('axioms')!r}")

    pending = report.get("pending_external_producers")
    ensure(
        isinstance(pending, dict) and {"Q25am", "Q25an", "Q25ao", "Q25aq"} <= set(pending),
        f"missing pending_external_producers: {pending!r}",
    )

    pairs = cast("list[dict[str, object]]", report["equivalence_pairs"])
    ensure(len(pairs) == 2, f"expected 2 equivalence pairs, got {len(pairs)}")
    for pair in pairs:
        ensure(pair["gallina_equivalent"] is True, f"Gallina mismatch in {pair['name']}")
        ensure(pair["c11_byte_identical"] is True, f"C11 mismatch in {pair['name']}")
        exec_rep = cast("dict[str, object]", pair["execution"])
        opts = cast("dict[str, dict[str, object]]", exec_rep["optimizations"])
        ensure("-O0" in opts and "-O2" in opts, f"missing -O0/-O2 runs in {pair['name']}")
        ensure(
            opts["-O0"]["stdout_sha256"] == opts["-O2"]["stdout_sha256"],
            f"-O0 and -O2 diverged for {pair['name']}",
        )
        if optional_ccomp is not None:
            compcert = cast("dict[str, object]", exec_rep["compcert_sail"])
            ensure(
                compcert.get("available") is True and compcert.get("exit_code") == 0,
                f"FreeHold ccomp failed for {pair['name']}: {compcert!r}",
            )

    pw_fix = cast("dict[str, object]", report["partial_word_fixture"])
    ensure(pw_fix["proof_erasure_byte_identical"] is True, "proof erasure changed C11 bytes")
    covered = set(cast("list[str]", pw_fix["covered_operators"]))
    ensure(
        {"+", "-", "*", "/", "%", "unary-", "ShiftLeft", "ShiftRight"} <= covered,
        f"missing partial word operators in fixture: {covered!r}",
    )

    neg = cast("list[dict[str, object]]", report["negative_controls"])
    neg_names = {cast("str", entry["name"]) for entry in neg}
    expected_neg = {
        "ambiguous_runtime_literal",
        "conflicting_width_suffix",
        "conflicting_range_suffix",
        "out_of_range_literal",
        "unstable_index_expression",
        "unguarded_partial_overflow",
        "exhausted_analysis_budget",
        "stale_source_digest",
        "stale_syntax_snapshot",
        "tampered_partial_guard",
    }
    ensure(expected_neg <= neg_names, f"missing negative controls: {expected_neg - neg_names!r}")


def _explicit_vs_inferred_and_erasure_case() -> None:
    inferred = b"""// SPDX-License-Identifier: Apache-2.0
module InferredVsExplicit;

public record PairBox(u16 Lo, i16 Hi);

public PairBox BuildPair(usize len)
    requires len <= 10
{
    var usize total = 0;
    foreach (let i in 0..len)
        invariant i <= len
    {
        total = total.WrappingAdd(i);
    }
    let u16 lo = 65535;
    let i16 hi = -32768;
    return PairBox(lo, hi);
}
"""
    explicit = b"""// SPDX-License-Identifier: Apache-2.0
module InferredVsExplicit;

public record PairBox(u16 Lo, i16 Hi);

public PairBox BuildPair(usize len)
    requires len <= 10usize
{
    var usize total = 0usize;
    foreach (let i in 0usize..len)
        invariant i <= len
    {
        total = total.WrappingAdd(i);
    }
    let u16 lo = 65535u16;
    let i16 hi = -32768i16;
    return PairBox(lo, hi);
}
"""
    with_proof = explicit.replace(
        b"return PairBox(lo, hi);",
        b"assert lo == 65535u16 && hi == -32768i16;\n    proof { assert len <= 10usize; }\n    return PairBox(lo, hi);",
    )
    with parser.cached_build(ROOT) as compiled:
        pi = parser.parse_source(compiled, inferred, surface=True)
        pe = parser.parse_source(compiled, explicit, surface=True)
        pp = parser.parse_source(compiled, with_proof, surface=True)

    ci = elaborate.elaborate(inferred, pi)
    ce = elaborate.elaborate(explicit, pe)
    cp = elaborate.elaborate(with_proof, pp)
    ensure(
        ci.gallina.replace(ci.source_sha256, "<SRC>") == ce.gallina.replace(ce.source_sha256, "<SRC>"),
        "contextual inference changed elaborated Gallina",
    )

    li = sync_lowering.lower_module(inferred, pi, checked=ci)
    le = sync_lowering.lower_module(explicit, pe, checked=ce)
    lp = sync_lowering.lower_module(with_proof, pp, checked=cp)
    ensure(li.c_source == le.c_source == lp.c_source, "inferred, explicit, and proof-annotated C11 differed")

    driver_c = """\
#include <stdio.h>
int main(void) {
    struct holdfast_PairBox p = {0};
    BuildPair(&p, 5UL);
    printf("lo=%u hi=%d\\n", (unsigned int)p.Lo, (int)p.Hi);
    return 0;
}
"""
    rep = sync_lowering.verify_lowered_c(lp, driver_c)
    ensure(rep["stdout"] == "lo=65535 hi=-32768\n", f"unexpected PairBox output: {rep['stdout']!r}")


def _negative_controls_case() -> None:
    with parser.cached_build(ROOT) as compiled:
        ambig = b"module NegAmbigCase;\npublic u32 F() { let count = 0; return 1u32; }\n"
        ambig_p = parser.parse_source(compiled, ambig, surface=True)
        ambig_c = elaborate.elaborate(ambig, ambig_p)
        with raises(ValueError, msg="ambiguous runtime literal must be refused") as a_exc:
            sync_lowering.lower_module(ambig, ambig_p, checked=ambig_c)
        ensure("unconstrained Nat literal" in str(a_exc.exception), f"unexpected error: {a_exc.exception}")

        stale_a = b"module StaleCase;\npublic u32 F(u32 a) => a;\n"
        stale_b = b"module StaleCase;\npublic u32 F(u32 b) => b;\n"
        pa = parser.parse_source(compiled, stale_a, surface=True)
        ca = elaborate.elaborate(stale_a, pa)
        with raises(ValueError, msg="stale source digest must be refused"):
            sync_lowering.lower_module(stale_b, pa, checked=ca)

        pa_mut = copy.deepcopy(pa)
        pa_mut["mutated"] = 1
        with raises(ValueError, msg="mutated syntax must be refused"):
            sync_lowering.lower_module(stale_a, pa_mut, checked=ca)

        bad_guard = b"module BadDiv;\npublic u32 Div(u32 a, u32 b) => a / b;\n"
        with raises(HoldFastError, msg="unguarded division must be refused") as d_exc:
            elaborate.elaborate(bad_guard, parser.parse_source(compiled, bad_guard, surface=True))
        ensure(d_exc.exception.kind == "type", f"expected type error, got {d_exc.exception}")

        budget_src = (
            b"module BudgetNeg;\n"
            b"public definition Nat Burn(Nat n) decreases n => match (n) { 0 => 0, Succ(k) => Burn(k) + Burn(k) };\n"
            b"public lemma L() ensures Burn(18) == 0 proof { assert Burn(18) == 0; }\n"
        )
        with raises(HoldFastError, msg="exhausted budget must leave unresolved obligation") as b_exc:
            elaborate.elaborate(budget_src, parser.parse_source(compiled, budget_src, surface=True))
        ensure(b_exc.exception.kind == "limit", f"expected limit error, got {b_exc.exception}")

        good_op = b"module GoodOp;\npublic u32 Sub(u32 a, u32 b) requires a >= b => a - b;\n"
        gp = parser.parse_source(compiled, good_op, surface=True)
        gc = elaborate.elaborate(good_op, gp)
        tampered = CheckedElaboration(
            module=gc.module,
            gallina=gc.gallina,
            source_sha256=gc.source_sha256,
            syntax=gc.syntax,
            contextual_literal_types=gc.contextual_literal_types,
            call_declarations=gc.call_declarations,
            recursive_declarations=gc.recursive_declarations,
            constructor_suggestions=gc.constructor_suggestions,
            semantic_lints=gc.semantic_lints,
            empty_caller_domains=gc.empty_caller_domains,
            integer_operations={},
            runtime=gc.runtime,
            borrow_origins=gc.borrow_origins,
            proof_unit=gc.proof_unit,
        )
        with raises(ValueError, msg="tampered integer_operations must be refused"):
            sync_lowering.lower_module(good_op, gp, checked=tampered)

    with raises(ValueError, msg="missing explicit ccomp_path must be refused"):
        frontend_correspondence.qualify_frontend_correspondence(
            ROOT,
            replay_rocq=False,
            ccomp_path=ROOT / "nonexistent-ccomp-binary",
        )


def cases() -> list[Case]:
    return [
        Case("Q25at Rocq frontend correspondence proofs (0 axioms under rocqchk)", _rocq_proofs_case, lane="toolchain"),
        Case("Q25at check_module_correspondence on first_slice, copy_service, word_count", _examples_module_correspondence_case, lane="toolchain"),
        Case("Q25at qualify_frontend_correspondence end-to-end", _qualify_end_to_end_case, lane="toolchain"),
        Case("Q25at explicit-vs-inferred equivalence, 0..len, and proof erasure", _explicit_vs_inferred_and_erasure_case, lane="toolchain"),
        Case("Q25at negative refusal controls and stale/tampered rejections", _negative_controls_case, lane="toolchain"),
    ]
