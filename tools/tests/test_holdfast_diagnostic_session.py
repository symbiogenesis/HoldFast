# SPDX-License-Identifier: Apache-2.0
"""Behavioral and Rocq kernel-replay tests for DiagnosticSession (Q25au)."""

from __future__ import annotations

import hashlib
import json
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from threading import Event
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import diagnostic_session, elaborate, parser, playground, rocq_cache
from toolchain.cli import holdfast_parser
from toolchain.diagnostic_session import (
    DiagnosticSession,
    SearchBudget,
    SessionResult,
)
from toolchain.playground_worker import handle_compiler_request

INDEPENDENT_CASES = True
_ROOT = TOOLS.parent


def _operation_spans() -> None:
    parsed = {"kind": "propagate", "span": [0, 7], "value": {
        "kind": "call", "span": [0, 6], "argument": {"kind": "name", "span": [2, 5]},
    }}
    ensure(diagnostic_session._find_operation_span(parsed, 3) == (0, 6), "expected the smallest enclosing operation")
    ensure(diagnostic_session._find_operation_span(parsed, 3, "loan at '?'") == (0, 7),
           "propagation lost priority over the nested call")
    ensure(diagnostic_session._find_operation_span(parsed["value"], 3, "loan at '?'") == (2, 5),
           "missing propagation did not fall back to the smallest enclosing span")
    ensure(diagnostic_session._find_operation_span(parsed, 8) == (8, 8), "uncovered offset acquired a span")


def _typed_holes_and_discharge() -> None:
    source_with_holes = (
        b"module OpenHoles;\n"
        b"public lemma Bound(Nat n)\n"
        b"    requires n == 4\n"
        b"    ensures n == 4\n"
        b"    proof {\n"
        b"        assert n == 4 by ?bound;\n"
        b"    }\n"
        b"public definition (Nat, bool) Pair() => (?item, ?item);\n"
    )
    session = DiagnosticSession()
    gen1 = session.update_document(source_with_holes)
    ensure(gen1 == 1, f"expected initial generation 1, got {gen1}")
    res1 = session.check_current(_ROOT, replay_rocq=True)
    ensure(res1.status == "unresolved", f"expected unresolved status for holes, got {res1.status}")
    ensure(not res1.certificates, "open holes must not emit certificates")
    ensure(
        [(g.kind, g.line, g.column, g.proposition, g.status) for g in res1.goals]
        == [
            ("hole", 6, 26, "Eq(Nat, n, 4)", "unresolved"),
            ("hole", 8, 42, "Nat", "unresolved"),
            ("hole", 8, 49, "bool", "unresolved"),
        ],
        f"unexpected hole goal records: {res1.goals}",
    )
    ensure(
        "n: Nat" in res1.goals[0].local_facts and any("Eq(Nat, n, 4)" in f for f in res1.goals[0].local_facts),
        f"hole local hypotheses lost: {res1.goals[0].local_facts}",
    )
    for g in res1.goals:
        ensure(
            source_with_holes[g.span[0] : g.span[1]].startswith(b"?"),
            f"hole span {g.span} did not point to hole token: {source_with_holes[g.span[0] : g.span[1]]!r}",
        )

    repaired_source = source_with_holes.replace(b" by ?bound", b"").replace(b"(?item, ?item)", b"(4, true)")
    gen2 = session.update_document(repaired_source)
    ensure(gen2 == 2, f"expected generation 2 after repair edit, got {gen2}")
    res2 = session.check_current(_ROOT, replay_rocq=True)
    ensure(res2.status == "discharged", f"expected discharged after repair, got {res2}")
    ensure(res2.generation == 2, f"expected generation 2 on result, got {res2.generation}")
    ensure(bool(res2.certificates), "repaired module did not emit certificates")
    ensure(
        all(g.status == "discharged" for g in res2.goals),
        f"expected all repaired goals discharged: {res2.goals}",
    )


def _loan_conflict_diagnostics() -> None:
    # 1. Copy-guard loan conflict: live readonly slice on dst conflicts with CopyPrefix update.
    copy_guard_src = b"""module CopyGuardConflict;
public byte CopyWithLiveLoan(ref Span<byte> dst, in Span<byte> src)
    requires dst.CanRead && dst.CanWrite && src.CanRead
    requires dst.Length >= 8usize && src.Length >= 8usize
    requires dst.Disjoint(src)
{
    let prefix = dst.Slice(0usize, 4usize).ReadOnly();
    dst.CopyPrefix(src.Slice(0usize, 4usize), 4usize);
    return prefix[0usize];
}
"""
    # 2. Cleanup conflict: '?' early exit before 'out' PreparationClosed token is initialized.
    cleanup_src = b"""module CleanupConflict;
public union PrepStatus { PreparationOpen; PreparationClosed; }
public Result<Unit, bool> FailCleanup(Result<Unit, bool> step, out PrepStatus token)
{
    step?;
    token = PreparationClosed;
    return Ok(());
}
"""
    # 3. Post-match loan conflict: Ready view retained after match while parent field is mutated.
    post_match_src = b"""module PostMatchConflict;
public record Words(u32 Low, u32 High);
public union State<T> {
    Ready(T item);
    Closed;
}
public u32 MutateAfterMatch(ref Words w, bool ok)
    ~> writes(w)
{
    let low = in w.Low;
    let outcome = if (ok) Ready(low) else Closed;
    match (outcome) {
        Ready(v) => {
            w.Low = 9u32;
            return v;
        },
        Closed => {
            return 0u32;
        },
    }
}
"""
    session = DiagnosticSession()

    session.update_document(copy_guard_src)
    copy_res = session.check_current(_ROOT, replay_rocq=False)
    ensure(copy_res.status == "refused", f"expected refused for copy-guard conflict: {copy_res}")
    ensure(len(copy_res.goals) == 1, f"expected 1 copy-guard goal, got {copy_res.goals}")
    cg = copy_res.goals[0]
    ensure(cg.kind == "loan-conflict" and cg.status == "refused", f"wrong copy-guard goal: {cg}")
    ensure(len(cg.conflict_spans) >= 2, f"expected >=2 conflicting spans for copy-guard, got {cg.conflict_spans}")
    ensure(
        any("obligation" in fact or "restore" in fact for fact in cg.local_facts),
        f"missing copy-guard exit/restoration obligation: {cg.local_facts}",
    )

    session.update_document(cleanup_src)
    cleanup_res = session.check_current(_ROOT, replay_rocq=False)
    ensure(cleanup_res.status == "refused", f"expected refused for cleanup conflict: {cleanup_res}")
    cl = cleanup_res.goals[0]
    ensure(cl.kind == "loan-conflict" and cl.status == "refused", f"wrong cleanup goal: {cl}")
    ensure(len(cl.conflict_spans) >= 2, f"expected >=2 conflicting spans for cleanup, got {cl.conflict_spans}")
    ensure(
        any("token" in fact and "exit obligation" in fact for fact in cl.local_facts),
        f"missing cleanup out-param exit obligation: {cl.local_facts}",
    )

    session.update_document(post_match_src)
    pm_res = session.check_current(_ROOT, replay_rocq=False)
    ensure(pm_res.status == "refused", f"expected refused for post-match conflict: {pm_res}")
    pm = pm_res.goals[0]
    ensure(pm.kind == "loan-conflict" and pm.status == "refused", f"wrong post-match goal: {pm}")
    ensure(
        len(pm.conflict_spans) >= 3,
        f"expected origin, conflict, and live-use spans for post-match conflict, got {pm.conflict_spans}",
    )
    ensure(
        any("exit restoration" in fact for fact in pm.local_facts),
        f"missing post-match exit restoration obligation: {pm.local_facts}",
    )


def _budget_exhaustion_and_explicit_lemma() -> None:
    chain_src = b"""module SearchBudget;
public Nat BoundedChain(
    Nat n0, Nat n1, Nat n2, Nat n3,
    Fn(Nat n) -> type[Eq<bool>(n0 <= n3, true)] supplied)
{
    if (n0 <= n1) {
        if (n1 <= n2) {
            if (n2 <= n3) {
                assert n0 <= n3;
                return n0;
            } else { return n0; }
        } else { return n0; }
    } else { return n0; }
}
"""
    tight = SearchBudget(max_work=200_000, max_reductions=20_000, max_explain_steps=128, max_nat_bound_joins=0)
    session = DiagnosticSession(budget=tight)
    session.update_document(chain_src, budget=tight)
    exhausted = session.check_current(_ROOT, replay_rocq=True)
    ensure(
        exhausted.status == "pending-budget-exhausted",
        f"expected pending-budget-exhausted, got {exhausted}",
    )
    ensure(not exhausted.certificates, "exhausted search must never cache a certificate")
    ensure(len(exhausted.goals) == 1, f"expected 1 residual goal, got {exhausted.goals}")
    residual = exhausted.goals[0]
    ensure(
        residual.kind == "assertion"
        and residual.status == "pending-budget-exhausted"
        and residual.proposition == "Eq(bool, <=(n0, n3), true)"
        and residual.hit_limit is not None
        and "exhausted 0 Nat bound joins" in residual.hit_limit
        and any("branch fact <=(n2, n3)" in fact for fact in residual.local_facts),
        f"budget exhaustion lost residual proposition, branch facts, or hit limit: {residual}",
    )

    # Supplying sufficient budget discharges and replays cleanly in Rocq.
    sufficient = SearchBudget(max_work=200_000, max_reductions=20_000, max_explain_steps=128, max_nat_bound_joins=256)
    session.update_document(chain_src, budget=sufficient)
    auto_ok = session.check_current(_ROOT, replay_rocq=True)
    ensure(auto_ok.status == "discharged" and len(auto_ok.certificates) == 1, f"sufficient budget failed: {auto_ok}")

    # Supplying an explicit lemma under the exact same tight budget discharges and replays cleanly.
    explicit_src = chain_src.replace(b"assert n0 <= n3;", b"assert n0 <= n3 by supplied(n3);")
    session.update_document(explicit_src, budget=tight)
    explicit_ok = session.check_current(_ROOT, replay_rocq=True)
    ensure(
        explicit_ok.status == "discharged" and len(explicit_ok.certificates) == 1,
        f"explicit lemma under tight budget failed: {explicit_ok}",
    )
    replayed_ok, replay_msg = session.replay_saved_certificate(explicit_ok.certificates[0], explicit_src)
    ensure(replayed_ok, f"explicit lemma Rocq kernel replay failed: {replay_msg}")


def _search_off_certificate_replay() -> None:
    source = b"""module ReplayOnly;
public Nat Joined(Nat n, Nat m, Nat k) {
    if (n < m) {
        if (k < m) {
            return n;
        } else {
            assert n < k;
            return n;
        }
    } else {
        return n;
    }
}
"""
    session = DiagnosticSession()
    session.update_document(source)
    checked = session.check_current(_ROOT, replay_rocq=True)
    ensure(checked.status == "discharged" and len(checked.certificates) == 1, f"expected 1 cert: {checked}")
    ensure(checked.rediscovered_count == 1 and checked.replayed_count == 0, f"unexpected counts: {checked}")
    cert = checked.certificates[0]

    # Prove replay_saved_certificate never invokes elaboration/proof search.
    with patch.object(elaborate, "elaborate", side_effect=AssertionError("proof search ran during replay")):
        ok, msg = session.replay_saved_certificate(cert, source)
    ensure(ok, f"search-off replay failed: {msg}")
    ensure(
        session.replayed_count == 1 and session.rediscovered_count == 1,
        f"replay vs rediscovery counts not separated: replayed={session.replayed_count}, "
        f"rediscovered={session.rediscovered_count}",
    )


def _guard_edit_and_lemma_repair() -> None:
    source = (_ROOT / "examples" / "proof_repair.hf").read_bytes()
    guard = b"if (enabled && Flip(Flip(flag)) == flag)"
    assertion = b"assert Flip(Flip(flag)) == flag;"
    ensure(source.count(guard) == source.count(assertion) == 1, "proof-repair edit sites changed")
    edited = source.replace(guard, b"if (enabled)")
    repaired = edited.replace(assertion, b"assert Flip(Flip(flag)) == flag by DoubleNegation(flag);")

    session = DiagnosticSession()
    session.update_document(source)
    baseline = session.check_current(_ROOT, replay_rocq=True)
    ensure(baseline.status == "discharged", f"original guard failed: {baseline}")
    original_goal = next(goal for goal in baseline.goals if goal.kind == "assertion")
    original_proof = next(cert for cert in baseline.certificates if cert.goal_id == original_goal.goal_id)

    session.update_document(edited)
    pending = session.check_current(_ROOT, replay_rocq=True)
    ensure(pending.status == "unresolved" and len(pending.goals) == 1 and not pending.certificates,
           f"guard edit failed before reaching the unresolved assertion: {pending}")
    goal = pending.goals[0]
    ensure(goal.kind == "assertion" and (goal.line, goal.column) == (original_goal.line, original_goal.column)
           and "branch fact enabled" in goal.local_facts
           and "branch fact enabled && Flip(Flip(flag)) == flag" in original_goal.local_facts,
           f"the unchanged assertion did not report the edited guard: {goal}")
    stale_ok, stale_reason = session.replay_saved_certificate(original_proof, edited)
    ensure(not stale_ok and "stale-withdrawn" in stale_reason, f"old guard evidence was accepted: {stale_reason}")

    session.update_document(repaired)
    fixed = session.check_current(_ROOT, replay_rocq=True)
    ensure(fixed.status == "discharged", f"the explicit lemma failed: {fixed}")
    fixed_goal = next(goal for goal in fixed.goals if goal.kind == "assertion")
    fixed_proof = next(cert for cert in fixed.certificates if cert.goal_id == fixed_goal.goal_id)
    with patch.object(elaborate, "elaborate", side_effect=AssertionError("proof search ran during replay")):
        replayed, reason = session.replay_saved_certificate(fixed_proof, repaired)
    ensure(replayed, f"repaired assertion failed search-off Rocq replay: {reason}")


def _invalidation_and_force_replay_raw() -> None:
    # Part A: premise edit with identical assertion text.
    source = b"""module PremiseInvalidation;
public Nat Joined(Nat n, Nat m, Nat k) {
    if (n < m) {
        if (k < m) {
            return n;
        } else {
            assert n < k;
            return n;
        }
    } else {
        return n;
    }
}
"""
    session = DiagnosticSession()
    session.update_document(source)
    checked = session.check_current(_ROOT, replay_rocq=True)
    ensure(checked.status == "discharged" and len(checked.certificates) == 1, f"baseline failed: {checked}")
    saved_cert = checked.certificates[0]

    mutated = source.replace(b"if (k < m)", b"if (m < k)")
    session.update_document(mutated)
    ensure(session.status == "stale-withdrawn", f"expected immediate stale-withdrawn status, got {session.status}")
    ensure(
        all(g.status == "stale-withdrawn" for g in session.goals)
        and all(c.status == "stale-withdrawn" for c in session.certificates),
        "retained goals or certificates were not immediately withdrawn on premise edit",
    )
    ok_mut, msg_mut = session.replay_saved_certificate(saved_cert, mutated)
    ensure(not ok_mut and "stale-withdrawn" in msg_mut, f"mutated source replayed stale cert: {ok_mut} {msg_mut}")

    # The Rocq kernel must reject applying the old certificate to the mutated branch proposition.
    mutated_prop = "forall n m k, Corelib.Init.Peano.lt n m -> ~ Corelib.Init.Peano.lt m k -> Corelib.Init.Peano.lt n k"
    raw_ok, raw_msg = session.force_replay_raw(
        saved_cert,
        "forall n m k, Nat.ltb n m = true -> Nat.ltb m k = false -> Nat.ltb n k = true",
    )
    ensure(not raw_ok and "expected to have type" in raw_msg, f"Rocq accepted old cert on mutated prop: {raw_msg}")
    _ = mutated_prop

    # Part B: imported dependency edit with identical client source bytes.
    dep_v1 = b"module Dep;\npublic definition Nat Bound() => 4;\n"
    dep_v2 = b"module Dep;\npublic definition Nat Bound() => 6;\n"
    client = b"""module Client;
import Dep;
public Nat BoundCheck(Nat n)
    requires n <= Dep.Bound()
{
    assert n <= 5;
    return n;
}
"""
    dep_session = DiagnosticSession()
    dep_session.update_document(client, dependencies={"Dep": dep_v1})
    dep_ok = dep_session.check_current(_ROOT, replay_rocq=True)
    ensure(dep_ok.status == "discharged" and len(dep_ok.certificates) == 1, f"dep baseline failed: {dep_ok}")
    dep_cert = dep_ok.certificates[0]

    dep_session.update_document(client, dependencies={"Dep": dep_v2})
    ensure(dep_session.status == "stale-withdrawn", "dependency edit did not immediately withdraw verdict")
    ensure(
        all(c.status == "stale-withdrawn" for c in dep_session.certificates),
        "dependency edit left retained certificate non-stale",
    )
    ok_dep, msg_dep = dep_session.replay_saved_certificate(dep_cert, client, dependencies={"Dep": dep_v2})
    ensure(not ok_dep and "stale-withdrawn" in msg_dep, f"dependency edit accepted stale cert: {msg_dep}")
    dep_after = dep_session.check_current(_ROOT, replay_rocq=True)
    ensure(dep_after.status == "unresolved", f"expected unresolved after weakening dependency, got {dep_after}")


def _out_of_order_late_reply_dropped() -> None:
    good_source = b"""module LateReply;
public Nat Joined(Nat n, Nat m, Nat k) {
    if (n < m) {
        if (k < m) {
            return n;
        } else {
            assert n < k;
            return n;
        }
    } else {
        return n;
    }
}
"""
    bad_source = good_source.replace(b"if (k < m)", b"if (m < k)")
    session = DiagnosticSession()
    session.update_document(good_source)
    gen1_result = session.check_current(_ROOT, replay_rocq=True)
    ensure(gen1_result.generation == 1 and gen1_result.status == "discharged", f"unexpected gen1: {gen1_result}")

    session.update_document(bad_source)
    gen2_result = session.check_current(_ROOT, replay_rocq=True)
    ensure(gen2_result.generation == 2 and gen2_result.status == "unresolved", f"unexpected gen2: {gen2_result}")

    # Drop late gen1 replies once gen2 is active to avoid reviving stale evidence.
    accepted = session.submit_worker_result(gen1_result)
    ensure(not accepted, "late previous-generation result was accepted")
    ensure(session.dropped_stale_replies == 1, f"expected dropped_stale_replies == 1, got {session.dropped_stale_replies}")
    ensure(
        session.generation == 2
        and session.status == "unresolved"
        and not session.certificates
        and all(g.status == "unresolved" for g in session.goals),
        f"late reply corrupted current session state: {session.status}, {session.goals}",
    )

    # Same generation with mismatched closure digest must also be dropped.
    mismatched_closure = SessionResult(
        generation=2,
        status="discharged",
        closure_sha256="0" * 64,
        goals=gen1_result.goals,
        diagnostics=(),
        certificates=gen1_result.certificates,
    )
    ensure(not session.submit_worker_result(mismatched_closure), "mismatched closure reply was accepted")
    ensure(session.dropped_stale_replies == 2, f"expected dropped_stale_replies == 2, got {session.dropped_stale_replies}")

    entered_replay = Event()
    finish_replay = Event()
    audit = diagnostic_session._run_rocq_audit

    def audit_after_edit(
        gallina: str, module_name: str, targets: Sequence[str], *, check_kernel: bool
    ) -> dict[str, str]:
        entered_replay.set()
        ensure(finish_replay.wait(timeout=30), "the edit did not release the in-flight audit")
        return audit(gallina, module_name, targets, check_kernel=check_kernel)

    session.update_document(good_source)
    with patch.object(diagnostic_session, "_run_rocq_audit", side_effect=audit_after_edit), ThreadPoolExecutor() as pool:
        in_flight = pool.submit(session.check_current, _ROOT, replay_rocq=True)
        try:
            ensure(entered_replay.wait(timeout=30), "the first-generation audit never started")
            current_generation = session.update_document(bad_source)
            current = session.check_current(_ROOT, replay_rocq=True)
            ensure(current.status == "unresolved" and not current.certificates, f"unexpected edit result: {current}")
        finally:
            finish_replay.set()
        after_replay = in_flight.result(timeout=30)

    ensure(
        after_replay.generation == current_generation
        and after_replay.status == "unresolved"
        and after_replay.goals == current.goals
        and not after_replay.certificates
        and after_replay.rediscovered_count == current.rediscovered_count
        and session.status == "unresolved"
        and not session.certificates
        and session.dropped_stale_replies == 3,
        f"in-flight audit changed the current verdict to {after_replay.status} "
        f"with {len(after_replay.certificates)} certificates",
    )


def _private_provider_refactor_opaque_replay() -> None:
    baseline_provider = b"""module Provider;
private definition Nat Chosen() => 3;
public Nat Capacity() ensures result >= 1 { return Chosen(); }
"""
    candidate_provider = b"""module Provider;
private record Limit(Nat Available);
private definition Nat Chosen() => Limit(4).Available;
public Nat Capacity() ensures result >= 1 { return Chosen(); }
"""
    client_source = b"""module Client;
import Provider;
public lemma PublishedLowerBound()
    ensures (Provider.Capacity() >= 1) == true
    proof { assert (Provider.Capacity() >= 1) == true; }
public Nat CheckInline()
{
    assert (Provider.Capacity() >= 1) == true;
    return 1;
}
"""
    session = DiagnosticSession()
    report = session.evaluate_private_refactor(_ROOT, baseline_provider, candidate_provider, client_source)
    ensure(report["rocqchk_verified"] is True, f"opaque refactor failed rocqchk: {report}")
    ensure(report["replayed_count"] == 2 and report["rediscovered_count"] == 0, f"expected 0 rediscovery: {report}")
    ensure(report["refused_count"] == 0, f"unexpected refused goals: {report}")
    opaque_syms = report["opaque_provider_symbols"]
    ensure(
        isinstance(opaque_syms, list) and any(str(s).endswith("_Capacity") for s in opaque_syms),
        f"provider Capacity was not marked Opaque: {report}",
    )

    # Contract strengthening selects a different proof witness.
    trans_base = b"""module Provider;
public Nat Capacity()
    ensures result >= 1
{ return 3; }
"""
    trans_cand = b"""module Provider;
public Nat Capacity()
    ensures result >= 2
    ensures result >= 1
{ return 3; }
"""
    trans_client = b"""module Client;
import Provider;
public Nat CheckCapacity()
{
    assert (Provider.Capacity() >= 1) == true;
    return 1;
}
"""
    with patch.object(rocq_cache, "use_cached_prelude", wraps=rocq_cache.use_cached_prelude) as prepare:
        trans_report = session.evaluate_private_refactor(_ROOT, trans_base, trans_cand, trans_client)
    ensure(prepare.call_count == 1, "the changed goal should only prepare the rediscovered proof for Rocq")
    ensure(trans_report["rocqchk_verified"] is True, f"rediscovery refactor failed rocqchk: {trans_report}")
    ensure(
        trans_report["rediscovered_count"] == 1 and trans_report["replayed_count"] == 0,
        f"expected proof rediscovery when contract witness shifted: {trans_report}",
    )


def _release_fixture_loan_diagnostics() -> None:
    report = diagnostic_session._qualify_release_fixture(_ROOT, replay_rocq=False)
    ensure(
        report["fixture"] == "examples/first_slice.hf"
        and cast("int", report["baseline_goals"]) >= 1
        and cast("int", report["baseline_certificates"]) >= 1
        and cast("int", report["copy_guard_conflict_spans"]) >= 2
        and cast("int", report["live_slice_conflict_spans"]) >= 3
        and cast("int", report["cleanup_conflict_spans"]) >= 2
        and cast("int", report["post_match_conflict_spans"]) >= 3,
        f"release fixture diagnostic summary failed: {report}",
    )


def _qualify_diagnostic_session_gate() -> None:
    report = diagnostic_session.qualify_diagnostic_session(_ROOT, replay_rocq=True)
    ensure(report.get("qualified") is True, f"qualify_diagnostic_session did not qualify: {report}")
    release = cast("dict[str, object]", report["release_fixture"])
    replay = cast("dict[str, object]", report["rocq_replay_and_opaque_refactor"])
    invalidation = cast("dict[str, object]", report["invalidation_and_late_reply"])
    ensure(
        release["baseline_replayed"] is True
        and replay["rocq_replayed"] is True
        and replay["search_off_replay"] is True
        and replay["raw_mutated_proposition_rejected"] is True
        and invalidation["stale_withdrawn_on_edit"] is True
        and cast("int", invalidation["dropped_stale_replies"]) >= 1,
        f"incomplete qualification report: {report}",
    )


def _extension_diagnostic_evidence() -> None:
    with redirect_stdout(output := StringIO()):
        code = holdfast_parser.main(["diagnose-session", "--qualify-extensions", "--no-replay"])
    report = json.loads(output.getvalue())
    ensure(code == 1 and report["accepted"] is False and not report["kernel_replayed"] and not report["qualified"],
           f"search-only diagnostics claimed proof qualification: {report}")
    neighbors = cast("dict[str, dict[str, object]]", report["cases"])
    ensure(neighbors["unsupported_handler"]["reason"] != neighbors["synchronous_handler"]["reason"]
           and neighbors["synchronous_handler"]["closure_sha256"] != neighbors["unsupported_handler"]["closure_sha256"],
           "the same handler lost its selected profile or unsupported status")
    ensure(neighbors["refuted_value"]["trace"] == ["9", "8"] and neighbors["open_value"]["trace"] == [],
           "an open contract acquired a concrete refutation")


def _playground_loan_conflict_and_stale_hash() -> None:
    copy_guard_src = (
        "module PlaygroundLoan;\n"
        "public byte CopyWithLiveLoan(ref Span<byte> dst, in Span<byte> src)\n"
        "    requires dst.CanRead && dst.CanWrite && src.CanRead\n"
        "    requires dst.Length >= 8 && src.Length >= 8\n"
        "    requires dst.Disjoint(src)\n"
        "{\n"
        "    let prefix = dst.Slice(0usize, 4usize).ReadOnly();\n"
        "    dst.CopyPrefix(src.Slice(0usize, 4usize), 4usize);\n"
        "    return prefix[0usize];\n"
        "}\n"
    )
    cleanup_src = (
        "module PlaygroundCleanup;\n"
        "public union PrepStatus { PreparationOpen; PreparationClosed; }\n"
        "public Result<Unit, bool> FailCleanup(Result<Unit, bool> step, out PrepStatus token)\n"
        "{\n"
        "    step?;\n"
        "    token = PreparationClosed;\n"
        "    return Ok(());\n"
        "}\n"
    )
    post_match_src = (
        "module PlaygroundPostMatch;\n"
        "public record Words(u32 Low, u32 High);\n"
        "public union State<T> {\n"
        "    Ready(T item);\n"
        "    Closed;\n"
        "}\n"
        "public u32 MutateAfterMatch(ref Words w, bool ok)\n"
        "    ~> writes(w)\n"
        "{\n"
        "    let low = in w.Low;\n"
        "    let outcome = if (ok) Ready(low) else Closed;\n"
        "    match (outcome) {\n"
        "        Ready(v) => {\n"
        "            w.Low = 9u32;\n"
        "            return v;\n"
        "        },\n"
        "        Closed => {\n"
        "            return 0u32;\n"
        "        },\n"
        "    }\n"
        "}\n"
    )
    with parser.cached_build(_ROOT) as built:
        for src_text, expected_ob in (
            (copy_guard_src, "restore borrowed view"),
            (cleanup_src, "initialize 'out' parameter 'token'"),
            (post_match_src, "restore loan 'low'"),
        ):
            digest = hashlib.sha256(src_text.encode("utf-8")).hexdigest()
            request: dict[str, object] = {"action": "compile", "source": src_text}
            with patch.object(parser, "parse_source", wraps=parser.parse_source) as parse:
                reply = handle_compiler_request(request, mathematical_parser=built.executable)
            ensure(parse.call_count == 1 and parse.call_args.args[1] == src_text.encode(),
                   "loan diagnostics should use the original compilation's syntax")
            ensure(
                reply["ok"] is False
                and reply["sourceHash"] == digest
                and reply["editorServices"] is False
                and "loanConflict" in reply,
                f"playground_worker omitted loanConflict on loan/cleanup refusal: {reply}",
            )
            playground._validate_result(reply, request, digest)
            loan_conflict = cast("dict[str, object]", reply["loanConflict"])
            spans = cast("list[list[int]]", loan_conflict["conflictSpans"])
            obligations = cast("list[str]", loan_conflict["exitObligations"])
            ensure(
                len(spans) >= 2 and any(expected_ob in ob for ob in obligations),
                f"unexpected loanConflict metadata: {loan_conflict}",
            )

            # Backwards compatibility: omitting loanConflict from refusal remains valid.
            without_loan = {k: v for k, v in reply.items() if k != "loanConflict"}
            playground._validate_result(without_loan, request, digest)

            # Stale sourceHash must fail validation.
            with raises(ValueError, msg="stale sourceHash accepted by _validate_result"):
                playground._validate_result({**reply, "sourceHash": "0" * 64}, request, digest)

            # Malformed loanConflict payloads must fail validation.
            for bad_conflict in (
                {"conflictSpans": [], "exitObligations": []},
                {"conflictSpans": [[-1, 1]], "exitObligations": obligations},
                {"conflictSpans": [[0, len(src_text.encode("utf-8")) + 1]], "exitObligations": obligations},
                {"conflictSpans": spans, "exitObligations": [""]},
                {"conflictSpans": spans * 40, "exitObligations": obligations},
                {"conflictSpans": spans, "exitObligations": obligations, "extra": True},
            ):
                with raises(ValueError, msg=f"malformed loanConflict accepted: {bad_conflict}"):
                    playground._validate_result({**reply, "loanConflict": bad_conflict}, request, digest)

            with raises(ValueError, msg="loanConflict accepted with editorServices=True"):
                playground._validate_result({**reply, "editorServices": True}, request, digest)

        # Verify PlaygroundServer detects changes to diagnostic_session.py in compiler_inputs.
        with playground.PlaygroundServer(0, mathematical_parser=built.executable) as server:
            diag_path = (_ROOT / "tools" / "toolchain" / "diagnostic_session.py").resolve()
            ensure(
                any(p.resolve() == diag_path for p in server.compiler_inputs),
                "diagnostic_session.py missing from PlaygroundServer.compiler_inputs",
            )
            ensure(server.compiler_is_current(), "fresh PlaygroundServer reported stale compiler")
            orig_hash = playground.file_sha256

            def fake_sha(path: Path) -> str:
                if path.resolve() == diag_path:
                    return "0" * 64
                return orig_hash(path)

            with patch.object(playground, "file_sha256", side_effect=fake_sha):
                ensure(
                    not server.compiler_is_current(),
                    "PlaygroundServer did not invalidate compiler generation when diagnostic_session.py changed",
                )


def cases() -> list[Case]:
    return [
        Case("loan-operation-span-priority-and-fallback", _operation_spans),
        Case("extension-diagnostic-evidence", _extension_diagnostic_evidence, lane="toolchain"),
        Case("typed-holes-contextual-diagnostics-and-discharge", _typed_holes_and_discharge, lane="toolchain"),
        Case("copy-guard-cleanup-and-post-match-loan-conflicts", _loan_conflict_diagnostics, lane="toolchain"),
        Case("release-fixture-copy-guard-cleanup-and-post-match-diagnostics", _release_fixture_loan_diagnostics,
             lane="toolchain"),
        Case("budget-exhaustion-residual-and-explicit-lemma-replay", _budget_exhaustion_and_explicit_lemma,
             lane="toolchain"),
        Case("search-off-saved-certificate-replay", _search_off_certificate_replay, lane="toolchain"),
        Case("guard-edit-and-explicit-lemma-repair", _guard_edit_and_lemma_repair, lane="toolchain"),
        Case("premise-and-dependency-invalidation-with-force-replay-raw", _invalidation_and_force_replay_raw,
             lane="toolchain"),
        Case("out-of-order-late-generation-reply-dropped", _out_of_order_late_reply_dropped, lane="toolchain"),
        Case("private-provider-refactor-opaque-client-replay", _private_provider_refactor_opaque_replay,
             lane="toolchain"),
        Case("qualify-diagnostic-session-q25au-release-gate", _qualify_diagnostic_session_gate, lane="toolchain"),
        Case("playground-loan-conflict-validation-and-generation-invalidation",
             _playground_loan_conflict_and_stale_hash, lane="toolchain"),
    ]
