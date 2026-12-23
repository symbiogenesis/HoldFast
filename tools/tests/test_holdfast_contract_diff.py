# SPDX-License-Identifier: Apache-2.0
"""Review the authored delta through the native parser command."""

import hashlib
import json
import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure
from tests.test_holdfast_elaboration_cli import _invoke


def _public_changes() -> None:
    original = b"""module Review;
import Base as B;
public Nat Body(Nat value) => value;
public record State(Nat Value) { public Nat Inspect() => Value; }
public Nat Check(Nat value) requires value > 0 ensures result > 0 ~> Read => value;
public union Answer { Yes; }
public definition Nat Limit() => 4;
public definition bool Gone() => true;
"""
    revised = b"""module Review;
import Base as Base;
public Nat Body(Nat value) => value + 1;
public record State(Nat Value) { public Nat Inspect() => Value + 1; }
public Nat Check(Nat value) requires value > 1 ensures result >= 0 ~> Read, Write => value;
public union Answer { Yes; No; }
public definition Nat Limit() => 8;
public definition bool Added() => true;
"""
    with tempfile.TemporaryDirectory() as temp:
        old, new = Path(temp) / "old.hf", Path(temp) / "new.hf"
        old.write_bytes(original)
        new.write_bytes(revised)
        code, out, err = _invoke(["diff-contract", str(old), str(new)])
        ensure(code == 0 and not err, f"public contract comparison refused: {err}")
        report = json.loads(out)
        ensure(report["status"] == "authored-contract-diff" and report["module"] == "Review", f"bad report: {report}")
        ensure(report["baseline_sha256"] == hashlib.sha256(original).hexdigest()
               and report["candidate_sha256"] == hashlib.sha256(revised).hexdigest(), "detached contract report")
        ensure(set(report["added"]) == {"Added"} and set(report["removed"]) == {"Gone"}, "missing declaration delta")
        changes = report["changed"]
        ensure("effect-set-changed" not in report["review_summary"]["risk_flags"]
               and report["review_summary"]["changed_effect_sets"] == [],
               "transparent definition edits reported as changes to authority")
        ensure(set(changes) == {"Check", "Answer", "Limit"} and set(changes["Check"]) == {"contracts"}
               and set(changes["Answer"]) == {"constructors"} and set(changes["Limit"]) == {"value"},
               "public contract changes lost or an ordinary implementation body leaked")
        clauses = changes["Check"]["contracts"]
        ensure([row.get("role", row["kind"]) for row in clauses["after"]] == ["requires", "ensures", "effects"]
               and len(clauses["after"][2]["values"]) == 2 and report["resolution"],
               "precondition, postcondition, authority or import delta missing")
        old.write_bytes(original + b"public effect Access = calls(Body);\n")
        new.write_bytes(revised + b"public effect Access = calls(Check);\n")
        code, out, err = _invoke(["diff-contract", str(old), str(new)])
        ensure(code == 0 and not err and json.loads(out)["review_summary"]["changed_effect_sets"] == ["Access"],
               f"missed changed effect set or confused it with a definition edit: {err or out}")
        old.write_bytes(original)
        new.write_bytes(b"// extra trivia\n" + original)
        code, out, err = _invoke(["diff-contract", str(old), str(new)])
        ensure(code == 0 and not err and not json.loads(out)["changed"] and not json.loads(out)["resolution"],
               "trivia changed the authored contract")
        new.write_bytes(revised.replace(b"module Review", b"module Unrelated"))
        code, out, err = _invoke(["diff-contract", str(old), str(new)])
        ensure(code == 1 and not out and "same module" in err, "accepted unrelated modules as revisions")


def _named_changes() -> None:
    before = b"""module Review;
public Nat Check(Nat x)
    requires Limit: x <= 3
    ensures Upper: result <= 3
    ensures Exact: result == x => x;
"""
    after = before.replace(b"ensures Upper: result <= 3\n    ensures Exact: result == x",
                           b"ensures Exact: result == x\n    ensures Upper: result <= 5")
    with tempfile.TemporaryDirectory() as temp:
        old, new = Path(temp) / "old.hf", Path(temp) / "new.hf"
        old.write_bytes(before)
        new.write_bytes(after)
        args = ["diff-contract", str(old), str(new)]
        code, out, err = _invoke([*args, "--semantic"])
        ensure(code == 0 and not err, err)
        report = json.loads(out)
        ensure(report["named_clauses"] == [
            {"declaration": "Check", "role": "ensures", "name": "Exact", "baseline_index": 2,
             "candidate_index": 1, "change": "moved"},
            {"declaration": "Check", "role": "ensures", "name": "Upper", "baseline_index": 1,
             "candidate_index": 2, "change": "changed"},
        ], str(report))
        joint, = (row for row in report["semantic"]["clauses"] if row["index"] is None)
        ensure(joint["verdict"] == "breaking-weakening", str(joint))
        code, out, err = _invoke([*args, "--human"])
        ensure(code == 0 and "Check ensures Upper (#1 -> #2, changed)" in out, err or out)
        new.write_bytes(after.replace(b"Upper:", b"Limit:"))
        code, out, err = _invoke(args)
        ensure(code == 1 and not out and "duplicate contract clause name" in err, err or out)


def _structural_risks() -> None:
    original = b"""module Review;
public Nat Check(Nat x)
    ensures result > 0 && (result >= x && result <= x + 1)
    ensures result != 3
    ~> none, !calls(Emit), !calls(Log) => x;
"""
    revised = b"""module Review;
public Nat Check(Nat x)
    requires x > 0
    ensures result >= x && result > 0
    ~> none, !calls(Log) => x;
"""
    with tempfile.TemporaryDirectory() as temp:
        old, new = Path(temp) / "old.hf", Path(temp) / "new.hf"
        old.write_bytes(original)
        new.write_bytes(revised)
        code, out, err = _invoke(["diff-contract", str(old), str(new)])
        ensure(code == 0 and not err, err)
        summary = json.loads(out)["review_summary"]
        risks = {"requires-added", "ensures-removed", "ensures-conjunct-removed", "prohibition-removed"}
        ensure(risks <= set(summary["risk_flags"]), f"missed structural losses: {summary}")
        ensure(summary["compatibility_verdict"] == "unverified-syntax-diff", "syntax granted compatibility")
        new.write_bytes(original.replace(b"result >= x && result <= x + 1", b"result <= x + 1 && result >= x")
                        .replace(b"!calls(Emit), !calls(Log)", b"!calls(Log), !calls(Emit)"))
        code, out, err = _invoke(["diff-contract", str(old), str(new)])
        ensure(code == 0 and not err and not risks.intersection(json.loads(out)["review_summary"]["risk_flags"]),
               f"reordering reported as loss: {err or out}")


def _directional_replay() -> None:
    baseline = b"""module Law;
private Nat Log(Nat x) => x;
public Nat F(Nat x) requires x >= 1 ensures result >= 1 ~> none => x;
public Nat G(Nat x) requires x > 1 ensures result > 0 ~> calls(Log) => x;
public Nat H(Nat x) requires x > 0 ensures result > 0 ensures result >= x => x;
public Nat R(ref Nat n) restores final(n) > old(n) => n;
public Nat B(ref Nat n) ~> writes(n) => n;
public Nat Delta(Nat x) requires x == 2 => x;
public Nat Unknown(Nat x) ensures result == x * x => x;
public u8 Word(u8 x) requires x <= 255u8 => x;
public Nat Extra(Nat x) => x;
"""
    candidate = b"""module Law;
private Nat Log(Nat x) => x;
public Nat F(Nat x) requires x >= 2 ensures result >= 0 ~> calls(Log) => x;
public Nat G(Nat x) requires x > 0 ensures result >= 2 ~> none => x;
public Nat H(Nat x) requires x >= 1 ensures result >= x ensures result > 0 => x;
public Nat R(ref Nat n) restores final(n) >= old(n) => n;
public Nat B(ref Nat n) ~> reads(n) => n;
public Nat Delta(Nat x) requires x == 3 => x;
public Nat Unknown(Nat x) ensures result == x => x;
public u8 Word(u8 x) requires x >= 0u8 => x;
public Nat Extra(Nat x) requires x > 0 ensures result > 0 => x;
"""
    with tempfile.TemporaryDirectory() as temp:
        old, new = Path(temp) / "old.hf", Path(temp) / "new.hf"
        old.write_bytes(baseline)
        new.write_bytes(candidate)
        args = ["diff-contract", "--semantic", str(old), str(new)]
        code, out, err = _invoke(args)
        ensure(code == 0 and not err, f"semantic diff failed: {err}")
        semantic = json.loads(out)["semantic"]
        rows = {(r["declaration"], r["role"]): r for r in semantic["clauses"] if r["index"] is None}
        expected = {
            ("F", "requires"): "breaking-strengthening", ("F", "ensures"): "breaking-weakening",
            ("F", "effects"): "breaking-weakening", ("R", "restores"): "breaking-weakening",
            ("G", "requires"): "compatible-refinement", ("G", "ensures"): "compatible-refinement",
            ("G", "effects"): "compatible-refinement", ("B", "effects"): "compatible-refinement",
            ("H", "requires"): "equivalent", ("H", "ensures"): "equivalent", ("Word", "requires"): "equivalent",
            ("Delta", "requires"): "incomparable/unknown", ("Unknown", "ensures"): "incomparable/unknown",
            ("Extra", "requires"): "breaking-strengthening", ("Extra", "ensures"): "compatible-refinement",
        }
        ensure({key: row["verdict"] for key, row in rows.items()} == expected, f"wrong verdicts: {rows}")
        ensure(semantic["theorems"] == 32 and semantic["rocqchk"] == "passed" and semantic["unit_sha256"],
               f"missing clause replay: {semantic}")
        ensure(rows["F", "requires"]["old_implies_new"]["witness"] == {"x": 1}
               and rows["Delta", "requires"]["new_implies_old"]["witness"] == {"x": 3},
               "lost distinguishing arguments")
        code, out, err = _invoke([*args, "--human"])
        ensure(code == 0 and "F requires  breaking-strengthening" in out and "Unknown ensures  incomparable/unknown" in out,
               f"missing directional review: {err or out}")
        with patch("toolchain.rocq_cache.replay_gallina", side_effect=AssertionError("kernel refusal")):
            code, out, err = _invoke(args)
            ensure(code == 1 and not out and "kernel refusal" in err, "published an unchecked verdict")


def _scoped_effects() -> None:
    baseline = b"""module Effects;
private Nat Log(Nat x) => x;
private Nat Send(Nat x) => x;
private effect Allowed = calls(Log);
public Nat Invoke(Nat x) ~> Allowed => x;
public Nat Guard(Nat x) ~> none, !calls(Send), !calls(Log) => x;
private record Counter(Nat Value) ~> reads(this) {
    public Nat Fetch() ensures result > 0 => Value;
}
"""
    candidate = (baseline.replace(b"calls(Log);", b"calls(Log, Send);")
                 .replace(b", !calls(Send)", b"").replace(b"~> reads(this)", b"~> writes(this)")
                 .replace(b"ensures result > 0", b""))
    with tempfile.TemporaryDirectory() as temp:
        old, new = Path(temp) / "old.hf", Path(temp) / "new.hf"
        old.write_bytes(baseline)
        new.write_bytes(candidate)
        code, out, err = _invoke(["diff-contract", "--semantic", str(old), str(new)])
        ensure(code == 0 and not err, err)
        report = json.loads(out)
        rows = report["semantic"]["clauses"]
        expected = {("Counter.Fetch", "effects"), ("Counter.Fetch", "ensures"),
                    ("Invoke", "effects"), ("Guard", "effects")}
        ensure({(r["declaration"], r["role"]) for r in rows} == expected
               and all(r["verdict"] == "breaking-weakening" for r in rows),
               f"missed widening of an alias, policy or inherited bound: {rows}")
        new.write_bytes(candidate.replace(b"module Effects;", b"module Effects; import Unknown as U;"))
        code, out, err = _invoke(["diff-contract", "--semantic", str(old), str(new)])
        ensure(code == 0 and not err and all(r["verdict"] == "incomparable/unknown"
                                             for r in json.loads(out)["semantic"]["clauses"]),
               "semantic replay ignored a resolution change")


def cases() -> list[Case]:
    return [
        Case("diff authored public contracts and authority without granting compatibility", _public_changes, lane="toolchain"),
        Case("follow named clauses across reordering and weakening", _named_changes, lane="toolchain"),
        Case("detect structural contract losses among surviving clauses", _structural_risks, lane="toolchain"),
        Case("replay directional public contract deltas and separating valuations", _directional_replay, lane="toolchain"),
        Case("replay inherited bounds, named effects and prohibition changes", _scoped_effects, lane="toolchain"),
    ]
