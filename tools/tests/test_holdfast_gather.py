# SPDX-License-Identifier: Apache-2.0
"""Check [vector selection](../../examples/math-packages/selection/v1/Selection.hf) at arbitrary lengths."""

import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_packages import _write
from toolchain import assurance_presets, elaborate, packages, parser, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError

SELECTION = TOOLS.parent / "examples/math-packages/selection"


def _gather() -> None:
    source = (SELECTION / "v1/Selection.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        def check(program: bytes) -> str:
            return elaborate.elaborate(program, parser.parse_source(compiled, program, surface=True)).gallina

        gallina = check(source)
        for before, after, reason in (
            (b"Pair(FZero<0>(), FZero<0>())", b"Pair(FSucc(FZero<0>()), FZero<1>())", "dependent indices"),
            (b"Vec<byte, 2> ReversePair", b"Vec<byte, 1> ReversePair", "dependent indices"),
            (b"Pair(FSucc(FZero<0>()), FZero<1>())", b"Pair(FZero<1>(), FSucc(FZero<0>()))", "assertion could not"),
        ):
            ensure(before in source, f"missing gather mutation: {before!r}")
            with raises(HoldFastError) as failure:
                check(source.replace(before, after))
            error = failure.exception
            ensure(error.kind == "type" and reason in error.message and error.line > 0, str(error))

    exports = solver_ledger.math_exports(gallina)
    [tabulate] = [name for name in exports if name.endswith("_Tabulate")]
    [gather] = [name for name in exports if name.endswith("_Gather")]
    [reverse] = [name for name in exports if name.endswith("_ReversePair")]
    [twice] = [name for name in exports if name.endswith("_ReverseTwice_ensures_1")]
    module = elaborate.gallina_module_name("Math.Selection")
    proof = f"""Import {module}.
Lemma tabulate_at (A : Type) (m : nat) (i : holdfast_Fin m) :
  forall read, holdfast_At A m ({tabulate} A m read) i = read i.
Proof.
  induction i as [k | k j IH]; intro read.
  - reflexivity.
  - exact (IH (fun x => read (holdfast_FSucc k x))).
Qed.

Theorem gather_at (A : Type) (n m : nat) (xs : holdfast_Vec A n)
    (indices : holdfast_Vec (holdfast_Fin n) m) (i : holdfast_Fin m) :
  holdfast_At A m ({gather} A n m xs indices) i =
  holdfast_At A n xs (holdfast_At (holdfast_Fin n) m indices i).
Proof. apply tabulate_at. Qed.

Theorem reverse_involution (xs : holdfast_Vec (holdfast_int O) 2) :
  {reverse} ({reverse} xs) = xs.
Proof. destruct xs as [a [b []]]. exact ({twice} a b). Qed.
"""
    audited = [*exports, "gather_at", "reverse_involution"]
    proof += "".join(f"Print Assumptions {name}.\n" for name in audited)
    rocq_cache.replay_gallina("Gather", gallina, proof, expected_reports=len(audited), audit_module=module)


def _client() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory)
        shutil.copytree(SELECTION, workspace / "selection")
        client = _write(workspace, "broadcast", "v1", {"selection": "v1"}, "Client.Broadcast")
        (client / "module.hf").write_text("""module Client.Broadcast;

import Math.Selection;

public lemma Duplicate<T, ghost Nat n>(Vec<T, n> values, Fin<n> index)
    ensures Selection.Gather(values, Selection.Pair(index, index)) == Selection.Pair(At(values, index), At(values, index))
proof by Selection.GatherPair(values, index, index);
""", encoding="utf-8")
        lock = workspace / "broadcast.lock"
        packages.lock_package(TOOLS.parent, workspace, "broadcast", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(
            TOOLS.parent, workspace, lock, assurance_presets.parse_policy({"preset": "safe"}),
            replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], str(report.violations))
        proved = {claim.declaration for claim in report.claims if claim.establishing_outcome == "kernel-proof"}
        ensure({"GatherEmpty", "GatherPair", "RepeatValue", "ReverseTwice", "Duplicate"} <= proved, str(proved))


def cases() -> list[Case]:
    return [
        Case("gather selects every position and reverses a byte pair twice", _gather, lane="toolchain"),
        Case("locked gather client can select the same position twice", _client, lane="toolchain"),
    ]
