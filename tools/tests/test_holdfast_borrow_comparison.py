# SPDX-License-Identifier: Apache-2.0
"""Check the source borrowing comparisons and their model observations."""

import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import ante_borrow_compare, parser, proofenv, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.cli import holdfast_borrow_compare
from toolchain.elaborate import elaborate

INDEPENDENT_CASES = True


def _nested_indexed_invalidation() -> None:
    source = (TOOLS / "tests" / "fixtures" / "nested-indexed-invalidation.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        for invalid in (
            source.replace(b"ref rows[j]", b"ref rows[i]"),
            source.replace(b" && i != j", b""),
        ):
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="a clear may invalidate a live shared row loan") as failure:
                elaborate(invalid, parsed)
            [(line, text)] = [(n, row) for n, row in enumerate(invalid.splitlines(), 1) if b"ClearPeer(in rows" in row]
            error = failure.exception
            ensure(error.kind == "type" and (error.line, error.column) == (line, text.index(b"ref rows") + 1)
                   and "cannot prove indexed loan of 'rows' is disjoint from argument 1" in error.message,
                   f"wrong refusal for an overlapping clear: {error}")

    [client] = re.findall(r"^Definition (holdfast_d\d+_ReadAfterClear) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_NestedIndexedInvalidation.
Local Definition byte := holdfast_int 0.
Local Definition row := holdfast_Seq byte.
Local Definition empty := holdfast_Seq_Empty byte.
Local Definition first (xs : row) : holdfast_Result byte bool :=
  match xs with holdfast_Seq_Empty _ => inl false | holdfast_Seq_Cons _ x _ => inr x end.
Local Definition rows (left right frame : row) : holdfast_Vec row 3 :=
  (left, (right, (frame, tt))).

Theorem nested_clear_preserves_peer_and_frame : forall left right frame i j,
  let input := rows left right frame in
  let observed := {client} input i j in
  let restored := {client}_post_rows input i j in
  (match i, j with
   | 0, 1 => (first left, rows left empty frame)
   | 1, 0 => (first right, rows empty right frame)
   | _, _ => (inl false, input)
   end) = (observed, restored).
Proof.
  intros left right frame [|[|i]] [|[|j]]; destruct left, right; reflexivity.
Qed.
"""
    entries = solver_ledger.ledger(gallina)
    ensure(not entries, "nested-row borrowing depended on solver assumptions")
    exports = [*solver_ledger.math_exports(gallina), "nested_clear_preserves_peer_and_frame"]
    audit = "".join(f"Print Assumptions {name}.\n" for name in exports)
    compiler = [*proofenv.rocq_command(), "-q"]
    with TemporaryDirectory(prefix="holdfast-nested-rows-") as tmp:
        directory = Path(tmp)
        unit = directory / "NestedRows.v"
        unit_text, _ = rocq_cache.use_cached_prelude(gallina + proof + audit, directory, compiler=compiler)
        unit.write_text(unit_text, encoding="utf-8")
        replay = rocq_cache.compile_cached_unit(directory, unit.name, compiler=compiler, timeout=180)
        ensure(replay.returncode == 0, replay.stderr)
        solver_ledger.audit(replay.stdout, len(exports), "HoldFast_NestedIndexedInvalidation", entries)


def _check_invalid_direct(compiled: parser.Build, source: bytes, snippet: str, msg: str) -> None:
    parsed = parser.parse_source(compiled, source, surface=True)
    with raises(HoldFastError, msg=msg) as failure:
        elaborate(source, parsed)
    error = failure.exception
    ensure(error.kind == "type" and snippet in error.message, f"unexpected failure for {msg}: {error}")


def _indexed_owner_reads() -> None:
    source = b"""module IndexedReads;
private Nat Read(in Nat value) { return value; }
public Nat Probe(ref Vec<Nat, 3> xs, Nat i, Nat j, Nat k, bool flag)
    requires i < 3 && j < 3 && k < 3 && i != k
{
    let x = ref xs[i];
    let saved = xs[j];
    x = 7;
    return saved;
}
"""
    guarded = source.replace(b"i != k", b"i != k && i != j")
    after_end = source.replace(b"    let saved = xs[j];\n    x = 7;", b"    x = 7;\n    let saved = xs[j];")
    branch = source.replace(
        b"let saved = xs[j];",
        b"if (flag) { let left = ref xs[k]; } else { let right = ref xs[j]; }\n    let saved = x;",
    )
    nested = b"""module IndexedReadFields;
public record Entry(Nat Key, Nat Value);
public Nat Probe(ref Seq<Seq<Entry>> xs, Nat i, Nat j, Nat k)
    requires i < xs.Count && j < xs[i].Count && k < xs[i].Count
{
    let x = ref xs[i][j].Key;
    let saved = xs[i][k].Value;
    x = 7;
    return saved;
}
"""
    same_field = nested.replace(b"[k].Value", b"[k].Key")
    with parser.cached_build(TOOLS.parent) as compiled:
        for valid in (
            guarded, after_end, guarded.replace(b"xs[j]", b"Read(in xs[j])"),
            source.replace(b"xs[i]", b"xs[0]").replace(b"xs[j]", b"xs[1]"),
            branch.replace(b"i != k", b"i != k && i != j"),
            nested, same_field.replace(b"k < xs[i].Count", b"k < xs[i].Count && j != k"),
        ):
            elaborate(valid, parser.parse_source(compiled, valid, surface=True))
        for invalid in (
            source, source.replace(b"xs[j]", b"Read(in xs[j])"),
            source.replace(b"i != k", b"i != k && i <= j"),
            source.replace(b"i != k", b"i != k && j >= i"),
            source.replace(b"xs[i]", b"xs[0]").replace(b"xs[j]", b"xs[0]"),
            same_field,
        ):
            _check_invalid_direct(compiled, invalid, "cannot prove indexed access to 'xs' is disjoint",
                                  "owner read bypassed a live exclusive loan")
        _check_invalid_direct(compiled, branch, "cannot prove indexed borrow 'x' is disjoint",
                              "a guard from the first branch hid a conflict in the second")


def _direct_indexed_borrows() -> None:
    source = (TOOLS / "tests" / "fixtures" / "direct-indexed-borrows.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina

        # 1. Mutating same index rows[i] then reading selected = in rows[i]
        _check_invalid_direct(
            compiled,
            source.replace(b"rows[j] = Seq.Empty<byte>();", b"rows[i] = Seq.Empty<byte>();"),
            "cannot prove indexed borrow 'selected' remains valid after update to owner 'rows'",
            "mutating same index rows[i] should invalidate later read of selected",
        )
        # 2. Mutating rows[j] without i != j guard then reading selected
        _check_invalid_direct(
            compiled,
            source.replace(b"if (i < 2 && j < 2 && i != j) {", b"if (i < 2 && j < 2) {"),
            "cannot prove indexed borrow 'selected' remains valid after update to owner 'rows'",
            "unguarded rows[j] write should invalidate later read of selected",
        )
        # 3. Simultaneous exclusive local borrows a, b without i != j
        _check_invalid_direct(
            compiled,
            source.replace(
                b"public byte UpdatePairDirect(ref Vec<byte, 3> values, Nat i, Nat j) {\n    if (i < 3 && j < 3 && i != j) {",
                b"public byte UpdatePairDirect(ref Vec<byte, 3> values, Nat i, Nat j) {\n    if (i < 3 && j < 3) {",
            ),
            "cannot prove indexed borrow 'a' is disjoint from overlapping borrow of 'values'",
            "aliasing exclusive local borrows a and b without i != j should fail",
        )
        # 4. Direct assignment through shared 'in' borrow
        _check_invalid_direct(
            compiled,
            source.replace(
                b"        rows[j] = Seq.Empty<byte>();",
                b"        selected = Seq.Empty<byte>();",
            ),
            "write-through-shared",
            "assigning through shared 'in' borrow should be refused",
        )
        # 5. Passing shared 'in' borrow as 'ref' argument
        _check_invalid_direct(
            compiled,
            source.replace(
                b"        rows[j] = Seq.Empty<byte>();",
                b"        TouchRow(ref selected);",
            ),
            "write-through-shared",
            "passing shared 'in' borrow as 'ref' argument should be refused",
        )
        # 6. Exclusive 'ref' indexed borrow of read-only 'in' binding
        _check_invalid_direct(
            compiled,
            source.replace(
                b"public byte ReadSeqDirect(in Seq<byte> xs, Nat i, Nat j) {\n    if (i < xs.Count && j < xs.Count) {\n        let a = in xs[i];",
                b"public byte ReadSeqDirect(in Seq<byte> xs, Nat i, Nat j) {\n    if (i < xs.Count && j < xs.Count) {\n        let a = ref xs[i];",
            ),
            "cannot take exclusive 'ref' borrow of read-only 'in' parameter 'xs'",
            "taking exclusive 'ref' element borrow from read-only 'in' binding should fail",
        )
        # 7. Out-of-bounds indexed local borrow
        _check_invalid_direct(
            compiled,
            source.replace(b"if (i < xs.Count && j < xs.Count) {", b"if (j < xs.Count) {"),
            "cannot prove Seq index is within Seq.Count bounds",
            "out-of-bounds indexed local borrow should fail",
        )
        # 8. After an else write to values[k] without i != k, read a after the join.
        _check_invalid_direct(
            compiled,
            source.replace(b"if (i < 3 && j < 3 && k < 3 && i != k) {", b"if (i < 3 && j < 3 && k < 3) {"),
            "cannot prove indexed borrow 'a' remains valid after update to owner 'values'",
            "unguarded joined branch write should invalidate post-join read of a",
        )

    [read_direct] = re.findall(r"^Definition (holdfast_d\d+_ReadAfterClearDirect) :", gallina, re.MULTILINE)
    [branch_disjoint] = re.findall(r"^Definition (holdfast_d\d+_BranchLastUseOrDisjoint) :", gallina, re.MULTILINE)
    [joined_clear] = re.findall(r"^Definition (holdfast_d\d+_JoinedDisjointClear) :", gallina, re.MULTILINE)
    [update_pair] = re.findall(r"^Definition (holdfast_d\d+_UpdatePairDirect) :", gallina, re.MULTILINE)
    [update_span] = re.findall(r"^Definition (holdfast_d\d+_UpdateSpanPair) :", gallina, re.MULTILINE)
    [read_slots] = re.findall(r"^Definition (holdfast_d\d+_ReadSlotsDirect) :", gallina, re.MULTILINE)
    [read_seq] = re.findall(r"^Definition (holdfast_d\d+_ReadSeqDirect) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_DirectIndexedBorrows.
Local Definition byte := holdfast_int 0.
Local Definition bconst (n : nat) : byte := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition row := holdfast_Seq byte.
Local Definition empty := holdfast_Seq_Empty byte.
Local Definition first (xs : row) : holdfast_Result byte bool :=
  match xs with holdfast_Seq_Empty _ => inl false | holdfast_Seq_Cons _ x _ => inr x end.
Local Definition rows (left right frame : row) : holdfast_Vec row 3 :=
  (left, (right, (frame, tt))).
Local Definition vec3 (x y z : byte) : holdfast_Vec byte 3 := (x, (y, (z, tt))).

Theorem direct_clear_preserves_peer_and_frame : forall left right frame i j,
  let input := rows left right frame in
  let observed := {read_direct} input i j in
  let restored := {read_direct}_post_rows input i j in
  (match i, j with
   | 0, 1 => (first left, rows left empty frame)
   | 1, 0 => (first right, rows empty right frame)
   | _, _ => (inl false, input)
   end) = (observed, restored).
Proof.
  intros left right frame [|[|i]] [|[|j]]; destruct left, right; reflexivity.
Qed.

Theorem branch_last_use_or_disjoint_sound : forall x y z,
  let input := vec3 x y z in
  let obs_true := {branch_disjoint} input 0 1 true in
  let post_true := {branch_disjoint}_post_values input 0 1 true in
  let obs_false := {branch_disjoint} input 0 1 false in
  let post_false := {branch_disjoint}_post_values input 0 1 false in
  obs_true = holdfast_int_wrap_add 0 x (bconst 7) /\
  post_true = vec3 (bconst 7) y z /\
  obs_false = bconst 5 /\
  post_false = vec3 (bconst 5) y z.
Proof.
  intros x y z; repeat split; reflexivity.
Qed.

Theorem joined_disjoint_clear_sound : forall x y z,
  let input := vec3 x y z in
  ({joined_clear} input 0 1 2 = x /\
   {joined_clear}_post_values input 0 1 2 = vec3 x (bconst 4) z /\
   {joined_clear} input 0 0 2 = x /\
   {joined_clear}_post_values input 0 0 2 = vec3 x y (bconst 9)).
Proof.
  intros x y z; repeat split; reflexivity.
Qed.

Theorem update_pair_direct_sound : forall x y z,
  let input := vec3 x y z in
  {update_pair} input 0 2 = holdfast_int_add 0 (bconst 11) (bconst 22) /\
  {update_pair}_post_values input 0 2 = vec3 (bconst 11) y (bconst 22).
Proof.
  intros x y z; split; reflexivity.
Qed.

Theorem read_seq_direct_sound : forall a b c : byte,
  let s := holdfast_Seq_Cons byte a (holdfast_Seq_Cons byte b (holdfast_Seq_Cons byte c empty)) in
  {read_seq} s 0 2 = holdfast_int_wrap_add 0 a c.
Proof.
  intros a b c; reflexivity.
Qed.

Definition direct_span_ref : holdfast_Span byte -> _ -> _ -> byte := {update_span}.
Definition direct_slots_ref : holdfast_Slots byte 4 -> _ -> _ -> byte := {read_slots}.
"""
    entries = solver_ledger.ledger(gallina)
    ensure(not entries, "direct-indexed borrowing depended on solver assumptions")
    exports = [
        *solver_ledger.math_exports(gallina),
        "direct_clear_preserves_peer_and_frame",
        "branch_last_use_or_disjoint_sound",
        "joined_disjoint_clear_sound",
        "update_pair_direct_sound",
        "read_seq_direct_sound",
        "direct_span_ref",
        "direct_slots_ref",
    ]
    audit = "".join(f"Print Assumptions {name}.\n" for name in exports)
    compiler = [*proofenv.rocq_command(), "-q"]
    with TemporaryDirectory(prefix="holdfast-direct-borrows-") as tmp:
        directory = Path(tmp)
        unit = directory / "DirectBorrows.v"
        unit_text, _ = rocq_cache.use_cached_prelude(gallina + proof + audit, directory, compiler=compiler)
        unit.write_text(unit_text, encoding="utf-8")
        replay = rocq_cache.compile_cached_unit(directory, unit.name, compiler=compiler, timeout=180)
        ensure(replay.returncode == 0, replay.stderr)
        solver_ledger.audit(replay.stdout, len(exports), "HoldFast_DirectIndexedBorrows", entries)


def _lending_pair_cursor() -> None:
    source = (TOOLS / "tests" / "fixtures" / "lending-iterator-gat.hf").read_bytes()
    first_write = b"    first = firstValue;\n"
    second_grant = b"    let second = PairCursor.NextMut(ref cursor);\n"
    original = first_write + second_grant
    ensure(source.count(original) == 1, "the cursor client must write before lending again")
    invalid = source.replace(original, second_grant + first_write)
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        with raises(HoldFastError, msg="the retained associated item must prevent lending again") as failure:
            elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
        line = invalid[:invalid.index(second_grant)].count(b"\n") + 1
        error = failure.exception
        ensure(error.kind == "type" and (error.line, error.column) == (line, second_grant.index(b"ref cursor") + 1)
               and "borrow conflicts with a live exclusive loan of 'cursor'" in error.message
               and f"created at line {line - 1}, column" in error.message
               and f"next live use at line {line + 1}, column 5" in error.message,
               f"wrong refusal for retention across the second lend: {error}")
        for result_type, declaration in (
            ("byte", "let byte snapshot = first;"),
            ("byte", "let snapshot = (first);"),
            ("(byte, byte)", "let snapshot = (first, 0u8);"),
        ):
            copy = source + f"""
public {result_type} SnapshotBeforeNext(ref PairCursor cursor, byte value)
{{
    let first = (PairCursor.NextMut(ref cursor));
    {declaration}
    let second = PairCursor.NextMut(ref cursor);
    second = value;
    return snapshot;
}}
""".encode()
            elaborate(copy, parser.parse_source(compiled, copy, surface=True))

        reborrowed = source + b"""
public byte ReborrowBeforeNext(ref PairCursor cursor, byte value)
{
    var first = PairCursor.NextMut(ref cursor);
    let ref byte child = first;
    let byte snapshot = child;
    let next = PairCursor.NextMut(ref cursor);
    next = value;
    return snapshot;
}
"""
        elaborate(reborrowed, parser.parse_source(compiled, reborrowed, surface=True))
        retained = reborrowed.replace(b"    let byte snapshot = child;\n", b"").replace(
            b"    return snapshot;", b"    return child;",
        )
        with raises(HoldFastError, msg="the typed reborrow must retain the associated item") as failure:
            elaborate(retained, parser.parse_source(compiled, retained, surface=True))
        ensure("competing-loans" in failure.exception.message,
               f"wrong refusal for retention through an explicit reborrow: {failure.exception}")

    definitions = {
        label: re.findall(rf"^Definition (holdfast_d\d+_{label}) :", gallina, re.MULTILINE)[0]
        for label in ("RewritePair_post_cursor", "impl_MutLendingIterator_NextMut",
                      "PairCursor_First", "PairCursor_Second", "PairCursor_Step", "PairCursor_ctor")
    }
    ctor = definitions["PairCursor_ctor"]
    post = definitions["RewritePair_post_cursor"]
    unfolded = ", ".join(definitions.values())
    proof = rf"""
Import HoldFast_LendingIteratorGat.
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Theorem lending_pair_writeback : forall first second step first_value second_value,
  {post} ({ctor} first second step) first_value second_value =
  if holdfast_int_eq 0 step (trial_byte 0)
  then {ctor} first_value second_value (trial_byte 1)
  else {ctor} first second_value step.
Proof.
  intros. unfold {unfolded}. cbn [fst snd].
  lazymatch goal with
  | |- ?observed = _ =>
      lazymatch observed with
      | context [holdfast_int_eq 0 step ?zero] =>
          replace (trial_byte 0) with zero by reflexivity;
          destruct (holdfast_int_eq 0 step zero) eqn:step_zero
      end
  end;
    cbn [fst snd]; try rewrite step_zero; reflexivity.
Qed.
"""
    exports = [*solver_ledger.math_exports(gallina), "lending_pair_writeback"]
    audit = "".join(f"Print Assumptions {name}.\n" for name in exports)
    rocq_cache.replay_gallina("LendingPairCursor", gallina, proof + audit,
                             expected_reports=len(exports), audit_module="HoldFast_LendingIteratorGat")


def _pinned_rustc_available() -> list[str] | None:
    compiler = holdfast_borrow_compare.resolve_rustc_command()
    try:
        version = subprocess.run(
            [*compiler, "-vV"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=holdfast_borrow_compare.TIMEOUT_SECONDS,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if version.returncode != 0 or f"commit-hash: {holdfast_borrow_compare.REVISION}" not in version.stdout.splitlines():
        return None
    return compiler


def _comparison_fixture_contracts() -> None:
    fixtures = TOOLS / "tests" / "fixtures"
    expected_fixture_cfgs: dict[str, set[str | None]] = {
        "subslice_disjoint_writeback.rs": {"direct", "coincident", None},
        "multidim_index_borrows.rs": {"direct", "coincident", None},
        "lending_pair_cursor.rs": {None, "retained_item"},
        "exclusive_conditional_return.rs": {None, "live_conflict"},
        "shared_mut_stable_element.rs": {"direct", None},
        "tag_preserving_union_mut.rs": {"direct", "coincident", None},
        "capacity_preserving_push.rs": {"direct", "coincident", None},
        "multi_region_disambiguation.rs": {"unified_region", None},
        "partial_field_move.rs": {"use_moved", None},
    }
    for mode in holdfast_borrow_compare.MODES:
        mode_trials = holdfast_borrow_compare.trials(mode)
        ensure(bool(mode_trials), f"expected non-empty Rust trials for mode {mode}")
        for fixture_name, expected_cfgs in expected_fixture_cfgs.items():
            cfgs = {trial.configuration for trial in mode_trials if trial.fixture == fixture_name}
            ensure(cfgs == expected_cfgs,
                   f"mode {mode} missing expected configurations for {fixture_name}: {cfgs}")
        for trial in mode_trials:
            fixture_path = fixtures / trial.fixture
            ensure(fixture_path.is_file(), f"missing Rust comparison fixture: {fixture_path}")
            source = fixture_path.read_text(encoding="utf-8")
            # REUSE-IgnoreStart
            ensure(source.startswith("// SPDX-License-Identifier: Apache-2.0\n"),
            # REUSE-IgnoreEnd
                   f"missing SPDX header in {trial.fixture}")
            for code, marker in trial.expected:
                ensure(bool(re.fullmatch(r"E\d{4}", code)), f"unexpected Rust diagnostic code {code!r}")
                try:
                    holdfast_borrow_compare._marker_line(source, marker)
                except ValueError as exc:
                    raise AssertionError(f"{trial.fixture} ({mode}, {trial.configuration}): {exc}") from exc
            if not trial.expected:
                ensure("fn expected_observations()" in source,
                       f"accepted Rust fixture {trial.fixture} must define expected_observations()")

    mode_trials_by_mode = {
        mode: {(trial.fixture, trial.configuration): trial for trial in holdfast_borrow_compare.trials(mode)}
        for mode in holdfast_borrow_compare.MODES
    }
    for entry in holdfast_borrow_compare.MATRIX_CASES:
        ensure(entry.ante_expected in holdfast_borrow_compare.VERDICTS
               and entry.holdfast_expected in holdfast_borrow_compare.VERDICTS,
               f"invalid matrix verdicts for {entry.case}")
        for mode in holdfast_borrow_compare.MODES:
            ensure((entry.fixture, entry.configuration) in mode_trials_by_mode[mode],
                   f"matrix case {entry.case} missing in Rust mode {mode}")
    synthetic_results: list[dict[str, object]] = [
        {
            "mode": mode,
            "fixture": trial.fixture,
            "cfg": trial.configuration,
            "flags": [],
            "decision": "rejected" if trial.expected else "accepted",
        }
        for mode in holdfast_borrow_compare.MODES
        for trial in holdfast_borrow_compare.trials(mode)
        if not trial.next_solver
    ]
    matrix = holdfast_borrow_compare._comparison_matrix(synthetic_results)
    matrix_cases = matrix["cases"]
    if not isinstance(matrix_cases, list) or len(matrix_cases) != len(holdfast_borrow_compare.MATRIX_CASES):
        raise AssertionError("comparison_matrix did not materialize all MATRIX_CASES")
    by_case = {row["case"]: row for row in matrix_cases if isinstance(row, dict)}
    ensure(by_case["exclusive_conditional_return"]["rust_nll"] == "rejected"
           and by_case["exclusive_conditional_return"]["rust_polonius_legacy"] == "accepted"
           and by_case["exclusive_conditional_return"]["rust_polonius_alpha"] == "accepted"
           and by_case["exclusive_conditional_return"]["ante_expected"] == "unsupported",
           f"unexpected exclusive_conditional_return matrix row: {by_case['exclusive_conditional_return']}")
    ensure(by_case["shared_mut_stable_element"]["rust_nll"] == "rejected"
           and by_case["shared_mut_stable_element"]["rust_polonius_legacy"] == "rejected"
           and by_case["shared_mut_stable_element"]["rust_polonius_alpha"] == "rejected"
           and by_case["shared_mut_stable_element"]["ante_expected"] == "accepted"
           and by_case["shared_mut_stable_element"]["holdfast_expected"] == "accepted",
           f"unexpected shared_mut_stable_element matrix row: {by_case['shared_mut_stable_element']}")
    ensure(by_case["partial_field_move"]["holdfast_expected"] == "accepted",
           f"unexpected partial_field_move matrix row: {by_case['partial_field_move']}")

    ensure(len(ante_borrow_compare.TRIALS) >= 4
           and ante_borrow_compare.TRIALS[0].direct == ante_borrow_compare.DIRECT
           and ante_borrow_compare.TRIALS[1].direct == ante_borrow_compare.MULTIDIM_DIRECT,
           "ante_borrow_compare.TRIALS must retain nested_indexed_invalidation.an and multidim_index_borrows.an first")
    wired_directs = {trial.direct for trial in ante_borrow_compare.TRIALS}
    ensure({ante_borrow_compare.BRANCH_VIEW_DIRECT, ante_borrow_compare.LOOP_VIEW_DIRECT}.issubset(wired_directs),
           f"ante_borrow_compare.TRIALS missing branch/loop view trials: {wired_directs}")
    for trial in ante_borrow_compare.TRIALS:
        for required in (trial.direct, trial.rewrite, *((trial.companion_hf,) if trial.companion_hf is not None else ())):
            ensure((fixtures / required).is_file(), f"missing Ante comparison fixture: {required}")
        direct_source = (fixtures / trial.direct).read_text(encoding="utf-8")
        # REUSE-IgnoreStart
        ensure(direct_source.startswith("// SPDX-License-Identifier: Apache-2.0\n"),
        # REUSE-IgnoreEnd
               f"missing SPDX header in {trial.direct}")
        selected_lines = [line for line in direct_source.splitlines() if line == trial.invalidation_line]
        ensure(len(selected_lines) == 1,
               f"{trial.direct} must have exactly one {trial.invalidation_line!r} line")
        ensure(trial.invalidation_target in trial.invalidation_line,
               f"{trial.direct}: invalidation_target {trial.invalidation_target!r} missing from invalidation_line")
        ensure(direct_source.count(trial.direct_mutation) == 1,
               f"{trial.direct} must contain {trial.direct_mutation!r} exactly once")
        coincident_source = direct_source.replace(trial.direct_mutation, trial.coincident_mutation)
        ensure(trial.invalidation_line in coincident_source.splitlines(),
               f"{trial.coincident} synthesis must preserve {trial.invalidation_line!r}")
        rewrite_source = (fixtures / trial.rewrite).read_text(encoding="utf-8")
        # REUSE-IgnoreStart
        ensure(rewrite_source.startswith("// SPDX-License-Identifier: Apache-2.0\n"),
        # REUSE-IgnoreEnd
               f"missing SPDX header in {trial.rewrite}")
        ensure(f'println "{trial.rewrite_output}"' in rewrite_source,
               f"{trial.rewrite} must print {trial.rewrite_output!r}")

    for modeled_an, snippet in (
        ("shared_mut_stable_element.an", "b.first := 9u8"),
        ("tag_preserving_union_mut.an", "overwrite_payload slot byte"),
        ("capacity_preserving_push.an", "Vec.push buf item"),
    ):
        modeled_source = (fixtures / modeled_an).read_text(encoding="utf-8")
        # REUSE-IgnoreStart
        ensure(modeled_source.startswith("// SPDX-License-Identifier: Apache-2.0\n"),
        # REUSE-IgnoreEnd
               f"missing SPDX header in {modeled_an}")
        ensure(snippet in modeled_source, f"{modeled_an} missing expected snippet {snippet!r}")

    compiler = _pinned_rustc_available()
    if compiler is not None:
        with TemporaryDirectory(prefix="holdfast-new-rust-trials-") as tmp:
            work = Path(tmp)
            for name in expected_fixture_cfgs:
                (work / name).write_bytes((fixtures / name).read_bytes())
            selected_trials = [
                (mode, trial)
                for mode in holdfast_borrow_compare.MODES
                for trial in holdfast_borrow_compare.trials(mode)
                if trial.fixture in expected_fixture_cfgs
            ]
            with ThreadPoolExecutor(
                max_workers=min(8, os.process_cpu_count() or 1, max(1, len(selected_trials))),
            ) as pool:
                observed_results = list(pool.map(
                    lambda pair: holdfast_borrow_compare._run_trial(
                        compiler, pair[0], pair[1], work, measure=False,
                    ),
                    selected_trials,
                ))
            p3_verdicts = {
                entry["mode"]: entry["decision"]
                for entry in observed_results
                if entry["fixture"] == "exclusive_conditional_return.rs" and entry["cfg"] is None
            }
            ensure(p3_verdicts == {
                "default": "accepted",
                "off": "rejected",
                "legacy": "accepted",
                "next": "accepted",
            }, f"unexpected Problem Case #3 verdicts: {p3_verdicts}")
            for shared_mode in holdfast_borrow_compare.MODES:
                shared_verdict = next(
                    entry["decision"]
                    for entry in observed_results
                    if entry["fixture"] == "shared_mut_stable_element.rs"
                    and entry["cfg"] == "direct"
                    and entry["mode"] == shared_mode
                )
                ensure(shared_verdict == "rejected",
                       f"shared_mut_stable_element direct must be rejected in mode {shared_mode}")


def _holdfast_comparison_fixtures_elaborate() -> None:
    fixtures = TOOLS / "tests" / "fixtures"
    hf_fixtures = (
        "exclusive-conditional-return.hf",
        "lending-iterator-gat.hf",
        "fnmut-hrtb-callback.hf",
        "loop-mutable-cursor.hf",
        "shared-mut-stable-element.hf",
        "tag-preserving-union-mut.hf",
        "capacity-preserving-push.hf",
        "partial-field-move.hf",
        "multi-region-disambiguation.hf",
    )
    with parser.cached_build(TOOLS.parent) as compiled:
        for fname in hf_fixtures:
            source = (fixtures / fname).read_bytes()
            # REUSE-IgnoreStart
            ensure(source.startswith(b"// SPDX-License-Identifier: Apache-2.0\n"), f"missing SPDX in {fname}")
            # REUSE-IgnoreEnd
            elaborate(source, parser.parse_source(compiled, source, surface=True))


def cases() -> list[Case]:
    return [
        Case("comparison fixture contracts and markers", _comparison_fixture_contracts, lane="any"),
        Case("owner reads require separation while an exclusive element loan is live", _indexed_owner_reads,
             lane="toolchain"),
        Case("guarded nested-row invalidation with peer and frame replay", _nested_indexed_invalidation,
             lane="toolchain"),
        Case("direct local indexed borrows with path-sensitive separation", _direct_indexed_borrows,
             lane="toolchain"),
        Case("associated-item lending restores the cursor before the next grant", _lending_pair_cursor,
             lane="toolchain"),
        Case("Wave 2 HoldFast comparison fixtures elaborate cleanly", _holdfast_comparison_fixtures_elaborate,
             lane="toolchain"),
    ]
