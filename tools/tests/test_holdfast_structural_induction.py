# SPDX-License-Identifier: Apache-2.0
"""Structural induction over ordinary inductive families in locked mathematical packages."""

import re
import shutil
from pathlib import Path
from typing import cast

from tests import graded_replay
from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import assurance_presets, elaborate, packages, parser, solver_ledger
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent
LIBRARY = ROOT / "stdlib"
EXAMPLES = ROOT / "examples/math-packages"


def _stage(workspace: Path, client: str) -> None:
    """Copy the client's packages, including alternate revisions for upgrade tests."""
    lock = packages.resolve(ROOT, client, "v1", {}).lock
    for name in cast("dict[str, object]", lock["packages"]):
        shutil.copytree(packages.package_directory(ROOT, lock, name), workspace / name)


def _inventory(
    package: str, names: dict[str, set[str]], aliases_unit: str, inventory: str,
    bridge: str, module_name: str, theorem_refs: tuple[str, ...], *, workspace: Path = ROOT,
) -> graded_replay.Subject:
    with temporary_directory() as directory:
        lock = directory / f"{package}.lock"
        packages.lock_package(ROOT, workspace, package, "v1", lock)
        _, _, modules = packages.checked_modules(ROOT, workspace, lock, linked_proofs=True)
    units = [(name, source.encode()) for name, source in packages.proof_sources(modules).items()]
    aliases: list[str] = []
    ensure(modules.keys() == names.keys(), "changed source closure")
    for module, required in names.items():
        output = modules[module]
        unit = output.proof_unit
        if unit is None:
            raise AssertionError("missing linked proof unit")
        ensure(not solver_ledger.ledger(output.gallina), f"unproved {module} obligation")
        aliases.append(f"Require {unit.name}.")
        exports = solver_ledger.math_exports(output.gallina)
        exports.extend(re.findall(r"^Inductive (holdfast_m\w+) ", output.gallina, re.MULTILINE))
        ensure({export.rsplit("_", 1)[-1] for export in exports} == required, str(exports))
        for export in exports:
            name = export.rsplit("_", 1)[-1]
            aliases.append(f"Definition hf{name} := @{unit.name}.{unit.module}.{export}.")
    units.extend([
        (f"{aliases_unit}.v", "\n".join(aliases).encode()),
        (f"{inventory}.v", (TOOLS / "rocq" / f"{inventory}.v").read_bytes()),
        (f"{bridge}.v", (TOOLS / "tests" / "fixtures" / f"{bridge}.v").read_bytes()),
    ])
    return graded_replay.Subject(units, bridge, aliases_unit, module_name, theorem_refs)


_CHUNK_EXPORTS = {
    "Chain", "Empty", "Link", "Length", "Append", "AppendLength", "EmptySuffix", "Associate",
    "Fold", "Flatten", "Resume", "Partition",
}


def _digest_claims(workspace: Path) -> None:
    _inventory("digest", {
        "Math.Chunks": _CHUNK_EXPORTS,
        "Stream.Digest": {"Step", "Update", "EmptyUpdate", "PreserveHistory", "OrderedSample"},
    }, "HoldFastDigestSubject", "streaming_checksum", "chunk_history", "ChunkHistory",
        ("ChunkHistory.from_empty", "ChunkHistory.from_resume", "ChunkHistory.from_partition",
         "ChunkHistory.from_history", "hfOrderedSample"), workspace=workspace).verify()


def _digest() -> None:
    _digest_claims(ROOT)
    with temporary_directory() as directory:
        workspace = directory / "packages"
        _stage(workspace, "digest")
        client = workspace / "digest/Digest.hf"
        # The new digest still has a valid history law and a correct sample.
        # The comparison with the inventory's step must fail.
        client.write_bytes(client.read_bytes().replace(b"* 31", b"* 30").replace(b"== 128", b"== 187"))
        with raises(RuntimeError) as mismatch:
            _digest_claims(workspace)
        message = str(mismatch.exception)
        ensure("chunk_history.v" in message and "Unable to unify" in message and "hfStep" in message, message)


def _conversion() -> graded_replay.Subject:
    return _inventory("shape-conversion", {
        **_TYPE_EXPORTS,
        "Math.Indices": {"Index", "Slot", "Literal", "Plus", "Times", "Eval", "Add", "Multiply", "Normalize",
                         "AddSound", "MultiplySound", "NormalizeSound", "Same", "SameSound"},
        "Tensor.Conversion": {"Convert", "SameNormalForm", "Check", "OneRow"},
        "Tensor.Equivalence": {"Meaning", "Compare", "Sound", "Reflexive", "Symmetric", "Transitive"},
        "Tensor.Rows": {"TwoCells"},
    }, "HoldFastIndexSubject", "graded_core_closure", "index_conversion", "IndexConversion",
        ("IndexConversion.normalizer", "IndexConversion.conversion", "IndexConversion.comparator",
         "IndexConversion.checked_conversion", "IndexConversion.checked_shapes", "IndexConversion.reflexive_shapes",
         "IndexConversion.symmetric_shapes", "IndexConversion.transitive_shapes", "IndexConversion.equivalent_shapes",
         "IndexConversion.vector_arithmetic", "hfOneRow", "hfTwoCells"))


_CHAIN_EXPORTS = {
    "Math.Chunks": _CHUNK_EXPORTS,
    "Math.Demands": {"Size", "Zeros", "Basis", "Scale", "Sum", "Coordinate", "ZerosSize", "BasisSize",
                     "ScaleSize", "SumSize", "ZeroLeft", "ZeroRight", "ScaleZero", "ScaleOne",
                     "ScaleProduct", "ScaleSum", "BasisAt", "SumAt"},
}

_TYPE_EXPORTS = {
    **_CHAIN_EXPORTS,
    "Tensor.Usage": {"Count", "CountSize", "Substitute", "UnusedParts", "SkipUnused"},
    "Tensor.Types": {"Shape", "Natural", "Boolean", "Vector", "Boxed", "Arrow",
                     "Demand", "Replace", "DemandSize", "SkipType", "TypeOnly"},
}

_CONTEXT_EXPORTS = {
    **_CHAIN_EXPORTS,
    "Math.Contexts": {"Insert", "Shift", "InsertZeros", "InsertBasis", "InsertSum", "InsertScale",
                      "Splice", "NoCharge", "SpliceZeros", "SpliceHere", "SpliceBefore", "SpliceAfter",
                      "SpliceScale", "SumCharge", "EmptyRight", "SpliceSum"},
}


def _demand_claims(workspace: Path) -> graded_replay.Subject:
    return _inventory("bindings", {
        **_CONTEXT_EXPORTS,
        "Tensor.Typing": {"Cost", "Free", "Read", "Both", "Repeat", "Abstract", "Outer", "Compute",
                          "Shorter", "OuterWidth", "Width", "ConsDemand", "EqualRows", "EqualSound",
                          "EqualRefl", "CheckRows", "PreserveRows"},
        "Tensor.Bindings": {"WithLength", "BindLength", "RepeatLength", "NoSlots", "CapturedTwice", "TwoCellsDemand"},
        "Math.Indices": {"Index", "Slot", "Literal", "Plus", "Times", "Eval", "Add", "Multiply", "Normalize",
                         "AddSound", "MultiplySound", "NormalizeSound", "Same", "SameSound"},
        **_TYPE_EXPORTS,
    }, "HoldFastDemandSubject", "graded_core_closure", "demand_vectors", "DemandVectors", (
        *(f"DemandVectors.from_{lemma}" for lemma in (
            "zero_vec_length", "unit_vec_length", "scale_vec_length", "add_vec_length", "add_vec_0_l",
            "add_vec_0_r", "scale_vec_0", "scale_vec_1", "scale_vec_add", "scale_vec_mul", "nth_add_vec",
            "nth_unit_vec_eq", "idx_demand_length", "ty_demand_length", "zero_idx_use_irrel",
            "zero_type_use_irrelevance", "ty_demand_0", "insert_at_unit", "insert_at_zero", "insert_at_add",
            "insert_at_scale",
            "subst_demand_zero", "subst_demand_add", "subst_demand_scale", "subst_demand_unit_eq",
            "subst_demand_unit_lt", "subst_demand_unit_gt",
            "HasType_u_len", "HasType_v_eq", "nat_list_eqb_eq", "demand_changing_conv_refused",
        )),
        "hfTypeOnly", "hfBindLength", "hfRepeatLength", "hfCapturedTwice", "hfTwoCellsDemand",
    ), workspace=workspace)


def _demands() -> None:
    with temporary_directory() as directory:
        workspace = directory / "packages"
        _stage(workspace, "bindings")
        client = workspace / "type-usage/Types.hf"
        # Silently keeping the result of an arrow satisfies the omission
        # theorem and the parameter example but changes substitution.
        client.write_bytes(client.read_bytes().replace(b"Replace(k, value, output)),", b"output),"))
        with raises(RuntimeError) as mismatch:
            _demand_claims(workspace).verify()
        message = str(mismatch.exception)
        ensure("demand_vectors.v" in message and "convertible" in message, message)
        shutil.copyfile(LIBRARY / "type-usage/Types.hf", client)
        # The row law alone does not prove that an unrelated shape conversion
        # failed. Compare the complete decision with the original checker.
        checker = workspace / "typing/Typing.hf"
        checker.write_bytes(checker.read_bytes().replace(b"&& compatible &&", b"&& true &&"))
        with raises(RuntimeError) as mismatch:
            _demand_claims(workspace).verify()
        message = str(mismatch.exception)
        ensure("demand_vectors.v" in message and "Unable to unify" in message and "hfCheckRows" in message, message)


def _term_claims(workspace: Path) -> graded_replay.Subject:
    return _inventory("evaluation", {
        **_CONTEXT_EXPORTS,
        "Graded.Renaming": {"Term", "Var", "Number", "Truth", "Add", "Branch", "Nil", "Cons", "Head",
                            "Lambda", "Apply", "Wrap", "Open", "Bind", "Fix", "Up", "ShiftUnder", "Rename",
                            "LiftIdentity", "Identity", "LiftCompose", "Compose", "Pointwise"},
        "Graded.Substitution": {"Reference", "Here", "Keep", "Across", "Locate", "LocateShift",
                                "Lift", "Resolve", "Substitute", "Cancel"},
        "Graded.Erasure": {"Pure", "Unused", "Code", "Skip", "Slot", "Literal", "Flag", "Plus", "Choose",
                           "EmptyVector", "Cell", "First", "Closure", "Call", "Local", "RecursiveClosure",
                           "Erase", "EraseUnused", "Extend", "Initial", "EmptyMask", "KeepSlot", "DropSlot"},
        "Graded.Weakening": {"Twice", "Recursive", "TwoBinders", "RestoreTwo", "NoCapture", "Discard", "Retain"},
        "Graded.Evaluation": {"Value", "Scalar", "Bit", "End", "Push", "Packed", "Function", "Self", "Outcome",
                              "Done", "Timeout", "Fault", "Lookup", "PlusValues", "Select", "Prepend", "Project",
                              "Pack", "Invoke", "Unpack", "LocalValue", "Visit", "Run", "Finished",
                              "PrependFinished", "PackFinished", "PureFinished",
                              "Formed", "Produced", "CellProgress", "BoxProgress", "Progress"},
        "Graded.Observations": {"EmptyHead", "PairHead", "NoTimeout", "Recur", "Frame", "Exhaust", "Loop",
                                "BadTail", "Capture"},
    }, "HoldFastRenamingSubject", "graded_core_closure", "term_renaming", "TermRenaming",
        ("TermRenaming.from_ren_term_ext", "TermRenaming.from_ren_term_id", "TermRenaming.from_ren_term_comp",
         "TermRenaming.from_ren_insert_up", "TermRenaming.cancel", "hfTwice", "hfTwoBinders",
         "hfRestoreTwo", "hfNoCapture", "hfDiscard", "hfRetain", "TermRenaming.erasure",
         "TermRenaming.from_unused_mask_bind", "TermRenaming.from_unused_mask_bind_true",
         "TermRenaming.from_closed_unused_mask", "TermRenaming.from_zero_demand_pure_binder_erased",
         "TermRenaming.from_zero_demand_pure_binder_accounting", "TermRenaming.evaluation",
         "TermRenaming.from_pure_val_no_timeout", "TermRenaming.pure_progress", "hfBadTail", "hfCapture",
         "TermRenaming.from_seeded_fault_is_stuck_not_timeout",
         "TermRenaming.from_vec_conv_head_witness", "TermRenaming.from_divergent_loop_witness"), workspace=workspace)


def _composed() -> None:
    graded_replay.replay(_conversion(), _demand_claims(ROOT), _term_claims(ROOT))


def _renaming() -> None:
    with temporary_directory() as directory:
        workspace = directory / "packages"
        _stage(workspace, "evaluation")
        source = workspace / "substitution/Substitution.hf"
        # Skipping the lift under one binder still cancels a fresh slot,
        # independently of the replacement, but would capture its variables.
        source.write_bytes(source.read_bytes().replace(b"Succ(k), Lift<T>(value),", b"Succ(k), value,"))
        with raises(RuntimeError) as mismatch:
            _term_claims(workspace).verify()
        message = str(mismatch.exception)
        ensure("term_renaming.v" in message and "convertible" in message, message)
        shutil.copyfile(LIBRARY / "substitution/Substitution.hf", source)
        # The drop theorem and both clients still pass when the guard ignores
        # positive grades. The comparison must reject that larger rewrite.
        erasure = workspace / "erasure/Erasure.hf"
        erasure.write_bytes(erasure.read_bytes().replace(b"q == 0 && Pure", b"true && Pure"))
        with raises(RuntimeError) as mismatch:
            _term_claims(workspace).verify()
        message = str(mismatch.exception)
        ensure("term_renaming.v" in message and "convertible" in message, message)
        shutil.copyfile(LIBRARY / "erasure/Erasure.hf", erasure)
        # The examples never open a box. Dropping the captured environment
        # there must still fail the comparison over arbitrary terms.
        evaluator = workspace / "graded-eval/Evaluation.hf"
        evaluator.write_bytes(evaluator.read_bytes().replace(
            b"Done(Packed(x)) => next(Push<T>(x, env)", b"Done(Packed(x)) => next(Push<T>(x, End<T>())",
        ))
        with raises(RuntimeError) as mismatch:
            _term_claims(workspace).verify()
        message = str(mismatch.exception)
        ensure("term_renaming.v" in message and "hfUnpack" in message and "expected to have type" in message, message)


def _replay_edits(workspace: Path, lock: Path) -> None:
    packages.lock_package(ROOT, workspace, "edits", "v1", lock)
    report = assurance_presets.evaluate_package_assurance(
        ROOT, workspace, lock, assurance_presets.parse_policy({"preset": "safe"}),
        replay=True, use_replay_cache=False,
    )
    ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
           and not report.coverage["assumptions"], f"edit replay failed: {report.violations}")
    checked = {(claim.module, claim.declaration) for claim in report.claims
               if claim.establishing_outcome == "kernel-proof"}
    ensure({("Math.Chunks", "Resume"), ("Math.Chunks", "Partition"), ("Math.Maps", "ReadOutside"),
            ("Roster.Edits", "KeepSize"), ("Roster.Edits", "Frame"), ("Roster.Edits", "Overlap")} <= checked, str(checked))


def _edits() -> None:
    with temporary_directory() as directory:
        workspace = directory / "packages"
        _stage(workspace, "edits")
        lock = directory / "edits.lock"
        _replay_edits(workspace, lock)
        manifest = workspace / "edits/holdfast-package.toml"
        manifest.write_bytes(manifest.read_bytes().replace(b'finite-maps = "v1"', b'finite-maps = "v2"'))
        with raises(ValueError) as stale:
            packages.checked_modules(ROOT, workspace, lock)
        ensure("stale package lock" in str(stale.exception), str(stale.exception))
        _replay_edits(workspace, lock)


def _mutations() -> None:
    chunks = (LIBRARY / "chunks/Chunks.hf").read_bytes()
    edits = (EXAMPLES / "edits/Edits.hf").read_bytes()
    maps = (LIBRARY / "finite-maps/Maps.hf").read_bytes()
    indices = (LIBRARY / "indices/Indices.hf").read_bytes()
    digest = (EXAMPLES / "digest/Digest.hf").read_bytes()
    conversion = (LIBRARY / "conversion/Conversion.hf").read_bytes()
    demands = (LIBRARY / "demands/Demands.hf").read_bytes()
    usage = (LIBRARY / "usage/Usage.hf").read_bytes()
    types = (LIBRARY / "type-usage/Types.hf").read_bytes()
    indexed = (chunks, demands, indices, usage)
    equivalence = (LIBRARY / "shape-equivalence/Equivalence.hf").read_bytes()
    rows = (EXAMPLES / "shape-conversion/Rows.hf").read_bytes()
    shapes = (*indexed, types, conversion, equivalence)
    contexts = (LIBRARY / "contexts/Contexts.hf").read_bytes()
    typing = (LIBRARY / "typing/Typing.hf").read_bytes()
    bindings = (EXAMPLES / "bindings/Bindings.hf").read_bytes()
    rules = (*indexed, contexts, types, typing)
    vectors = (chunks, demands, contexts)
    renaming = (LIBRARY / "renaming/Renaming.hf").read_bytes()
    substitution = (LIBRARY / "substitution/Substitution.hf").read_bytes()
    terms = (*vectors, renaming, substitution)
    erasure = (LIBRARY / "erasure/Erasure.hf").read_bytes()
    client = (*terms, erasure)
    weakening = (EXAMPLES / "weakening/Weakening.hf").read_bytes()
    evaluation = (LIBRARY / "graded-eval/Evaluation.hf").read_bytes()
    observations = (EXAMPLES / "evaluation/Observations.hf").read_bytes()
    evaluator = (*client, evaluation)
    with parser.cached_build(ROOT) as compiled:
        def check(*sources: bytes) -> None:
            elaborate.elaborate_package([(source, parser.parse_source(compiled, source, surface=True))
                                         for source in sources])

        check(chunks.replace(b"decreases left", b""), maps, edits)
        check(indices, conversion)
        for sources, old, new, reason in (
            ((chunks,), b"Append<T>(xs, right)", b"Append<T>(left, right)", "structurally smaller"),
            ((chunks,), b"Append<T>(xs, right)", b"Append<T>(right, xs)", "structurally smaller"),
            ((chunks,), b"step(state, x), xs, right);", b"step(state, x), left, right);", "structurally smaller"),
            ((chunks,), b"Chain<T> tail", b"Chain<Nat> tail", "directly reuse"),
            ((chunks,), b"Chain<T> tail", b"Fn(Chain<T>) -> T tail", "directly reuse"),
            ((chunks,), b"Empty;", b"Empty : Chain<Nat>;", "uniform parameters"),
            ((chunks,), b"Empty => right,", b"", "non-exhaustive"),
            ((chunks,), b"Empty => right,", b"Empty => right, Empty => right,", "unreachable"),
            ((chunks,), b"Append<T>(chunk, Flatten<T>(rest)),", b"Flatten<T>(rest),", "equal"),
            ((chunks,), b"Length(left) + Length(right)", b"Length(left) + Length(left)", "equal"),
            ((chunks, digest), b"requires state == Update(seed, history)", b"", "established"),
            ((chunks, digest), b"== 128", b"== 127", "equal"),
            ((indices,), b"Literal(x * y)", b"Literal(x + y)", "equal"),
            ((indices,), b"Same(x, a) && Same(y, b)", b"Same(x, a)", "established"),
            ((indices, conversion), b"Indices.Literal(1)", b"Indices.Literal(2)", "established"),
            ((chunks, demands), b"requires Size(u) == Size(v)", b"", "established"),
            ((chunks, demands), b"Chunks.Length(u)", b"0", "equal"),
            ((chunks, demands), b"requires i < n", b"requires i <= n", "established"),
            (indexed, b"Demands.Zeros(n)", b"Demands.Zeros(0)", "does not establish"),
            (indexed, b"requires k < n", b"requires k <= n", "establish"),
            (indexed, b"requires Demands.Coordinate(Count(n, term), k) == 0", b"", "established"),
            (indexed, b"if (i == k) value", b"if (i != k) value", "established"),
            ((*indexed, types), b"requires k < n", b"requires k <= n", "establish"),
            ((*indexed, types), b"requires Demands.Coordinate(Demand(n, shape), k) == 0", b"", "establish"),
            ((*indexed, types), b"Indices.Slot(1)", b"Indices.Slot(0)", "equal"),
            (shapes, b"&& Conversion.SameNormalForm(n, m)", b"&& Conversion.SameNormalForm(n, n)", "establish"),
            (shapes, b"q == r && Compare", b"q <= r && Compare", "establish"),
            (shapes, b"Compare(x, a) && Compare(y, b)", b"Compare(x, a)", "establish"),
            ((*shapes, rows), b"Indices.Literal(2)", b"Indices.Literal(3)", "establish"),
            (vectors, b"0 => Succ(i)", b"0 => i", "equal"),
            (vectors, b"requires Demands.Size(u) == Demands.Size(v)", b"", "establish"),
            (vectors, b"requires i < k", b"requires i <= k", "establish"),
            (vectors, b"requires k < Succ(i)", b"requires k <= Succ(i)", "establish"),
            (vectors, b"Demands.Scale(a, s)),", b"Demands.Scale(a + 1, s)),", "equal"),
            (rules, b"Outer(Compute(Succ(width), x)),", b"Outer(Compute(width, x)),", "establish"),
            (rules, b"a == b && EqualRows(xs, ys)", b"EqualRows(xs, ys)", "establish"),
            (rules, b"EqualRows(v, nextV) && compatible", b"compatible", "establish"),
            ((*rules, bindings), b"Contexts.Insert(0, Types.Demand", b"Contexts.Insert(1, Types.Demand", "equal"),
            ((*rules, bindings), b"NoSlots(input)", b"NoSlots(shape)", "structurally smaller"),
            ((*vectors, renaming), b"LiftIdentity(Up(f))", b"LiftIdentity(f)", "justification"),
            ((*vectors, renaming), b"LiftCompose(Up(f), Up(g), Up(h))", b"LiftCompose(f, g, h)", "justification"),
            ((*vectors, renaming), b"Rename<T>(Up(Up(r)), body)", b"Rename<T>(Up(Up(r)), term)", "structurally smaller"),
            (terms, b"Succ(x) => Keep(x)", b"Succ(x) => Keep(Succ(x))", "establish"),
            (terms, b"Cancel<T>(k, value, test)", b"Cancel<T>(k, value, term)", "structurally smaller"),
            (client, b"requires Unused<T>(0, body)", b"requires Unused<T>(1, body)", "establish"),
            ((*client, weakening), b"Recursive(4)", b"Recursive(3)", "establish"),
            ((*client, weakening), b"Recursive(5)", b"Recursive(4)", "equal"),
            ((*client, weakening), b"Recursive(3)", b"Recursive(2)", "establish"),
            (evaluator, b"Formed<T>(true, y),", b"Formed<T>(false, y),", "establish"),
            (evaluator, b"PureFinished<T>(next, env, x)", b"PureFinished<T>(next, env, term)", "structurally smaller"),
            ((*evaluator, observations), b"Exhaust<T>(k);", b"Exhaust<T>(fuel);", "strictly decreases"),
            ((*evaluator, observations), b"(saved + argument)", b"(argument + argument)", "equal"),
            ((*evaluator, observations), b"Scalar<T>(first)", b"Scalar<T>(second)", "equal"),
            ((chunks, maps, edits), b"Chunks.Link(change, rest)", b"Link(change, rest)", "unknown constructor"),
            ((chunks, maps, edits), b" && Untouched(rest, hour)", b"", "established"),
            ((chunks, maps, edits), b"change.Start <= hour", b"change.Start < hour", "does not establish"),
        ):
            changed = sources[-1].replace(old, new)
            ensure(changed != sources[-1], f"missing mutation: {old!r}")
            with raises(HoldFastError, msg=f"accepted {old!r} -> {new!r}") as failure:
                check(*sources[:-1], changed)
            error = failure.exception
            ensure(error.kind in {"type", "name", "unsupported"} and error.line > 0 and reason in error.message,
                   f"unexpected refusal for {old!r}: {error}")


def cases() -> list[Case]:
    return [
        Case("reconstruct all four streaming history laws through the locked fold", _digest, lane="toolchain"),
        Case("replay the entire graded core with authored replacements and no original proof fallback",
             _composed, lane="toolchain"),
        Case("reject changes to typed substitution and demand conversion", _demands, lane="toolchain"),
        Case("reject changes to binder scope, erasure and evaluation", _renaming, lane="toolchain"),
        Case("an arbitrary number of edits preserves size and unrelated entries", _edits, lane="toolchain"),
        Case("reject invalid descent, constructors, proof steps and callers", _mutations, lane="toolchain"),
    ]
