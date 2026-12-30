# SPDX-License-Identifier: Apache-2.0
"""Exact-subject and failure controls for first-slice development receipts."""

import copy
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable, Generator, Iterable, Iterator
from contextlib import ExitStack, contextmanager, redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import env, packet_bundle, solver_ledger
from toolchain import first_slice as slice_harness
from toolchain.ast import HoldFastError
from toolchain.cli import holdfast_parser as cli

INDEPENDENT_CASES = True
COMPILER_CONTROLS = (
    (4, "perturbed-empty-view-origin"),
    (6, "perturbed-full-view-origin"),
    (7, "perturbed-wrong-payload-byte"),
    (10, "perturbed-writable-partial-view"),
    (12, "perturbed-stale-trailing-byte"),
    (16, "perturbed-checksum-error-code"),
    (17, "perturbed-unscrubbed-checksum-dst"),
)
COMPILER_PROGRAMS = ((0, "first_slice"), *COMPILER_CONTROLS)
ENTRY_OBSERVATION = {"scope": "synthetic bound receipt fixture"}
COLD_BRANCH_ELF = Path("scalar-cold-branch/vector-error-branch.elf")
PACKET_LAYOUT_THEOREMS = (
    "represented_backing_byte", "logical_disjoint_matches_backing", "framing_accepts_disjoint_backing",
    "valid_short_reaches_framing_refusal", "valid_overlap_reaches_framing_refusal",
    "mismatched_cursor_breaks_the_representation", "pre_metadata_descriptor_fields_readable",
    "truncated_descriptor_bounds_refuse",
    "development_guard_establishes_entry",
    "wrapped_guard_order_allows_overlap_without_address_limit",
    "protected_entry_metadata_and_backing",
    "protected_entry_short_and_overlap_reach_framing",
    "protected_entry_objects_refuse",
    "result_fields_writable_and_disjoint",
    "truncated_result_bounds_refuse",
    "returned_view_narrowing_sound",
    "returned_view_refuses_write_or_packet_origin",
    "guard_refuses_writable_packet_and_misaligned_or_shifted_cursor",
    "packet_usize_add_no_overflow",
)
PACKET_PROOFS = (
    ("packet_span_layout", "PacketSpanLayout", PACKET_LAYOUT_THEOREMS),
    ("packet_source_correspondence", "PacketSourceCorrespondence", (
        "validator_exit_matches_classifier",
        "framing_refusal_preserves_destination",
        "protocol_rejection_zeroes_work_area",
        "destination_suffix_is_preserved",
        "accepted_view_has_read_only_extent",
        "accepted_destination_bytes",
        "destination_metadata_preserved",
        "original_destination_suffix_is_preserved",
    )),
)


def _compiler_source(code: int) -> bytes:
    return f"int main(void) {{ return {code}; }}\n".encode()


def _scalar_cold_branch_fixture(outputs: Path, passing: dict[str, object]) -> dict[str, object]:
    pc, word = 0x800001A4, 0x022180D7
    elf = outputs / COLD_BRANCH_ELF
    elf.parent.mkdir(exist_ok=True)
    original = (outputs / "purecap_pass.elf").read_bytes()
    ensure(original[0x254:0x258] == bytes.fromhex("1b051000"), "fixture expected the cold error return")
    elf.write_bytes(original[:0x254] + word.to_bytes(4, "little") + original[0x258:])
    log = elf.with_suffix(".sail.log")
    log.write_bytes(Path(str(passing["log"])).read_bytes())
    command = cast("list[str]", passing["command"])
    return {"pc": pc, "word": word, "process": {**passing, "log": str(log),
            "command": [*command[:-2], str(elf.with_suffix(".term")), str(elf)]}}


def _execution_fixture(outputs: Path, *, available: bool = False) -> dict[str, object]:
    """Assemble retained controls with independently specified process and trace facts."""
    files: dict[str, object] = {
        "simulator": {"path": str(outputs.parent / "simulator"), "sha256": "1" * 64},
        "profile": {"path": str(outputs.parent / "profile.json"), "sha256": "2" * 64},
    }
    runs: dict[str, object] = {}
    trace_lines = ["I 0 0000000080000000 FEA0825B", "W 80008000 8 1 0000000000000042",
                   "R 80008000 8 1 0000000000000042"]
    normalized = ["I 0000000080000000 FEA0825B", *trace_lines[1:]]
    digest = hashlib.sha256("\n".join(normalized).encode()).hexdigest()[:16]
    for mode, verdict, code in (("pass", "pass", 0), ("bounds-trap", "trap", 284),
                                ("tag-trap", "trap", 284), ("perm-trap", "trap", 284),
                                ("writable-view", "fail", 2)):
        elf = outputs / f"purecap_{mode}.elf"
        refused, size = slice_harness.cd.assemble(slice_harness._purecap_cheri_asm_stream(mode), elf.stem, elf)
        ensure(not refused, "independent receipt fixture image did not assemble")
        terminal = "SUCCESS" if code == 0 else f"FAILURE: {code} (0x{code:08x})"
        stdout = ("\n".join([*trace_lines, terminal]) + "\n").encode()
        stderr = "diagnostic λ\n".encode()
        log = outputs / f"purecap_{mode}.sail.log"
        log.write_bytes(stdout + stderr)
        process: dict[str, object] = {
            "command": [str(outputs.parent / "simulator"), "--config", str(outputs.parent / "profile.json"),
                        "--trace-commit", "--inst-limit", "1000000", "--terminal-log",
                        str(outputs / f"purecap_{mode}.term"), str(elf)],
            "returncode": 0 if mode == "pass" else 1,
            "log": str(log), "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
            "stdout_bytes": len(stdout), "stdout_sha256": hashlib.sha256(stdout).hexdigest(),
            "stderr_bytes": len(stderr), "stderr_sha256": hashlib.sha256(stderr).hexdigest(),
        }
        runs[mode] = {"verdict": verdict, "code": code,
                      "records": 3, "trace_digest": digest, "cap_roundtrip": True,
                      "image_bytes": size, "process": process}
    compiler: dict[str, object] = {"available": available}
    cold_branch = _scalar_cold_branch_fixture(outputs, cast("dict[str, object]",
                                             cast("dict[str, object]", runs["pass"])["process"]))
    if available:
        ccomp = {"path": str(outputs.parent / "ccomp"), "sha256": "3" * 64}
        files["ccomp"] = ccomp
        clight, assembly = outputs / "first_slice/first_slice.light.c", outputs / "first_slice/first_slice.s"
        clight.parent.mkdir(exist_ok=True)
        clight.write_bytes(b"retained Clight\n")
        assembly.write_bytes(b".text\n.globl main\nmain:\nli a0, 0\nret\n")
        compiler.update({
            "ccomp_path": ccomp["path"], "ccomp_sha256": ccomp["sha256"],
            "clight_path": str(clight), "clight_sha256": hashlib.sha256(clight.read_bytes()).hexdigest(),
            "asm_sha256": hashlib.sha256(assembly.read_bytes()).hexdigest(), "asm_lines": 5,
            "interp_exit_code": 0, "sail_verdict": "pass", "sail_records": 3,
            "sail_trace_digest": digest, "sail_cap_roundtrip": True,
            "perturbed_controls": [
                {"name": label, "check_id": check, "verdict": "fail", "target_code": check, "interp_code": check}
                for check, label in COMPILER_CONTROLS],
        })
        compiler["programs"] = _compiler_fixture(outputs, files, trace_lines)
    return {"execution_inputs": {"files": files, "compcert_available": available},
            "purecap_cheri_runs": runs, "scalar_cold_branch": cold_branch, "compcert_sail": compiler,
            "target_entry_observations": {name: ENTRY_OBSERVATION for _, name in COMPILER_PROGRAMS}
            if available else None}


def _compiler_fixture(directory: Path, files: dict[str, object], trace_lines: list[str]) -> list[dict[str, object]]:
    programs: list[dict[str, object]] = []
    compiler, simulator, profile = (cast("dict[str, str]", files[key])["path"]
                                   for key in ("ccomp", "simulator", "profile"))
    command = [compiler, "-ftest-typed", "-dclight"]
    for code, name in COMPILER_PROGRAMS:
        fresh, interpreted = directory / name, directory / f"{name}.interp"
        fresh.mkdir(exist_ok=True)
        interpreted.mkdir(exist_ok=True)
        source, unit, interp_unit = directory / f"{name}.c", fresh / f"{name}.i", interpreted / f"{name}.i"
        for path in (source, unit, interp_unit):
            path.write_bytes(_compiler_source(code))
        assembly, elf = fresh / f"{name}.s", directory / f"{name}.elf"
        assembly.write_bytes(f".text\n.globl main\nmain:\nli a0, {code}\nret\n".encode())
        refused, image_bytes = slice_harness.cd.assemble(assembly.read_text(encoding="utf-8"), name, elf)
        ensure(not refused, "independent compiler receipt image did not assemble")
        stages = (
            (fresh / f"{name}.preprocess.log", [*command, "-E", source.name, "-o", str(unit)], directory, ""),
            (fresh / f"{name}.compile.log", [*command, "-S", unit.name, "-o", assembly.name], fresh, ""),
            (interpreted / f"{name}.interpret.log", [*command, "-interp", interp_unit.name], interpreted,
             f"Time 42: program terminated (exit code = {code})\n"),
            (directory / f"{name}.sail.log",
             [simulator, "--config", profile, "--trace-commit", "--inst-limit", "1000000",
              "--terminal-log", str(directory / f"{name}.term"), str(elf)], None,
             "\n".join(trace_lines) + ("\nSUCCESS\n" if code == 0 else f"\nFAILURE: {code} (0x{code:08x})\n")),
        )
        processes: list[dict[str, object]] = []
        for log, argv, working, stdout in stages:
            returncode = code if "-interp" in argv else int(code != 0 and working is None)
            stderr = "diagnostic \u03bb\n"
            raw = (stdout + stderr).encode()
            log.write_bytes(raw)
            process: dict[str, object] = {
                "command": argv, "returncode": returncode,
                "log": str(log), "log_sha256": hashlib.sha256(raw).hexdigest(),
                "stdout_bytes": len(stdout.encode()), "stdout_sha256": hashlib.sha256(stdout.encode()).hexdigest(),
                "stderr_bytes": len(stderr.encode()), "stderr_sha256": hashlib.sha256(stderr.encode()).hexdigest(),
            }
            if working is not None:
                process["cwd"] = str(working)
            processes.append(process)
        programs.append({"name": name, "expect": code, "image_bytes": image_bytes, "processes": processes,
                         "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                         "preprocessed_sha256": hashlib.sha256(unit.read_bytes()).hexdigest()})
    return programs


def _execution_variants(
    directory: Path, mutations: Iterable[str], *, available: bool = False,
) -> Iterator[tuple[str, dict[str, object], Callable[[Path], Path]]]:
    """Restore modified files and the original report between controls."""
    baseline = _execution_fixture(directory, available=available)
    originals: dict[Path, bytes] = {}

    def edit(path: Path) -> Path:
        if path not in originals:
            originals[path] = path.read_bytes()
        return path

    for mutation in mutations:
        yield mutation, copy.deepcopy(baseline), edit
        for path, raw in originals.items():
            path.write_bytes(raw)
        originals.clear()


def _proof_variants(
    root: Path, outputs: Path, mutations: Iterable[str],
) -> Iterator[tuple[str, dict[str, object], Callable[[Path], Path]]]:
    """Restore modified proof fixture files and the original report between controls."""
    baseline = _proof_fixture(root, outputs)
    originals: dict[Path, bytes | None] = {}

    def edit(path: Path) -> Path:
        if path not in originals:
            originals[path] = path.read_bytes() if path.exists() else None
        return path

    for mutation in mutations:
        yield mutation, copy.deepcopy(baseline), edit
        for path, raw in originals.items():
            if raw is None:
                path.unlink(missing_ok=True)
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
        originals.clear()


def _fixture_lowering(source: bytes, outputs: Path) -> dict[str, object]:
    return {"schema": 2, "integer_arithmetic_and_literals": [], "executable_signatures": [],
            "resolved_calls": [], "packet_return_paths": [], "partial_word_guards": [],
            "source_sha256": slice_harness._sha256(source),
            "syntax_sha256": "a" * 64, "gallina_sha256": slice_harness._sha256((outputs / "FirstSlice.v").read_bytes()),
            "lowered_c_sha256": slice_harness._sha256((outputs / "first_slice.c").read_bytes())}


def _proof_fixture(root: Path, outputs: Path, *, trusted: bool = False,
                   assumption_stderr: bytes = b"", lowered_c: bytes = b"retained first_slice.c") -> dict[str, object]:
    """Retain an independently assembled local proof report for binding-only checks."""
    labels = (
        "LawInhabitedByteCase", "LawAllocZeroedRead", "LawReadOverWriteSame", "LawReadOverWriteOther",
        "LawLoopFramePreservesDisjointSuffix", "LawFillAndFrame", "LawSliceMetadataAndRead",
        "LawReadOnlyAndInvalidate", "LawDisjointCopyAndFrame", "LawCapacityInvarianceSmall",
        "LawCapacityInvarianceLarge", "PrepareAndValidatePacket_restores_0_Base",
        "PrepareAndValidatePacket_restores_0_Length", "PrepareAndValidatePacket_restores_0_Tag",
        "PrepareAndValidatePacket_restores_0_PermRead", "PrepareAndValidatePacket_restores_0_PermWrite",
        *(f"PrepareAndValidatePacket_ensures_{index}" for index in range(10)),
        "LawSymbolicFillFrame",
        "ValidateEmptyPacketOk", "ValidateFullPacketOk",
        "ValidatePartialPacketScrubsStaleAndTrailingBytes", "RejectFramingShort", "RejectBadMagic",
        "RejectLengthOutOfBounds", "RejectChecksumScrubsDestinationAndRestores",
    )
    names = [f"holdfast_d{index}_{label}" for index, label in enumerate(labels)]
    module = "HoldFast_HoldFast_FirstSlice"
    axiom = f"holdfast_solver_{names[16]}"
    prefix = (f"(* holdfast-solver-trust: {names[16]} at 12:7; retained test residual *)\n"
              f"Axiom {axiom} : True.\n" if trusted else "")
    word_witness = "holdfast_word_12_17_0"
    gallina = f"Module {module}.\n" + prefix + "".join(
        f"Definition {name} : True := {axiom if trusted and index == 16 else 'I'}.\n"
        for index, name in enumerate(names)) + f"Lemma {word_witness} : True. Proof. exact I. Qed.\nEnd {module}.\n"
    names.append(word_witness)
    (outputs / "FirstSlice.v").write_text(gallina, encoding="utf-8")
    corruption = (
        "\nDefinition holdfast_corrupted_check : @Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool "
        "Corelib.Init.Datatypes.true Corelib.Init.Datatypes.false := "
        "@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.bool Corelib.Init.Datatypes.true.\n")
    (outputs / "FirstSliceCorrupted.v").write_bytes((gallina + corruption).encode())
    (outputs / "FirstSliceCorrupted.compile.log").write_bytes((
        f'File "./FirstSliceCorrupted.v", line {gallina.count(chr(10)) + 2}, characters 144-230:\n'
        'Error: The term "eq_refl true" has type "true = true"\n'
        'while it is expected to have type "true = false".\n').encode())
    (outputs / "FirstSliceAssumptions.v").write_text(
        solver_ledger.build_audit_script(
            "From HoldFastFirstSlice Require Import FirstSlice.",
            [f"FirstSlice.{module}.{name}" for name in names],
        ),
        encoding="utf-8",
    )
    assumption_stdout = (
        "".join(
            f"Axioms:\n{module}.{axiom} : True\n" if trusted and index == 16
            else "Closed under the global context\n" for index in range(len(names))
        )
        + f"{solver_ledger.STATEMENT_AUDIT_MARKER}\n"
        + f"     : {solver_ledger.STATEMENT_AUDIT_TYPE}\n"
        + "".join(f"{module}.{name}\n     : True\n" for name in names)
    ).encode("utf-8")
    _, statements_sha256 = solver_ledger.parse_full_audit(
        assumption_stdout.decode("utf-8"),
        len(names),
        module,
        solver_ledger.ledger(gallina),
    )
    (outputs / "FirstSlice.assumptions.log").write_bytes(assumption_stdout + assumption_stderr)
    for name in ("FirstSlice.vo", "FirstSliceAssumptions.vo"):
        (outputs / name).write_bytes(f"retained {name}".encode())
    (outputs / "first_slice.c").write_bytes(lowered_c)
    capacity_gallina = b"Definition capacity_fixture : True := I.\n"
    for stem in ("CapSmall", "CapLarge"):
        literal = "8usize" if stem == "CapSmall" else "1_000_000_000usize"
        (outputs / f"{stem}.hf").write_bytes(slice_harness._capacity_fixture(literal))
        (outputs / f"{stem}.v").write_bytes(capacity_gallina)
        (outputs / f"{stem}.vo").write_bytes(b"retained capacity proof")
    controls = outputs / "negative-controls"
    controls.mkdir(exist_ok=True)
    for control in slice_harness.NEGATIVE_CONTROLS:
        (controls / f"{control.name}.hf").write_bytes(control.source.encode())
    source = root / slice_harness.EXAMPLE
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_bytes(b"module HoldFast.FirstSlice;")
    first_slice_axioms = f"\n    HoldFastFirstSlice.FirstSlice.{module}.{axiom}" if trusted else " <none>"
    first_slice_summary = (
        "\nCONTEXT SUMMARY\n===============\n"
        "* Theory: Set is predicative\n"
        "* Theory: Rewrite rules are not allowed\n"
        f"* Axioms:{first_slice_axioms}\n"
        "* Constants/Inductives relying on type-in-type: <none>\n"
        "* Constants/Inductives relying on unsafe (co)fixpoints: <none>\n"
        "* Inductives whose positivity is assumed: <none>\n"
    ).encode()
    cap_summary = (
        b"\nCONTEXT SUMMARY\n===============\n"
        b"* Theory: Set is predicative\n"
        b"* Theory: Rewrite rules are not allowed\n"
        b"* Axioms: <none>\n"
        b"* Constants/Inductives relying on type-in-type: <none>\n"
        b"* Constants/Inductives relying on unsafe (co)fixpoints: <none>\n"
        b"* Inductives whose positivity is assumed: <none>\n"
    )
    (outputs / "FirstSlice.kernel.log").write_bytes(first_slice_summary)
    (outputs / "CapGate.kernel.log").write_bytes(cap_summary)
    commands = {
        "FirstSlice.compile.log": ["rocq", "c", "-q", "-R", str(outputs), "HoldFastFirstSlice", "FirstSlice.v"],
        "FirstSlice.assumptions.log": ["rocq", "c", "-q", "-R", str(outputs), "HoldFastFirstSlice", "FirstSliceAssumptions.v"],
        "FirstSlice.kernel.log": ["rocqchk", "-o", "-R", str(outputs), "HoldFastFirstSlice", "HoldFastFirstSlice.FirstSlice"],
        "CapSmall.compile.log": ["rocq", "c", "-q", "-R", str(outputs), "HoldFastFirstSlice", "CapSmall.v"],
        "CapLarge.compile.log": ["rocq", "c", "-q", "-R", str(outputs), "HoldFastFirstSlice", "CapLarge.v"],
        "CapGate.kernel.log": ["rocqchk", "-o", "-R", str(outputs), "HoldFastFirstSlice",
                               "HoldFastFirstSlice.CapSmall", "HoldFastFirstSlice.CapLarge"],
        "FirstSliceCorrupted.compile.log": ["rocq", "c", "-q", "-R", str(outputs), "HoldFastFirstSlice", "FirstSliceCorrupted.v"],
    }
    proof_records = {}
    for unit, proof_module, theorems in PACKET_PROOFS:
        proof_path = root / "tools/rocq" / f"{unit}.v"
        proof_path.parent.mkdir(parents=True, exist_ok=True)
        proof_source = (f"Module {proof_module}.\n" + "".join(
            f"Definition {name} : True := I.\n" for name in theorems
        ) + f"End {proof_module}.\n").encode()
        proof_path.write_bytes(proof_source)
        (outputs / proof_path.name).write_bytes(proof_source)
        query = f"{proof_module}Assumptions.v"
        (outputs / query).write_bytes(solver_ledger.build_audit_script(
            f"From HoldFastFirstSlice Require Import {unit}.",
            [f"{unit}.{proof_module}.{name}" for name in theorems],
        ).encode())
        statements = "".join(f"{proof_module}.{name}\n     : True\n" for name in theorems)
        (outputs / f"{proof_module}.assumptions.log").write_bytes((
            "Closed under the global context\n" * len(theorems)
            + f"{solver_ledger.STATEMENT_AUDIT_MARKER}\n     : {solver_ledger.STATEMENT_AUDIT_TYPE}\n"
            + statements
        ).encode())
        (outputs / f"{proof_module}.kernel.log").write_bytes(
            first_slice_summary if unit == "packet_source_correspondence" else cap_summary)
        for name in (f"{unit}.vo", f"{query}o"):
            (outputs / name).write_bytes(f"retained {name}".encode())
        logical_root = ["-R", str(outputs), "HoldFastFirstSlice"]
        commands.update({
            f"{proof_module}.compile.log": ["rocq", "c", "-q", *logical_root, proof_path.name],
            f"{proof_module}.assumptions.log": ["rocq", "c", "-q", *logical_root, query],
            f"{proof_module}.kernel.log": ["rocqchk", "-o", *logical_root, f"HoldFastFirstSlice.{unit}"],
        })
        proof_records[unit] = {"theorems": list(theorems), "statements_sha256": hashlib.sha256(statements.encode()).hexdigest()}
    steps: list[dict[str, object]] = []
    for name, command in commands.items():
        log = outputs / name
        if not log.is_file():
            log.write_bytes(b"independent retained transcript")
        refused = name == "FirstSliceCorrupted.compile.log"
        stdout = assumption_stdout if name == "FirstSlice.assumptions.log" else log.read_bytes()
        stderr = assumption_stderr if name == "FirstSlice.assumptions.log" else b""
        row: dict[str, object] = {
            "command": ["opam", "exec", "--switch", slice_harness.proofenv.ROCQ_SWITCH, "--", *command],
            "cwd": str(outputs), "returncode": 1 if refused else 0,
            "log": str(log), "log_sha256": slice_harness._sha256(log.read_bytes()),
            "stdout_bytes": len(stdout), "stdout_sha256": slice_harness._sha256(stdout),
            "stderr_bytes": len(stderr), "stderr_sha256": slice_harness._sha256(stderr),
        }
        if refused:
            row["expected_refusal"] = True
        steps.append(row)
    report: dict[str, object] = {
        "steps": steps, "accepted": not trusted, "kernel_checked": not trusted,
        "capacity_invariance": {"small_capacity": "8usize", "large_capacity": "1_000_000_000usize",
                                "obligation_count": 9, "work_steps": 14, "reduction_steps": 0,
                                "gallina_bytes": len(capacity_gallina), "kernel_checked": True},
        "negative_controls_count": len(slice_harness.NEGATIVE_CONTROLS),
        "negative_controls": [
            {"name": control.name, "parsed_surface": True, "category": control.expected_kind,
             "line": control.expected_location[0], "column": control.expected_location[1],
             "message": control.expected_substring}
            for control in slice_harness.NEGATIVE_CONTROLS],
        "proof_corruption_refused": True, "assumption_exports_count": len(names),
        "statements_sha256": statements_sha256,
        **proof_records,
        "solver_trusted_count": int(trusted),
        "solver_trusted_axioms": [f"{module}.{axiom}"] if trusted else [],
        "inventory": {**slice_harness.build_foundation_inventory(), "solver_trusted_obligations": [
            {"export": names[16], "axiom": axiom, "line": 12, "column": 7,
             "reason": "retained test residual"}] if trusted else [],
            "global_assumptions": "1 solver-trusted axioms; no other assumptions" if trusted
            else "Closed under the global context (0 axioms)"},
    }
    for field, path in (("source", source), ("gallina", outputs / "FirstSlice.v"),
                         ("lowered_c", outputs / "first_slice.c")):
        report[field] = str(path)
        report[f"{field}_sha256"] = slice_harness._sha256(path.read_bytes())
    report["lowering_provenance"] = _fixture_lowering(source.read_bytes(), outputs)
    return report


def _source_inventory() -> None:
    inputs = slice_harness._inputs(TOOLS.parent)
    expected = {slice_harness.EXAMPLE, "tools/generated/dialect-table.json",
                "tools/cheriasm-pin.json", "tools/cheriasm/asm.py", "tools/cheriasm/dialect.py",
                "tools/cheriasm/image.py", "tools/cheriasm/__init__.py", "tools/cheriasm/pin.py",
                "tools/cheriasm/__main__.py", "tools/cheriasm/py.typed",
                "tools/toolchain/elaborate.py", "tools/toolchain/solver_ledger.py",
                "tools/toolchain/first_slice.py", "tools/toolchain/jsonutil.py",
                "tools/rocq/graded_core.v", "tools/rocq/graded_core_source.v", "tools/rocq/packet_span_layout.v",
                "tools/rocq/packet_source_correspondence.v",
                "tools/toolchain/source.py", "tools/opam/rocq.lock", "tools/uv.lock"}
    ensure(expected <= inputs.keys(), "receipt omitted a source, data or dependency input")
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-inputs-") as temporary:
        root = Path(temporary)
        for name in inputs:
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((TOOLS.parent / name).read_bytes() if name.startswith("tools/cheriasm") else name.encode())
        before = slice_harness._inputs(root)
        pin, table = "tools/cheriasm-pin.json", "tools/generated/dialect-table.json"
        package = {f"tools/cheriasm/{name}": sha for name, sha in json.loads((root / pin).read_bytes())["files"].items()}
        closure = {path: sha for path, sha in before.items() if not path.startswith("tools/cheriasm/")}
        ensure(before == closure | package, "receipt did not map exactly the external files in the committed pin")
        slice_harness.verify_committed_inputs(root, before, closure)
        for name in (*package, pin, table):
            omitted = before.copy()
            del omitted[name]
            for changed in (omitted, {**before, name: "0" * 64}):
                with raises(ValueError, msg=f"accepted missing or stale packet input {name}"):
                    slice_harness.verify_committed_inputs(root, changed, closure)
        for name in ("tools/cheriasm/other.py", "tools/cheriasm/../asm.py", "tools/toolchain/untracked.py"):
            with raises(ValueError, msg=f"accepted unexpected packet input {name}"):
                slice_harness.verify_committed_inputs(root, {**before, name: "0" * 64}, closure)
        with raises(ValueError, msg="accepted a tracked copy of the external assembler"):
            slice_harness.verify_committed_inputs(root, before, closure | package)
        raw = (root / pin).read_bytes()
        (root / pin).write_bytes(raw + b"\n")
        with raises(ValueError, msg="accepted changed pin bytes with the same parsed inventory"):
            slice_harness.verify_committed_inputs(root, before, closure)
        (root / pin).write_bytes(raw)
        (root / "tools/toolchain/solver_ledger.py").write_bytes(b"changed audit")
        after = slice_harness._inputs(root)
        ensure(before != after, "changed assumption audit preserved receipt identity")
        (root / "tools/toolchain/new_semantics.py").write_bytes(b"new semantic dependency")
        ensure("tools/toolchain/new_semantics.py" in slice_harness._inputs(root),
               "new producer module escaped the input inventory")
        (root / slice_harness.EXAMPLE).unlink()
        with raises(OSError, msg="missing source produced a complete inventory"):
            slice_harness._inputs(root)
        (root / slice_harness.EXAMPLE).write_bytes(b"restored")
        (root / "tools/cheriasm/asm.py").write_bytes(b"changed assembler")
        with raises(ValueError, msg="accepted cache drift after receipt verification"):
            slice_harness.verify_committed_inputs(root, before, closure)
        with raises(ValueError, msg="receipt accepted an assembler outside its pin"):
            slice_harness._inputs(root)


def _publication_freshness() -> None:
    for mutation in ("none", "source", "revision", "execution", "prover", "runtime", "parser", "failure",
                     "source_output", "gallina_output", "lowered_c_output", "object_output",
                     "layout_snapshot", "layout_output", "classifier_snapshot", "classifier_output",
                     "deleted_object", "metadata", "new_probe_log"):
        with tempfile.TemporaryDirectory(prefix="holdfast-slice-publication-") as temporary, ExitStack() as stack:
            root = Path(temporary)
            latest = root / "qualification.json"
            latest.write_text('{"status":"passed","stale":true}', encoding="utf-8")
            parser_receipt: dict[str, object] = {"toolchain": {"menhir": "locked"}}
            compiled = slice_harness.holdfast_parser.Build(root, root / "parser", parser_receipt)
            produced: dict[str, Path] = {}
            stack.enter_context(patch.object(slice_harness, "_work_root", return_value=root))
            source_inputs = {"source": "old", "tools/rocq/packet_span_layout.v": slice_harness._sha256(b"checked layout"),
                             "tools/rocq/packet_source_correspondence.v": slice_harness._sha256(b"checked classifier")}
            for name, original in (("_inputs", source_inputs), ("_revision", "a" * 40),
                                   ("_execution_inputs", {"simulator": "old"})):
                changed = {**source_inputs, "source": "new"} if name == "_inputs" else (
                    "b" * 40 if name == "_revision" else {"simulator": "new"})
                subject = {"_inputs": "source", "_revision": "revision", "_execution_inputs": "execution"}[name]
                stack.enter_context(patch.object(slice_harness, name,
                                                  side_effect=[original, changed if mutation == subject else original]))
            def probe(_root: Path, directory: Path, _steps: list[dict[str, object]], *,
                      case: str = mutation, paths: dict[str, Path] = produced) -> dict[str, object]:
                if paths:
                    if case.endswith("_output"):
                        paths[case.removesuffix("_output")].write_bytes(b"changed after producer")
                    elif case == "deleted_object":
                        paths["object"].unlink()
                    elif case == "new_probe_log":
                        (directory / "late-probe.log").write_bytes(b"independent final probe")
                return {"changed": True} if case == "prover" and paths else {}

            stack.enter_context(patch.object(slice_harness.replay, "_toolchain", side_effect=probe))
            stack.enter_context(patch.object(slice_harness.replay, "_runtime",
                                              side_effect=[{}, {"changed": True} if mutation == "runtime" else {}]))
            stack.enter_context(patch.object(slice_harness.holdfast_parser, "build", return_value=compiled))
            stack.enter_context(patch.object(slice_harness.holdfast_parser, "_toolchain", return_value={"menhir": "locked"}))
            stack.enter_context(patch.object(slice_harness.replay, "_parser_outputs", return_value={"parser": "old"}))

            def run(_root: Path, directory: Path, _steps: list[dict[str, object]],
                    _compiler: Path | None, _compiled: object, _timing: object = None, *, case: str = mutation,
                    receipt: dict[str, object] = parser_receipt,
                    paths: dict[str, Path] = produced) -> dict[str, object]:
                paths.update(source=directory / "source.hf", gallina=directory / "FirstSlice.v",
                             lowered_c=directory / "first_slice.c", object=directory / "FirstSlice.vo",
                             layout=directory / "packet_span_layout.v", classifier=directory / "packet_source_correspondence.v")
                for name, path in paths.items():
                    path.write_bytes(f"checked {name}".encode())
                if case.endswith("_snapshot"):
                    paths[case.removesuffix("_snapshot")].write_bytes(b"proof from another source")
                if case == "parser":
                    receipt["toolchain"] = {"menhir": "changed"}
                if case == "failure":
                    raise ValueError("native producer refused")
                report: dict[str, object] = {"status": "passed", "kernel_checked": True, "accepted": True}
                for field in ("source", "gallina", "lowered_c"):
                    report[field] = str(paths[field])
                    report[f"{field}_sha256"] = slice_harness._sha256(paths[field].read_bytes())
                if case == "metadata":
                    report["gallina_sha256"] = "0" * 64
                return report

            stack.enter_context(patch.object(slice_harness, "_qualify_attempt", side_effect=run))
            try:
                report = slice_harness.qualify(root)
            except ValueError as error:
                ensure(mutation not in {"none", "new_probe_log"}, f"unchanged producer failed: {error}")
                ensure(not latest.exists(), "failed attempt preserved a stale passing receipt")
                journals = list(root.glob("slice-*/attempt.json"))
                ensure(len(journals) == 1, "failed producer lost its attempt journal")
                row = json.loads(journals[0].read_text(encoding="utf-8"))
                ensure(row["status"] == "failed" and not row["kernel_checked"] and not row["accepted"],
                       "failed producer retained source-proof acceptance")
            else:
                ensure(mutation in {"none", "new_probe_log"}, f"{mutation} changed without withdrawing acceptance")
                ensure(report["schema"] == 2 and report["status"] == "passed" and latest.is_file(),
                       "unchanged local producer did not publish")
                ensure(not report["artifact_accepted"] and not report["source_correspondence"]
                       and not report["production_admission"] and not report["full_machine_refinement_closed"],
                       "local proof producer claimed complete release evidence")
                ensure(bool(report["artifacts_sha256"]), "passing receipt omitted retained outputs")
                if mutation == "new_probe_log":
                    ensure(str(produced["source"].parent / "late-probe.log") in
                           cast("dict[str, str]", report["artifacts_sha256"]),
                           "final probe log was omitted from the retained inventory")


@patch("toolchain.env.typed_ccomp_flag", new=lambda: "-ftest-typed")
def _binding_checks() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-bindings-") as temporary, ExitStack() as stack:
        root = Path(temporary)
        outputs = root / "slice-fixture"
        outputs.mkdir()
        artifact = outputs / "FirstSlice.vo"
        artifact.write_bytes(b"checked library")
        parser = root / "build-fixture"
        parser.mkdir()
        for name in (*slice_harness.holdfast_parser.GENERATED, "holdfast-parser"):
            (parser / name).write_bytes(name.encode())
        parser_hashes = {name: slice_harness._sha256((parser / name).read_bytes())
                         for name in (*slice_harness.holdfast_parser.GENERATED, "holdfast-parser")}
        source_inputs = {"source": "old"}
        execution_fixture = _execution_fixture(outputs, available=True)
        execution = execution_fixture["execution_inputs"]
        report: dict[str, object] = {
            "schema": 2, "scope": "holdfast-first-slice-qualification", "status": "passed",
            "artifact_accepted": False, "source_correspondence": False,
            "production_admission": False, "full_machine_refinement_closed": False,
            "inputs": source_inputs, "producer_revision": "a" * 40,
            **execution_fixture, "toolchain": {}, "runtime": {},
            "parser": {"directory": str(parser), "generated_sha256": parser_hashes,
                       "inputs": {}, "toolchain": {}, "runtime_sha256": "runtime"},
            "parser_outputs": parser_hashes, "directory": str(outputs),
            **_proof_fixture(root, outputs, lowered_c=_compiler_source(0)),
            "artifacts_sha256": slice_harness._artifacts(outputs),
        }
        receipt = root / "receipt.json"
        stack.enter_context(patch.object(slice_harness, "_inputs", return_value=source_inputs))
        stack.enter_context(patch.object(slice_harness, "_revision", return_value="a" * 40))
        stack.enter_context(patch.object(slice_harness, "_execution_inputs", return_value=execution))
        stack.enter_context(patch.object(slice_harness, "_work_root", return_value=root))
        stack.enter_context(patch.object(slice_harness.holdfast_parser, "_inputs", return_value={}))
        stack.enter_context(patch.object(slice_harness.holdfast_parser.native_runtime, "parser_digest", return_value="runtime"))
        stack.enter_context(patch.object(slice_harness.holdfast_parser, "_toolchain", return_value={}))
        stack.enter_context(patch.object(slice_harness.holdfast_parser, "_work_root", return_value=root))
        stack.enter_context(patch.object(slice_harness.replay, "_toolchain", return_value={}))
        stack.enter_context(patch.object(slice_harness.replay, "_runtime", return_value={}))
        stack.enter_context(patch.object(slice_harness.packet_entry, "observe", return_value=ENTRY_OBSERVATION))

        expected_sources = {name: hashlib.sha256(_compiler_source(code)).hexdigest()
                            for code, name in COMPILER_PROGRAMS}
        component_digest = hashlib.sha256(b"checked protected component").hexdigest()

        def reconstruct(_root: Path, *, compiler_available: bool) -> tuple[dict[str, object], dict[str, str], str | None]:
            provenance = _fixture_lowering((_root / slice_harness.EXAMPLE).read_bytes(), outputs)
            if compiler_available:
                return provenance, expected_sources, component_digest
            return provenance, {}, None

        stack.enter_context(patch.object(slice_harness, "_reconstruct_lowering", side_effect=reconstruct))

        def write(value: object) -> None:
            receipt.write_text(json.dumps(value), encoding="utf-8")

        write(report)
        result = slice_harness.verify_bindings(root, receipt)
        ensure(result["status"] == "matched" and not result["proof_replayed"]
               and not result["artifact_accepted"] and not result["production_admission"],
               "binding check claimed fresh proof or admission authority")
        ensure(result["protected_component_sha256"] == component_digest,
               "binding check lost the reconstructed protected component identity")
        ensure(result["source_proof_audit"] == {
            key: report[key] for key in ("assumption_exports_count", "statements_sha256", "solver_trusted_count",
                                        "packet_span_layout", "packet_source_correspondence")
        }, "binding check lost the retained proof audit")
        claims = cast("dict[str, str]", result["missing_deployed_evidence"])
        ensure(set(claims) == {"packet_functional_result", "returned_view_authority", "entry_descriptor_validity"}
               and all("exact admitted image and entry point" in requirement for requirement in claims.values())
               and "both borrowed descriptors before the first metadata read" in claims["entry_descriptor_validity"]
               and "read-only destination view" in claims["returned_view_authority"],
               "matched development receipt lost a missing target claim")
        packet_blockers = {
            "Q25am": ("machine-logic", "qualified canonical Sail term"),
            "Q25an": ("concrete-resources", "returned-view laws"),
            "Q25as": ("core-soundness", "all-exit restoration"),
            "Q25at": ("core-frontend", "exact validator SourcePackage", "frontend erasure"),
            "Q25ao": ("retained-compiler", "Clight and purecap ABI"),
            "Q25ap": ("context-preservation", "before the first metadata read"),
            "Q25aq": ("artifact-admission", "scalar-profile control on the release image"),
        }
        inventory = cast("dict[str, object]", report["inventory"])
        blockers = cast("dict[str, str]", inventory["blocking_dependencies"])
        for item, evidence in packet_blockers.items():
            requirement = blockers.get(item, "")
            ensure("validator" in requirement and all(fragment in requirement for fragment in evidence),
                   f"receipt omitted the validator-specific dependency for {item}")

        missing_frontend = copy.deepcopy(report)
        inventory = cast("dict[str, object]", missing_frontend["inventory"])
        del cast("dict[str, str]", inventory["blocking_dependencies"])["Q25at"]
        write(missing_frontend)
        with raises(ValueError, msg="receipt missing checked frontend correspondence matched") as raised:
            slice_harness.verify_bindings(root, receipt)
        ensure("foundation inventory" in str(raised.exception),
               "frontend correspondence omission reached the wrong refusal")

        missing_descriptor = copy.deepcopy(report)
        inventory = cast("dict[str, object]", missing_descriptor["inventory"])
        del cast("dict[str, object]", inventory["missing_deployed_evidence"])["entry_descriptor_validity"]
        write(missing_descriptor)
        with raises(ValueError, msg="missing pre-metadata descriptor claim retained a matching receipt") as raised:
            slice_harness.verify_bindings(root, receipt)
        ensure("lacks exact-image evidence" in str(raised.exception)
               and "entry_descriptor_validity" in str(raised.exception),
               "descriptor validity omission reached the wrong refusal")
        changed_entries = copy.deepcopy(report)
        changed_entries["target_entry_observations"] = {}
        write(changed_entries)
        with raises(ValueError, msg="substituted entry observations retained a matching receipt") as entry_error:
            slice_harness.verify_bindings(root, receipt)
        ensure("target entry observations differ" in str(entry_error.exception),
               "entry substitution reached the wrong refusal")
        host_substitution = copy.deepcopy(report)
        inventory = cast("dict[str, object]", host_substitution["inventory"])
        cast("dict[str, object]", inventory["missing_deployed_evidence"])["returned_view_authority"] = (
            "packet 56 02 6B 01 11 22\n"
            "before CC CC CC CC CC CC CC CC A5\n"
            "Ok copied=2 offset=4 length=2 read=1 write=0\n"
            "payload 11 22\n"
            "after  56 02 6B 01 11 22 00 00 A5\n"
        )
        write(host_substitution)
        with raises(ValueError, msg="host packet observation supplied exact-image view authority") as raised:
            slice_harness.verify_bindings(root, receipt)
        ensure("lacks exact-image evidence" in str(raised.exception)
               and "returned_view_authority" in str(raised.exception),
               "host evidence substitution lost its missing target claim")
        for field, changed in (("blocking_dependencies", {}), ("unrun_or_pending_checks", []),
                               ("carrier_laws", []), ("validator_contract_obligations", []),
                               ("scenario_theorems", []), ("carrier_representation", "different carrier")):
            damaged = copy.deepcopy(report)
            cast("dict[str, object]", damaged["inventory"])[field] = changed
            write(damaged)
            with raises(ValueError, msg=f"changed foundation inventory field {field} was accepted") as raised:
                slice_harness.verify_bindings(root, receipt)
            ensure("foundation inventory" in str(raised.exception),
                   "changed foundation inventory lost its binding diagnostic")
        for key, replacement in (
            ("integer_arithmetic_and_literals",
             [{"kind": "assignment", "operation": "-", "width": "u8", "span": [0, 1], "c_expression": "(a - b)"}]),
            ("executable_signatures", [{"name": "PrepareAndValidatePacket", "span": [0, 1]}]),
            ("resolved_calls", [{"caller": "PrepareAndValidatePacket", "callee": "CopyPacketToDst"}]),
            ("packet_return_paths", [{"span": [0, 1], "outcome": "Ok", "observed_inputs": ["pkt"]}]),
            ("partial_word_guards", [{"declaration": "PrepareAndValidatePacket", "guard_theorems": ["Tampered"]}]),
        ):
            changed_map = copy.deepcopy(report)
            cast("dict[str, object]", changed_map["lowering_provenance"])[key] = replacement
            write(changed_map)
            with raises(ValueError,
                        msg=f"substituted {key} provenance retained a matching receipt") as raised:
                slice_harness.verify_bindings(root, receipt)
            ensure("packet lowering" in str(raised.exception), f"changed {key} lost its binding diagnostic")
        substituted = copy.deepcopy(report)
        changed_source = outputs / "perturbed-full-view-origin.c"
        previous = changed_source.read_bytes()
        changed_source.write_bytes(_compiler_source(6) + b"/* substituted compiler driver */\n")
        compiler = cast("dict[str, object]", substituted["compcert_sail"])
        programs = cast("list[dict[str, object]]", compiler["programs"])
        next(program for program in programs if program["name"] == changed_source.stem)["source_sha256"] = (
            hashlib.sha256(changed_source.read_bytes()).hexdigest()
        )
        substituted["artifacts_sha256"] = slice_harness._artifacts(outputs)
        write(substituted)
        try:
            with raises(ValueError, msg="a rehashed compiler control was treated as the expected lowering") as raised:
                slice_harness.verify_bindings(root, receipt)
            ensure(f"retained compiler source {changed_source.name} differs from the checked lowering"
                   in str(raised.exception), "substituted compiler control lost its source-binding diagnostic")
        finally:
            changed_source.write_bytes(previous)

        write(report)
        for owner, field, original, changed in (
                (slice_harness, "_inputs", source_inputs, {"source": "changed during probes"}),
                (slice_harness, "_revision", "a" * 40, "b" * 40),
                (slice_harness, "_execution_inputs", execution, {"files": {}, "changed": True}),
                (slice_harness.holdfast_parser, "_inputs", {}, {"source": "changed parser"}),
                (slice_harness.holdfast_parser, "_toolchain", {}, {"menhir": "changed generator"})):
            with (
                patch.object(owner, field, side_effect=[original, changed]),
                raises(ValueError, msg=f"{field} changed during binding checks without refusal"),
            ):
                slice_harness.verify_bindings(root, receipt)
        for mutation in ("artifact", "parser", "receipt"):
            target = {"artifact": artifact, "parser": parser / "holdfast-parser", "receipt": receipt}[mutation]
            before = target.read_bytes()

            def change_during_probe(_directory: Path, _steps: list[dict[str, object]], *,
                                    path: Path = target) -> dict[str, object]:
                path.write_bytes(b"changed during final runtime probe")
                return {}

            with patch.object(slice_harness.replay, "_runtime", side_effect=change_during_probe):
                try:
                    slice_harness.verify_bindings(root, receipt)
                except ValueError:
                    pass
                else:
                    raise AssertionError(f"{mutation} changed during final probes without refusal")
                finally:
                    target.write_bytes(before)
        for field, changed in (("schema", True), ("status", "skipped"), ("status", "failed"),
                               ("producer_revision", "b" * 40), ("inputs", {}),
                               ("artifact_accepted", True), ("source_correspondence", True),
                               ("execution_inputs", None), ("parser", {}),
                               ("artifacts_sha256", {}), ("directory", str(root)),
                               ("runtime", {"changed": True}),
                               ("source", str(outputs / "FirstSlice.v")),
                               ("source_sha256", "0" * 64), ("gallina", str(artifact)),
                               ("lowered_c_sha256", "0" * 64), ("steps", []),
                               ("steps", [None]), ("accepted", False), ("kernel_checked", False),
                               ("solver_trusted_count", True), ("solver_trusted_axioms", ["invented"]),
                               ("assumption_exports_count", 0), ("inventory", {}),
                               ("capacity_invariance", {}), ("negative_controls", []),
                               ("negative_controls_count", 0),
                               ("purecap_cheri_runs", {}), ("compcert_sail", {"available": True}),
                               ("proof_corruption_refused", False)):
            damaged = copy.deepcopy(report)
            damaged[field] = changed
            write(damaged)
            with raises((ValueError, TypeError, OSError), msg=f"changed {field} was accepted"):
                slice_harness.verify_bindings(root, receipt)
        for field, changed in (("command", ["rocqchk", "another.subject"]),
                               ("cwd", str(root)), ("returncode", True), ("returncode", 0),
                               ("expected_refusal", False), ("log_sha256", "0" * 64),
                               ("log", str(root / "outside.log"))):
            damaged = copy.deepcopy(report)
            steps = cast("list[dict[str, object]]", damaged["steps"])
            next(step for step in steps if step["log"] == str(outputs / "FirstSliceCorrupted.compile.log"))[field] = changed
            write(damaged)
            with raises((ValueError, TypeError, OSError), msg=f"changed process {field} was accepted"):
                slice_harness.verify_bindings(root, receipt)
        write(report)
        for path in (artifact, parser / "holdfast-parser"):
            before = path.read_bytes()
            for payload in (b"replacement bytes", None):
                if payload is None:
                    path.unlink()
                else:
                    path.write_bytes(payload)
                with raises((ValueError, OSError), msg="changed or missing producer output was accepted"):
                    slice_harness.verify_bindings(root, receipt)
                path.write_bytes(before)
        for raw in (b'{"schema":2,"schema":2}', b"[" * 2_000 + b"]" * 2_000, b"{}\xff"):
            receipt.write_bytes(raw)
            with raises(ValueError, msg="malformed receipt was accepted"):
                slice_harness.verify_bindings(root, receipt)
        with patch.object(slice_harness, "RECEIPT_BYTES", 4):
            receipt.write_bytes(b" " * 5)
            with raises(ValueError, msg="oversized receipt was accepted") as raised:
                slice_harness.verify_bindings(root, receipt)
            ensure("size bound" in str(raised.exception), "oversized receipt lost its bounded refusal")
        trusted_report = {**report, **_proof_fixture(root, outputs, trusted=True, lowered_c=_compiler_source(0)),
                          "artifacts_sha256": slice_harness._artifacts(outputs)}
        write(trusted_report)
        ensure(slice_harness.verify_bindings(root, receipt)["status"] == "matched",
               "binding-only check refused honestly reported source residuals")
        for field, changed in (("accepted", True), ("kernel_checked", True),
                               ("solver_trusted_count", 0), ("solver_trusted_axioms", [])):
            damaged = copy.deepcopy(trusted_report)
            damaged[field] = changed
            write(damaged)
            with raises(ValueError, msg=f"solver-trusted report promoted by changing {field}"):
                slice_harness.verify_bindings(root, receipt)


def _retained_coverage() -> None:
    mutations = (
        "missing-export",
        "audit-query",
        "audit-log",
        "missing-library",
        "unledgered-axiom",
        "tampered-statements-digest",
        "unsafe-rocqchk-context",
    )
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-proof-coverage-") as temporary:
        root = Path(temporary)
        outputs = root / "slice-fixture"
        outputs.mkdir()
        for mutation, report, edit in _proof_variants(root, outputs, mutations):
            if mutation == "missing-export":
                path = edit(outputs / "FirstSlice.v")
                path.write_text(path.read_text(encoding="utf-8").replace("RejectBadMagic", "SkippedError"),
                                encoding="utf-8")
                report["gallina_sha256"] = slice_harness._sha256(path.read_bytes())
            elif mutation == "audit-query":
                edit(outputs / "FirstSliceAssumptions.v").write_bytes(b"Print Assumptions I.\n")
            elif mutation == "audit-log":
                edit(outputs / "FirstSlice.assumptions.log").write_bytes(b"Closed under the global context\n")
            elif mutation == "missing-library":
                edit(outputs / "FirstSlice.vo").unlink()
            elif mutation == "tampered-statements-digest":
                report["statements_sha256"] = "0" * 64
            elif mutation == "unsafe-rocqchk-context":
                klog = edit(outputs / "FirstSlice.kernel.log")
                bad_klog = klog.read_text(encoding="utf-8").replace(
                    "unsafe (co)fixpoints: <none>",
                    "unsafe (co)fixpoints:\n    Bad.loop",
                )
                klog.write_bytes(bad_klog.encode("utf-8"))
                for step in cast("list[dict[str, object]]", report["steps"]):
                    if Path(str(step["log"])).name == "FirstSlice.kernel.log":
                        step["log_sha256"] = slice_harness._sha256(klog.read_bytes())
                        step.update(slice_harness._stream_identity(bad_klog, ""))
            else:
                path = edit(outputs / "FirstSlice.v")
                path.write_text(path.read_text(encoding="utf-8") + "Axiom hidden : False.\n", encoding="utf-8")
                report["gallina_sha256"] = slice_harness._sha256(path.read_bytes())
            artifacts: dict[str, object] = dict(slice_harness._artifacts(outputs))
            with raises(ValueError, msg=f"rehashed {mutation} concealed incomplete local proof coverage"):
                slice_harness._verify_retained_proof(root, report, outputs, artifacts)


def _packet_proof_coverage() -> None:
    for unit, module, theorems in PACKET_PROOFS:
        _check_packet_proof_controls(unit, module, theorems)


def _check_packet_proof_controls(unit: str, module: str, theorems: tuple[str, ...]) -> None:
    mutations = ("source", "object", "query", "theorem-coverage", "statement-digest", "audit-axiom",
                 "audit-statement", "audit-module", "kernel-axiom", "kernel-command", "missing-pass")
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-packet-proof-") as temporary:
        root = Path(temporary)
        outputs = root / "slice-fixture"
        outputs.mkdir()
        for mutation, report, edit in _proof_variants(root, outputs, mutations):
            proof = cast("dict[str, object]", report[unit])
            steps = cast("list[dict[str, object]]", report["steps"])
            audit_log = outputs / f"{module}.assumptions.log"
            kernel_log = outputs / f"{module}.kernel.log"
            if mutation == "source":
                edit(outputs / f"{unit}.v").write_bytes(b"Definition other := 0.\n")
            elif mutation == "object":
                edit(outputs / f"{unit}.vo").unlink()
            elif mutation == "query":
                query = edit(outputs / f"{module}Assumptions.v")
                query.write_bytes(query.read_bytes().replace(theorems[0].encode(), theorems[1].encode()))
            elif mutation == "theorem-coverage":
                proof["theorems"] = list(theorems[:-1])
            elif mutation == "statement-digest":
                proof["statements_sha256"] = "0" * 64
            elif mutation in {"audit-axiom", "audit-statement", "audit-module", "kernel-axiom"}:
                log = edit(kernel_log if mutation == "kernel-axiom" else audit_log)
                before, after = {
                    "audit-axiom": ("Closed under the global context", "Axioms:\nBad.unchecked : True"),
                    "audit-statement": (theorems[0], theorems[1]),
                    "audit-module": (f"{module}.{theorems[0]}", f"Other.{theorems[0]}"),
                    "kernel-axiom": ("Axioms: <none>", "Axioms:\n    Bad.unchecked"),
                }[mutation]
                changed = log.read_text(encoding="utf-8").replace(before, after, 1)
                log.write_bytes(changed.encode())
                step = next(row for row in steps if row["log"] == str(log))
                step.update(log_sha256=hashlib.sha256(log.read_bytes()).hexdigest(),
                            **slice_harness._stream_identity(changed, ""))
                if mutation in {"audit-statement", "audit-module"}:
                    _, digest = solver_ledger.parse_full_audit(changed, len(theorems), module, ())
                    proof["statements_sha256"] = digest
            elif mutation == "kernel-command":
                step = next(row for row in steps if row["log"] == str(kernel_log))
                cast("list[str]", step["command"])[-1] = "HoldFastFirstSlice.FirstSlice"
            else:
                report["steps"] = [step for step in steps if step["log"] != str(kernel_log)]
            with raises(ValueError, msg=f"rehashed {unit} {mutation} changed checked coverage"):
                slice_harness._verify_retained_proof(root, report, outputs, dict(slice_harness._artifacts(outputs)))


def _process_streams() -> None:
    warning = b"[WARNING] Running as root is not recommended\n"
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-streams-") as temporary:
        root = Path(temporary)
        outputs = root / "slice-fixture"
        outputs.mkdir()
        for trusted in (False, True):
            report = _proof_fixture(root, outputs, trusted=trusted, assumption_stderr=warning)
            artifacts: dict[str, object] = dict(slice_harness._artifacts(outputs))
            slice_harness._verify_retained_proof(root, report, outputs, artifacts)
            ensure((outputs / "FirstSlice.assumptions.log").read_bytes().endswith(warning),
                   "stderr warning was discarded from the retained transcript")
        report = _proof_fixture(root, outputs, assumption_stderr=warning)
        artifacts = dict(slice_harness._artifacts(outputs))
        for field, changed in (("stdout_bytes", True), ("stdout_bytes", -1), ("stdout_bytes", 0),
                               ("stdout_bytes", 100_000), ("stdout_sha256", "0" * 64),
                               ("stderr_bytes", True), ("stderr_bytes", -1), ("stderr_bytes", 0),
                               ("stderr_sha256", "0" * 64)):
            damaged = copy.deepcopy(report)
            rows = cast("list[dict[str, object]]", damaged["steps"])
            rows[1][field] = changed
            with raises(ValueError, msg=f"tampered assumption stream {field} was accepted"):
                slice_harness._verify_retained_proof(root, damaged, outputs, artifacts)
        for mutation in ("missing-stream-identity", "duplicate-observation", "warning-on-stdout"):
            damaged = copy.deepcopy(report)
            rows = cast("list[dict[str, object]]", damaged["steps"])
            if mutation == "missing-stream-identity":
                del rows[1]["stdout_sha256"]
            elif mutation == "duplicate-observation":
                rows.append(copy.deepcopy(rows[1]))
            else:
                raw = (outputs / "FirstSlice.assumptions.log").read_bytes()
                rows[1].update(stdout_bytes=len(raw), stdout_sha256=slice_harness._sha256(raw),
                               stderr_bytes=0, stderr_sha256=slice_harness._sha256(b""))
            with raises(ValueError, msg=f"{mutation} concealed malformed stdout or provenance"):
                slice_harness._verify_retained_proof(root, damaged, outputs, artifacts)
        stdout, stderr = "Closed under the global context\n", "diagnostic λ\n"
        command = ["independent-command"]
        completed = subprocess.CompletedProcess(command, 0, stdout, stderr)
        steps: list[dict[str, object]] = []
        log = outputs / "run.log"
        with patch.object(slice_harness.subprocess, "run", return_value=completed):
            result = slice_harness._run(command, outputs, log, steps)
        ensure(result == stdout and log.read_bytes() == (stdout + stderr).encode("utf-8"),
               "producer merged diagnostics into stdout or discarded retained bytes")
        ensure(steps[0]["stdout_bytes"] == len(stdout.encode("utf-8"))
               and steps[0]["stderr_bytes"] == len(stderr.encode("utf-8"))
               and steps[0]["stdout_sha256"] == slice_harness._sha256(stdout.encode("utf-8"))
               and steps[0]["stderr_sha256"] == slice_harness._sha256(stderr.encode("utf-8")),
               "producer stream identity uses character positions or another byte subject")
        probe_log = outputs / "runtime-config.log"
        probe_log.write_bytes(b"bound replay probe")
        probe: dict[str, object] = {
            "command": ["opam", "exec", "--switch", "fixture", "--", "rocq", "c", "-config"],
            "directory": str(outputs), "exit": 0, "status": "passed", "seconds": 0.001,
            "log": str(probe_log), "log_sha256": slice_harness._sha256(probe_log.read_bytes()),
        }
        report = _proof_fixture(root, outputs, assumption_stderr=warning)
        rows = cast("list[dict[str, object]]", report["steps"])
        rows.append(probe)
        artifacts = dict(slice_harness._artifacts(outputs))
        slice_harness._verify_retained_proof(root, report, outputs, artifacts)
        for field, changed in (("directory", str(root)), ("exit", True), ("exit", 1),
                               ("status", "skipped"), ("status", "failed"),
                               ("cwd", str(outputs)), ("returncode", 0)):
            damaged = copy.deepcopy(report)
            cast("list[dict[str, object]]", damaged["steps"])[-1][field] = changed
            with raises(ValueError, msg=f"malformed replay-probe {field} was accepted"):
                slice_harness._verify_retained_proof(root, damaged, outputs, artifacts)


def _corruption_control_subjects() -> None:
    mutations = ("none", "missing-source", "unrelated-source", "uncorrupted-source", "signal",
                 "accepted", "empty-diagnostic", "unrelated-file", "unrelated-line",
                 "syntax-error", "duplicate-error", "extra-unrelated-error")
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-corruption-subjects-") as temporary:
        root = Path(temporary)
        outputs = root / "slice-fixture"
        outputs.mkdir()
        for mutation, report, edit in _proof_variants(root, outputs, mutations):
            steps = cast("list[dict[str, object]]", report["steps"])
            source, log = outputs / "FirstSliceCorrupted.v", outputs / "FirstSliceCorrupted.compile.log"
            observation = next(step for step in steps if step["log"] == str(log))
            if mutation == "missing-source":
                edit(source).unlink()
            elif mutation == "unrelated-source":
                edit(source).write_bytes(b"Definition unrelated := 0.\n")
            elif mutation == "uncorrupted-source":
                edit(source).write_bytes((outputs / "FirstSlice.v").read_bytes())
            elif mutation in {"signal", "accepted"}:
                observation["returncode"] = -9 if mutation == "signal" else 0
            elif mutation != "none":
                diagnostic = log.read_bytes()
                if mutation == "empty-diagnostic":
                    diagnostic = b""
                elif mutation == "unrelated-file":
                    diagnostic = diagnostic.replace(b"FirstSliceCorrupted.v", b"MissingLibrary.v")
                elif mutation == "unrelated-line":
                    wrong_line = re.sub(rb", line [0-9]+,", b", line 1,", diagnostic, count=1)
                    ensure(wrong_line != diagnostic, "control did not change the reported proof line")
                    diagnostic = wrong_line
                elif mutation == "syntax-error":
                    diagnostic = diagnostic.split(b"Error:")[0] + b"Error: Syntax error.\n"
                elif mutation == "extra-unrelated-error":
                    diagnostic += b'File "./MissingLibrary.v", line 1, characters 0-1:\nError: Library missing.\n'
                else:
                    diagnostic += diagnostic
                edit(log).write_bytes(diagnostic)
                observation.update(log_sha256=slice_harness._sha256(diagnostic),
                                   stdout_bytes=len(diagnostic), stdout_sha256=slice_harness._sha256(diagnostic))
            artifacts: dict[str, object] = dict(slice_harness._artifacts(outputs))
            try:
                slice_harness._verify_retained_proof(root, report, outputs, artifacts)
            except ValueError as error:
                ensure(mutation != "none", f"intended type refusal was rejected: {error}")
            else:
                ensure(mutation == "none", f"{mutation} was mistaken for the intended proof corruption refusal")


def _control_coverage() -> None:
    mutations = ("none", "missing-capacity", "small-capacity", "large-capacity", "unchecked",
                 "boolean-metric", "negative-metric", "zero-obligations", "wrong-size",
                 "missing-capacity-object", "missing-capacity-source", "changed-capacity-source",
                 "missing-capacity-input", "changed-capacity-input", "swapped-capacity-inputs",
                 "missing-controls", "count", "boolean-count", "duplicate", "unknown",
                 "unparsed", "syntax-refusal", "wrong-reason", "bad-line", "bad-column", "wrong-line",
                 "wrong-column", "missing-control-source", "changed-control-source", "out-of-range-line",
                 "out-of-range-column")
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-control-coverage-") as temporary:
        root = Path(temporary)
        outputs = root / "slice-fixture"
        outputs.mkdir()
        clean_report: dict[str, object] = {}
        for mutation, report, edit in _proof_variants(root, outputs, mutations):
            if mutation == "none":
                clean_report = copy.deepcopy(report)
            capacity = cast("dict[str, object]", report["capacity_invariance"])
            rows = cast("list[dict[str, object]]", report["negative_controls"])
            if mutation == "missing-capacity":
                del report["capacity_invariance"]
            elif mutation in {"small-capacity", "large-capacity"}:
                capacity[mutation.replace("-", "_")] = "8usize" if mutation == "large-capacity" else "9usize"
            elif mutation == "unchecked":
                capacity["kernel_checked"] = False
            elif mutation in {"boolean-metric", "negative-metric", "zero-obligations"}:
                capacity["obligation_count"] = {"boolean-metric": True, "negative-metric": -1,
                                                "zero-obligations": 0}[mutation]
            elif mutation == "wrong-size":
                capacity["gallina_bytes"] = 1
            elif mutation == "missing-capacity-object":
                edit(outputs / "CapLarge.vo").unlink()
            elif mutation == "missing-capacity-source":
                edit(outputs / "CapSmall.v").unlink()
            elif mutation == "changed-capacity-source":
                edit(outputs / "CapSmall.v").write_bytes(b"another capacity subject")
            elif mutation == "missing-capacity-input":
                edit(outputs / "CapSmall.hf").unlink()
            elif mutation == "changed-capacity-input":
                path = edit(outputs / "CapLarge.hf")
                path.write_bytes(path.read_bytes().replace(b"1_000_000_000usize", b"1_000_000_001usize"))
            elif mutation == "swapped-capacity-inputs":
                edit(outputs / "CapLarge.hf").write_bytes((outputs / "CapSmall.hf").read_bytes())
            elif mutation == "missing-controls":
                rows.pop()
            elif mutation in {"count", "boolean-count"}:
                report["negative_controls_count"] = 0 if mutation == "count" else True
            elif mutation == "duplicate":
                rows[-1] = copy.deepcopy(rows[0])
            elif mutation == "unknown":
                rows[0]["name"] = "unrelated-control"
            elif mutation == "unparsed":
                rows[0]["parsed_surface"] = False
            elif mutation == "syntax-refusal":
                rows[0]["category"] = "syntax"
            elif mutation == "wrong-reason":
                rows[0]["message"] = "unrelated semantic refusal"
            elif mutation == "bad-line":
                rows[0]["line"] = True
            elif mutation == "bad-column":
                rows[0]["column"] = 0
            elif mutation == "wrong-line":
                rows[0]["line"] = cast("int", rows[0]["line"]) - 1
            elif mutation == "wrong-column":
                rows[0]["column"] = cast("int", rows[0]["column"]) + 1
            elif mutation == "missing-control-source":
                edit(outputs / "negative-controls/oob-read.hf").unlink()
            elif mutation == "changed-control-source":
                path = edit(outputs / "negative-controls/oob-read.hf")
                path.write_bytes(path.read_bytes().replace(b"Bad", b"Bogus"))
            elif mutation == "out-of-range-line":
                rows[0]["line"] = 100_000
            elif mutation == "out-of-range-column":
                rows[0]["column"] = 100_000
            artifacts: dict[str, object] = dict(slice_harness._artifacts(outputs))
            try:
                slice_harness._verify_retained_negative_controls(report, outputs, artifacts)
            except ValueError as error:
                ensure(mutation != "none", f"complete retained controls refused: {error}")
            else:
                ensure(mutation == "none", f"{mutation} concealed incomplete qualification coverage")
        steps = cast("list[dict[str, object]]", clean_report["steps"])
        artifacts = dict(slice_harness._artifacts(outputs))
        for name in ("CapSmall.compile.log", "CapLarge.compile.log", "CapGate.kernel.log"):
            damaged = copy.deepcopy(clean_report)
            damaged["steps"] = [step for step in steps if Path(str(step["log"])).name != name]
            with raises(ValueError, msg=f"omitted capacity process {name} was accepted"):
                slice_harness._verify_retained_proof(root, damaged, outputs, artifacts)


def _live_control_location() -> None:
    control = next(control for control in slice_harness.NEGATIVE_CONTROLS if control.name == "oob-read")
    call = "s[8usize]"
    line, source_line = next((i, text) for i, text in enumerate(control.source.splitlines(), 1) if call in text)
    column = source_line.index(call) + 1
    for reported_line, reported_column in ((line, column), (line - 1, column), (line, column + 1)):
        with tempfile.TemporaryDirectory(prefix="holdfast-live-control-location-") as temporary:
            directory = Path(temporary)
            compiled = slice_harness.holdfast_parser.Build(directory, directory / "parser", {})
            refusal = HoldFastError(control.expected_kind, reported_line, reported_column, control.expected_substring)
            with patch.object(slice_harness, "NEGATIVE_CONTROLS", (control,)), \
                    patch.object(slice_harness.holdfast_parser, "parse_source", return_value={}), \
                    patch.object(slice_harness.holdfast_elaborate, "elaborate", side_effect=refusal):
                correct = (reported_line, reported_column) == (line, column)
                try:
                    row, = slice_harness._run_negative_controls(compiled, directory)
                except ValueError as error:
                    ensure(not correct and control.name in str(error), f"unexpected live control refusal: {error}")
                else:
                    ensure(correct, "live control accepted the right reason at the wrong source site")
                    ensure((row["line"], row["column"]) == (line, column), "live control lost the failing call site")


def _execution_coverage() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-execution-coverage-") as temporary:
        directory = Path(temporary) / "slice-fixture"
        directory.mkdir()
        mutations = ("none", "missing-run", "unknown-run", "missing-process", "command", "image-command",
                     "profile-command", "missing-log", "log-alias", "log-hash", "signal", "boolean-returncode",
                     "stdout-size", "stderr-hash", "verdict", "code", "record-count", "boolean-count",
                     "trace-digest", "roundtrip", "image-size", "missing-image", "rehashed-image",
                     "rehashed-trace", "rehashed-verdict", "no-trace", "missing-simulator", "missing-profile",
                     "promoted-compiler", "boolean-available", "unavailable-claims")
        for mutation, report, edit in _execution_variants(directory, mutations):
            runs = cast("dict[str, dict[str, object]]", report["purecap_cheri_runs"])
            row = runs["pass"]
            process = cast("dict[str, object]", row["process"])
            log, elf = directory / "purecap_pass.sail.log", directory / "purecap_pass.elf"
            if mutation == "missing-run":
                del runs["bounds-trap"]
            elif mutation == "unknown-run":
                runs["unrelated"] = copy.deepcopy(row)
            elif mutation == "missing-process":
                del row["process"]
            elif mutation in {"command", "image-command", "profile-command"}:
                command = cast("list[str]", process["command"])
                command[{"command": 0, "profile-command": 2, "image-command": -1}[mutation]] = "other-subject"
            elif mutation == "missing-log":
                edit(log).unlink()
            elif mutation == "log-alias":
                process["log"] = str(directory / "purecap_bounds-trap.sail.log")
            elif mutation == "log-hash":
                process["log_sha256"] = "0" * 64
            elif mutation in {"signal", "boolean-returncode", "stdout-size", "stderr-hash"}:
                field, changed = {"signal": ("returncode", -9), "boolean-returncode": ("returncode", False),
                                  "stdout-size": ("stdout_bytes", 0), "stderr-hash": ("stderr_sha256", "0" * 64)}[mutation]
                process[field] = changed
            elif mutation in {"verdict", "code", "record-count", "boolean-count", "trace-digest", "roundtrip", "image-size"}:
                field, changed = {"verdict": ("verdict", "trap"), "code": ("code", True),
                                  "record-count": ("records", 0), "boolean-count": ("records", True),
                                  "trace-digest": ("trace_digest", "0" * 16), "roundtrip": ("cap_roundtrip", False),
                                  "image-size": ("image_bytes", 0)}[mutation]
                row[field] = changed
            elif mutation == "missing-image":
                edit(elf).unlink()
            elif mutation == "rehashed-image":
                edit(elf).write_bytes(b"substitute image")
            elif mutation in {"rehashed-trace", "rehashed-verdict", "no-trace"}:
                raw = log.read_bytes()
                raw = (raw.replace(b"FEA0825B", b"00000093") if mutation == "rehashed-trace"
                       else raw.replace(b"SUCCESS", b"FAILURE: 7") if mutation == "rehashed-verdict"
                       else b"SUCCESS\n")
                edit(log).write_bytes(raw)
                process.update(log_sha256=hashlib.sha256(raw).hexdigest(), stdout_bytes=len(raw),
                               stdout_sha256=hashlib.sha256(raw).hexdigest(), stderr_bytes=0,
                               stderr_sha256=hashlib.sha256(b"").hexdigest())
                if mutation == "no-trace":
                    row.update(records=0, trace_digest=hashlib.sha256(b"").hexdigest()[:16], cap_roundtrip=False)
            elif mutation in {"missing-simulator", "missing-profile"}:
                files = cast("dict[str, object]", cast("dict[str, object]", report["execution_inputs"])["files"])
                del files[mutation.removeprefix("missing-")]
            elif mutation in {"promoted-compiler", "boolean-available", "unavailable-claims"}:
                compiler = cast("dict[str, object]", report["compcert_sail"])
                compiler["available" if mutation != "unavailable-claims" else "interp_exit_code"] = (
                    True if mutation == "promoted-compiler" else 0)
            artifacts: dict[str, object] = dict(slice_harness._artifacts(directory))
            try:
                slice_harness._verify_retained_execution(report, directory, artifacts)
            except (ValueError, TypeError, OSError) as error:
                ensure(mutation != "none", f"complete execution coverage refused: {error}")
            else:
                ensure(mutation == "none", f"{mutation} concealed incomplete execution coverage")


def _scalar_cold_branch_coverage() -> None:
    refusals = {
        "missing": "scalar error-branch mutation changed or is missing",
        "wrong-pc": "scalar error-branch mutation changed or is missing",
        "wrong-word": "scalar error-branch mutation changed or is missing",
        "passing-image": "scalar error-branch mutation changed or is missing",
        "passing-command": "simulator process subject changed",
        "trace-changed": "changed the passing Sail trace",
    }
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-cold-branch-") as temporary:
        directory = Path(temporary)
        for mutation, report, edit in _execution_variants(directory, refusals):
            row = cast("dict[str, object]", report["scalar_cold_branch"])
            process = cast("dict[str, object]", row["process"])
            elf = directory / COLD_BRANCH_ELF
            if mutation == "missing":
                del report["scalar_cold_branch"]
            elif mutation == "wrong-pc":
                row["pc"] = 0x800001A8
            elif mutation == "wrong-word":
                row["word"] = 0x13
            elif mutation == "passing-image":
                edit(elf).write_bytes((directory / "purecap_pass.elf").read_bytes())
            elif mutation == "passing-command":
                cast("list[str]", process["command"])[-1] = str(directory / "purecap_pass.elf")
            else:
                log = elf.with_suffix(".sail.log")
                raw = log.read_bytes().replace(b"0000000000000042", b"0000000000000043")
                edit(log).write_bytes(raw)
                process.update(log_sha256=hashlib.sha256(raw).hexdigest(),
                               stdout_sha256=hashlib.sha256(raw[:int(str(process["stdout_bytes"]))]).hexdigest())
            with raises(ValueError, msg=f"rehashed cold-branch control accepted {mutation}") as raised:
                slice_harness._verify_retained_execution(report, directory, dict(slice_harness._artifacts(directory)))
            ensure(refusals[mutation] in str(raised.exception), f"{mutation} reached the wrong cold-branch refusal")


@patch("toolchain.env.typed_ccomp_flag", new=lambda: "-ftest-typed")
def _compiler_coverage() -> None:
    with (tempfile.TemporaryDirectory(prefix="holdfast-slice-compiler-coverage-") as temporary,
          patch.object(slice_harness.packet_entry, "observe", return_value=ENTRY_OBSERVATION)):
        directory = Path(temporary) / "slice-fixture"
        directory.mkdir()
        mutations = ("none", "availability", "compiler-path", "compiler-hash", "clight-path", "clight-hash",
                     "assembly-hash", "assembly-lines", "interp-code", "boolean-code", "sail-verdict",
                     "trace-count", "trace-digest", "roundtrip", "missing-control", "duplicate-control",
                     "wrong-control", "target-code", "interp-control-code", "missing-clight", "missing-assembly")
        for mutation, report, edit in _execution_variants(directory, mutations, available=True):
            compiler = cast("dict[str, object]", report["compcert_sail"])
            fields: dict[str, tuple[str, object]] = {
                "availability": ("available", False), "compiler-path": ("ccomp_path", "other-compiler"),
                "compiler-hash": ("ccomp_sha256", "0" * 64), "clight-path": ("clight_path", "other-clight"),
                "clight-hash": ("clight_sha256", "0" * 64), "assembly-hash": ("asm_sha256", "0" * 64),
                "assembly-lines": ("asm_lines", 0), "interp-code": ("interp_exit_code", 1),
                "boolean-code": ("interp_exit_code", False), "sail-verdict": ("sail_verdict", "fail"),
                "trace-count": ("sail_records", 0), "trace-digest": ("sail_trace_digest", "malformed"),
                "roundtrip": ("sail_cap_roundtrip", 1),
            }
            if mutation in fields:
                field, changed = fields[mutation]
                compiler[field] = changed
            elif mutation in {"missing-control", "duplicate-control", "wrong-control", "target-code", "interp-control-code"}:
                controls = cast("list[dict[str, object]]", compiler["perturbed_controls"])
                if mutation == "missing-control":
                    controls.pop()
                elif mutation == "duplicate-control":
                    controls[-1] = controls[0]
                else:
                    field = {"wrong-control": "name", "target-code": "target_code", "interp-control-code": "interp_code"}[mutation]
                    controls[0][field] = "another-control" if mutation == "wrong-control" else 0
            elif mutation in {"missing-clight", "missing-assembly"}:
                name = "first_slice.light.c" if mutation == "missing-clight" else "first_slice.s"
                edit(directory / "first_slice" / name).unlink()
            try:
                slice_harness._verify_retained_execution(report, directory, dict(slice_harness._artifacts(directory)))
            except (ValueError, TypeError, OSError) as error:
                ensure(mutation != "none", f"complete optional compiler coverage refused: {error}")
            else:
                ensure(mutation == "none", f"{mutation} concealed missing optional compiler coverage")


@patch("toolchain.env.typed_ccomp_flag", new=lambda: "-ftest-typed")
def _compiler_process_coverage() -> None:
    mutations = ("none", "missing-programs", "missing-program", "duplicate-program", "unknown-program",
                 "wrong-expect", "boolean-expect", "missing-process", "duplicate-process", "command", "cwd",
                 "process-exit", "boolean-exit", "log-hash", "stream-length", "stream-hash", "source",
                 "effective-input", "interpreter-input", "image", "image-size", "boolean-image-size",
                 "interpreter-verdict", "interpreter-stderr", "interpreter-duplicate", "target-verdict",
                 "target-trace", "target-empty", "summary-trace", "summary-count", "summary-roundtrip",
                 "interpreter-status")
    with (tempfile.TemporaryDirectory(prefix="holdfast-slice-compiler-processes-") as temporary,
          patch.object(slice_harness.packet_entry, "observe", return_value=ENTRY_OBSERVATION)):
        directory = Path(temporary) / "slice-fixture"
        directory.mkdir()
        for mutation, report, edit in _execution_variants(directory, mutations, available=True):
            compiler = cast("dict[str, object]", report["compcert_sail"])
            programs = cast("list[dict[str, object]]", compiler["programs"])
            program = programs[0]
            processes = cast("list[dict[str, object]]", program["processes"])
            if mutation == "missing-programs":
                del compiler["programs"]
            elif mutation == "missing-program":
                programs.pop()
            elif mutation == "duplicate-program":
                programs[-1] = copy.deepcopy(program)
            elif mutation == "unknown-program":
                program["name"] = "unrelated"
            elif mutation in {"wrong-expect", "boolean-expect"}:
                program["expect"] = 7 if mutation == "wrong-expect" else False
            elif mutation == "missing-process":
                processes.pop()
            elif mutation == "duplicate-process":
                processes[-1] = copy.deepcopy(processes[0])
            elif mutation in {"command", "cwd", "process-exit", "boolean-exit", "log-hash", "stream-length", "stream-hash"}:
                field, changed = {
                    "command": ("command", ["another-compiler"]), "cwd": ("cwd", str(directory)),
                    "process-exit": ("returncode", 1), "boolean-exit": ("returncode", False),
                    "log-hash": ("log_sha256", "0" * 64), "stream-length": ("stdout_bytes", True),
                    "stream-hash": ("stderr_sha256", "0" * 64),
                }[mutation]
                processes[1][field] = changed
            elif mutation in {"source", "effective-input", "interpreter-input", "image"}:
                path = {"source": directory / "first_slice.c",
                        "effective-input": directory / "first_slice/first_slice.i",
                        "interpreter-input": directory / "first_slice.interp/first_slice.i",
                        "image": directory / "first_slice.elf"}[mutation]
                edit(path).write_bytes(b"changed retained subject")
            elif mutation in {"image-size", "boolean-image-size"}:
                program["image_bytes"] = 1 if mutation == "image-size" else True
            elif mutation in {"summary-trace", "summary-count", "summary-roundtrip"}:
                field, changed = {"summary-trace": ("sail_trace_digest", "0" * 16),
                                  "summary-count": ("sail_records", 4),
                                  "summary-roundtrip": ("sail_cap_roundtrip", False)}[mutation]
                compiler[field] = changed
            elif mutation == "interpreter-status":
                control = cast("list[dict[str, object]]", programs[1]["processes"])
                control[-2]["returncode"] = 0
            elif mutation != "none":
                process = processes[-2 if mutation.startswith("interpreter-") else -1]
                stdout = slice_harness._read_retained_stdout(process).decode()
                stderr = "diagnostic \u03bb\n"
                if mutation == "interpreter-verdict":
                    stdout = "Time 42: program terminated (exit code = 7)\n"
                elif mutation == "interpreter-stderr":
                    stdout, stderr = "", stdout
                elif mutation == "interpreter-duplicate":
                    stdout += stdout
                elif mutation == "target-verdict":
                    stdout = stdout.replace("SUCCESS", "FAILURE: 7")
                elif mutation == "target-trace":
                    stdout = stdout.replace("FEA0825B", "00000093")
                else:
                    stdout = "SUCCESS\n"
                raw = (stdout + stderr).encode()
                edit(Path(str(process["log"]))).write_bytes(raw)
                process.update(log_sha256=hashlib.sha256(raw).hexdigest(), stdout_bytes=len(stdout.encode()),
                               stdout_sha256=hashlib.sha256(stdout.encode()).hexdigest(), stderr_bytes=len(stderr.encode()),
                               stderr_sha256=hashlib.sha256(stderr.encode()).hexdigest())
            try:
                slice_harness._verify_retained_execution(report, directory, dict(slice_harness._artifacts(directory)))
            except (ValueError, TypeError, OSError) as error:
                ensure(mutation != "none", f"complete compiler processes refused: {error}")
            else:
                ensure(mutation == "none", f"{mutation} concealed changed compiler process evidence")


@patch("toolchain.env.typed_ccomp_flag", new=lambda: "-ftest-typed")
def _simulator_transcript_integrity() -> None:
    """Rehashed logs cannot conceal contradictory outcomes or discarded trace rows."""
    retired_mutations = {
        "changed-word": ("I 1 0000000080000004 00000013", "linked executable text"),
        "misaligned-pc": ("I 1 0000000080000002 FEA0825B", "linked executable text"),
        "writable-data-pc": ("I 1 0000000080008000 00000000", "linked executable text"),
        "non-entry-start": ("I 0 0000000080000004 00000497", "differs from image entry"),
        "missing-retirement": ("I 2 0000000080000004 00000497", "retirement sequence"),
        "effect-first": ("X 4 1 C800000000000000", "effect precedes"),
    }
    valid = {"none", "diagnostic-stderr", "plain-decimal-verdict"}
    mutations = ("none", "diagnostic-stderr", "plain-decimal-verdict", "contradictory-hex", "malformed-hex",
                 "duplicate-verdict", "indented-verdict", "conflicting-verdict",
                 "embedded-verdict", "malformed-verdict", "malformed-instruction", "malformed-write",
                 "wrong-memory-width", "zero-memory-width", "odd-memory-value", "duplicate-order",
                 "decreasing-order", "memory-without-instruction", "trap-loop", "terminal-before-trace",
                 "trace-after-terminal", *retired_mutations)
    with (tempfile.TemporaryDirectory(prefix="holdfast-slice-simulator-integrity-") as temporary,
          patch.object(slice_harness.packet_entry, "observe", return_value=ENTRY_OBSERVATION)):
        directory = Path(temporary) / "slice-fixture"
        directory.mkdir()
        for subject in ("pass", "bounds-trap", "compiler", "compiler-control"):
            fixture = _execution_fixture(directory, available=subject.startswith("compiler"))
            if subject.startswith("compiler"):
                compiler = cast("dict[str, object]", fixture["compcert_sail"])
                programs = cast("list[dict[str, object]]", compiler["programs"])
                program = programs[0 if subject == "compiler" else 1]
                original = cast("list[dict[str, object]]", program["processes"])[-1]
            else:
                runs = cast("dict[str, dict[str, object]]", fixture["purecap_cheri_runs"])
                original = cast("dict[str, object]", runs[subject]["process"])
            original_stdout = slice_harness._read_retained_stdout(original).decode("utf-8")
            for mutation in mutations:
                report = copy.deepcopy(fixture)
                if subject.startswith("compiler"):
                    compiler = cast("dict[str, object]", report["compcert_sail"])
                    programs = cast("list[dict[str, object]]", compiler["programs"])
                    program = programs[0 if subject == "compiler" else 1]
                    process = cast("list[dict[str, object]]", program["processes"])[-1]
                    summary = compiler if subject == "compiler" else None
                    count_field, digest_field = "sail_records", "sail_trace_digest"
                else:
                    runs = cast("dict[str, dict[str, object]]", report["purecap_cheri_runs"])
                    process = cast("dict[str, object]", runs[subject]["process"])
                    summary = runs[subject]
                    count_field, digest_field = "records", "trace_digest"
                stdout = original_stdout
                lines = stdout.splitlines()
                terminal = lines[-1]
                stderr = "diagnostic λ\n"
                if mutation == "diagnostic-stderr":
                    stdout, stderr = "", stdout + stderr
                elif mutation == "plain-decimal-verdict":
                    stdout = stdout.replace(terminal, terminal.split(" (", 1)[0])
                elif mutation in {"contradictory-hex", "malformed-hex"}:
                    code = 0 if terminal == "SUCCESS" else int(terminal.split()[1])
                    suffix = f"{code + 1:08x}" if mutation == "contradictory-hex" else "0000000z"
                    stdout = stdout.replace(terminal, f"FAILURE: {code} (0x{suffix})")
                elif mutation == "duplicate-verdict":
                    stdout += terminal + "\n"
                elif mutation == "indented-verdict":
                    stdout += " " + terminal + "\n"
                elif mutation == "conflicting-verdict":
                    stdout += ("FAILURE: 7" if terminal == "SUCCESS" else "SUCCESS") + "\n"
                elif mutation == "embedded-verdict":
                    stdout = stdout.replace(terminal, "diagnostic mentions " + terminal)
                elif mutation == "malformed-verdict":
                    stdout = stdout.replace(terminal, terminal + " ignored suffix")
                elif mutation == "malformed-instruction":
                    stdout = "I 2 0000000080000004 not-an-instruction\n" + stdout
                elif mutation == "malformed-write":
                    stdout = "W 80008000 8 invalid-tag 0000000000000000\n" + stdout
                elif mutation == "wrong-memory-width":
                    stdout = stdout.replace(terminal, "W 80008000 4 0 0000000000000000\n" + terminal)
                elif mutation == "zero-memory-width":
                    stdout = stdout.replace(terminal, "W 80008000 0 0 00\n" + terminal)
                elif mutation == "odd-memory-value":
                    stdout = stdout.replace(terminal, "W 80008000 1 0 F\n" + terminal)
                elif mutation == "duplicate-order":
                    stdout = lines[0] + "\n" + stdout
                elif mutation == "decreasing-order":
                    stdout = "I 2 0000000080000004 00000013\n" + stdout
                elif mutation == "memory-without-instruction":
                    stdout = "\n".join(lines[1:]) + "\n"
                elif mutation == "trap-loop":
                    stdout += "trap loop\n"
                elif mutation == "terminal-before-trace":
                    stdout = terminal + "\n" + "\n".join(lines[:-1]) + "\n"
                elif mutation == "trace-after-terminal":
                    stdout += "I 2 0000000080000004 00000013\n"
                elif mutation in retired_mutations:
                    record = retired_mutations[mutation][0]
                    if mutation == "effect-first":
                        lines.insert(0, record)
                    elif mutation == "non-entry-start":
                        lines[0] = record
                    else:
                        lines.insert(1, record)
                    stdout = "\n".join(lines) + "\n"
                    normalized = [re.sub(r"^I [0-9]+ ", "I ", row) for row in lines[:-1]]
                    digest = hashlib.sha256("\n".join(normalized).encode()).hexdigest()[:16]
                    if summary is not None:
                        summary[count_field], summary[digest_field] = len(normalized), digest
                raw = (stdout + stderr).encode("utf-8")
                Path(str(process["log"])).write_bytes(raw)
                process.update(log_sha256=hashlib.sha256(raw).hexdigest(),
                               **slice_harness._stream_identity(stdout, stderr))
                try:
                    slice_harness._verify_retained_execution(report, directory, dict(slice_harness._artifacts(directory)))
                except (ValueError, TypeError, OSError) as error:
                    ensure(mutation not in valid,
                           f"valid {subject} simulator transcript refused: {error}")
                    if mutation in retired_mutations:
                        ensure(retired_mutations[mutation][1] in str(error),
                               f"{subject}/{mutation} reached the wrong refusal: {error}")
                else:
                    ensure(mutation in valid,
                           f"rehashed {subject}/{mutation} concealed an invalid simulator transcript")


def _compiler_observations() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-compiler-observations-") as temporary:
        directory = Path(temporary)
        stdout, stderr = "compiler output \u03bb\n", "diagnostic \U0001f680\n" * 100

        def run(argv: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
            working = Path(str(kwargs.get("cwd", directory)))
            if "-E" in argv:
                Path(argv[-1]).write_bytes((working / argv[-3]).read_bytes())
            elif "-S" in argv:
                (working / argv[-1]).write_bytes(b".text\n.globl main\nmain:\nli a0, 7\nret\n")
            process_stdout = ("Time 1: program terminated (exit code = 7)\n" if "-interp" in argv else
                              "I 1 0000000080000000 00000013\nFAILURE: 7\n" if "--config" in argv else stdout)
            return subprocess.CompletedProcess(argv, 7 if "-interp" in argv else int("--config" in argv), process_stdout, stderr)

        observations: list[dict[str, object]] = []
        program = slice_harness.cd.Program("independent", "given", "int main(void) { return 7; }\n", 1, 7)
        with patch.object(slice_harness.cd.subprocess, "run", side_effect=run):
            report = slice_harness.cd.run_program(program, ["ccomp", "-dclight"], directory, ["simulator"],
                                                  directory / "profile.json", "", interp=True, observations=observations)
        ensure(slice_harness.cd.as_expected(report) and report.interpreted is not None
               and report.interpreted.program_exit_code == 7 and len(observations) == 4,
               "observing compiler stages changed interpretation or lost a process")
        for observation in observations:
            log = Path(str(observation["log"]))
            raw = log.read_bytes()
            ensure(observation["log_sha256"] == hashlib.sha256(raw).hexdigest()
                   and observation["stderr_bytes"] == len(stderr.encode()) and raw.endswith(stderr.encode()),
                   "compiler observation truncated or misbound diagnostics")
            slice_harness._read_retained_stdout(observation)
        ensure([Path(str(row["log"])).name for row in observations] == [
            "independent.preprocess.log", "independent.compile.log",
            "independent.interpret.log", "independent.sail.log"], "compiler process order is incomplete")

        unit = directory / "independent/independent.i"
        copied = directory / "independent.interp/independent.i"
        ensure(copied.read_bytes() == unit.read_bytes(), "the interpreter received a different effective unit")
        with patch.object(slice_harness.cd.subprocess, "run") as invoke:
            same = slice_harness.cd.preprocess_c(["ccomp"], unit, unit.parent)
            stale = slice_harness.cd.interpret_c(["ccomp"], unit, directory / "stale.interp", expected_sha256="0" * 64)
        ensure(same.sha256 == hashlib.sha256(unit.read_bytes()).hexdigest()
               and stale.program_exit_code is None and not invoke.called,
               "in-place .i input was lost or an unbound input reached the interpreter")

        def failed_interpreter(argv: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
            completed = run(argv, **kwargs)
            if "-interp" in argv:
                completed.returncode = 1
            return completed

        with patch.object(slice_harness.cd.subprocess, "run", side_effect=failed_interpreter):
            interpreted = slice_harness.cd.interpret_c(["ccomp"], directory / "independent/independent.i",
                                                       directory / "refused.interp")
        ensure(interpreted.program_exit_code is None and interpreted.exit_code == 1,
               "failed interpreter process promoted a printed termination to a source verdict")


def _compiler_cache_controls() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-ccomp-cache-") as temporary:
        root = Path(temporary)
        cache_dir = root / "ccomp-cache"
        calls_log = root / "calls.log"
        shim = root / "fake_ccomp.py"
        shim.write_text(
            "import pathlib, sys\n"
            "args = sys.argv[1:]\n"
            f"log = pathlib.Path({str(calls_log)!r})\n"
            "log.write_text((log.read_text() if log.exists() else '') + ' '.join(args) + '\\n')\n"
            "out = pathlib.Path(args[args.index('-o') + 1])\n"
            "src = pathlib.Path(args[args.index('-S') + 1]).read_bytes()\n"
            "if b'FAIL' in src:\n"
            "    sys.stderr.write('simulated error\\n')\n"
            "    raise SystemExit(2)\n"
            "out.write_bytes(b'.text\\n.globl main\\n')\n",
            encoding="utf-8",
            newline="\n",
        )
        ok_i = root / "prog.i"
        ok_i.write_bytes(b"int main(void) { return 0; }\n")
        cmd = [sys.executable, str(shim)]

        with patch.object(slice_harness.cd, "_ccomp_cache_root", return_value=cache_dir):
            ensure(slice_harness.cd._ccomp_cache_info([*cmd, "-dclight"], None) is None,
                   "dump flags like -dclight must bypass ccomp cache")
            with patch.object(slice_harness.cd.subprocess, "run"):
                ensure(slice_harness.cd._ccomp_cache_info(cmd, None) is None,
                       "patched subprocess.run must bypass ccomp cache")
            obs: list[dict[str, object]] = []
            ensure(slice_harness.cd._ccomp_cache_info(cmd, obs) is None,
                   "observation-recording runs must bypass ccomp cache")
            first = slice_harness.cd.compile_c(cmd, ok_i, root / "run1")
            second = slice_harness.cd.compile_c(cmd, ok_i, root / "run2")
            ensure(first.exit_code == 0 and second.exit_code == 0 and second.stream == first.stream
                   and (root / "run2" / "prog.s").read_bytes() == b".text\n.globl main\n",
                   "warm ccomp cache did not reproduce assembly")
            ensure(len(calls_log.read_text(encoding="utf-8").splitlines()) == 1,
                   "warm ccomp cache re-ran compiler instead of hitting cache")

            ok_i.write_bytes(b"int main(void) { return 1; }\n")
            third = slice_harness.cd.compile_c(cmd, ok_i, root / "run3")
            ensure(third.exit_code == 0 and len(calls_log.read_text(encoding="utf-8").splitlines()) == 2,
                   "changed preprocessed input reused stale ccomp cache")

            bad_i = root / "bad.i"
            bad_i.write_bytes(b"FAIL\n")
            f1 = slice_harness.cd.compile_c(cmd, bad_i, root / "fail1")
            f2 = slice_harness.cd.compile_c(cmd, bad_i, root / "fail2")
            ensure(f1.exit_code == 2 and f2.exit_code == 2
                   and len(calls_log.read_text(encoding="utf-8").splitlines()) == 4,
                   "failed compilation was cached")


def _simulator_observation() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-simulator-observation-") as temporary:
        directory = Path(temporary)
        elf, profile = directory / "control.elf", directory / "profile.json"
        stdout, stderr = "I 1 0000000080000000 00000013\nSUCCESS\n", "diagnostic λ\n"
        observations: list[dict[str, object]] = []
        completed = subprocess.CompletedProcess(["simulator"], 0, stdout, stderr)
        with patch.object(slice_harness.cd.subprocess, "run", return_value=completed) as run:
            result = slice_harness.cd.run_image(["simulator"], profile, elf, directory, observations=observations)
        ensure(result.verdict == "pass" and result.record_count == 1 and len(observations) == 1,
               "retaining a simulator observation changed its verdict or lost its process")
        row = observations[0]
        raw = (stdout + stderr).encode()
        ensure(row["command"] == run.call_args.args[0] and row["returncode"] == 0,
               "simulator observation names another command or exit status")
        ensure(Path(str(row["log"])).read_bytes() == raw and row["log_sha256"] == hashlib.sha256(raw).hexdigest(),
               "simulator process log is not bound to exact retained bytes")
        ensure(row["stdout_bytes"] == len(stdout.encode()) and row["stderr_bytes"] == len(stderr.encode())
               and row["stdout_sha256"] == hashlib.sha256(stdout.encode()).hexdigest()
               and row["stderr_sha256"] == hashlib.sha256(stderr.encode()).hexdigest(),
               "simulator observation lost Unicode byte stream boundaries")
        with patch.object(slice_harness.cd.subprocess, "run", side_effect=subprocess.TimeoutExpired(["simulator"], 1)):
            result = slice_harness.cd.run_image(["simulator"], profile, elf, directory, observations=observations)
        ensure(result.verdict == "no-verdict" and len(observations) == 1,
               "timed-out simulation fabricated a completed observation")


def _output_bounds() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-output-bounds-") as temporary:
        root = Path(temporary)
        output = root / "slice-fixture"
        output.mkdir()
        artifact = output / "FirstSlice.vo"
        artifact.write_bytes(b"checked fixture")
        ensure(slice_harness._receipt_directory(str(output), root, "slice-") == output,
               "expected local output directory was refused")
        for name in (str(root), str(output / ".."), "slice-fixture", str(artifact)):
            with raises(ValueError, msg="receipt escaped the expected output directory scope"):
                slice_harness._receipt_directory(name, root, "slice-")
        for bound, value, message in (("ARTIFACT_ENTRIES", 0, "entry bound"),
                                      ("ARTIFACT_BYTES", 1, "byte bound")):
            with patch.object(slice_harness, bound, value):
                with raises(ValueError, msg="oversized output inventory was hashed") as raised:
                    slice_harness._artifacts(output)
                ensure(message in str(raised.exception), "oversized output inventory lost its bound diagnostic")


def _freehold_target_settings() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-target-") as temporary:
        root = Path(temporary)
        path = root / "tools" / "holdfast-target.json"
        path.parent.mkdir()
        settings = b'{"model_tree":"sim","profile_config":"config/test.json","typed_ccomp_flag":"-ftest-typed"}'
        path.write_bytes(settings)
        with patch.dict(os.environ, {"HOLDFAST_TARGET": str(path)}):
            with raises(ValueError, msg="unreviewed compiler settings accepted"):
                env.typed_ccomp_flag()
            with patch.object(env, "_TARGET_SHA256", hashlib.sha256(settings).hexdigest()):
                ensure(env.typed_ccomp_flag() == "-ftest-typed", "lost typed compiler mode")
                with patch.dict(os.environ, {"HOLDFAST_TARGET": "", "VOS_MODEL": str(root / "model"), "VOS_BUILD_DIR": ""}):
                    loaded = env.load(toolchain=False)
                    ensure(loaded.build_dir == loaded.lane_root / "sim", "wrong target build directory")
                    ensure(loaded.profile == root / "model/config/test.json", "wrong scalar profile")
                    path.unlink()
                    with raises(ValueError, msg="typed mode silently selected without target settings"):
                        env.typed_ccomp_flag()


def _explicit_compiler_path() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        missing = directory / "ccomp"
        fallback = directory / "fallback"
        with patch.object(env, "DEFAULT_CCOMP_CANDIDATES", (missing, fallback)):
            ensure(env.resolve_ccomp() is None, "optional compiler discovery changed")
            fallback.touch()
            ensure(env.resolve_ccomp() == fallback.resolve(), "late compiler installation missed")
            for invalid in (missing, directory):
                with raises(ValueError, msg="explicit compiler replay silently skipped") as raised:
                    slice_harness._execution_inputs(invalid)
                error = raised.exception
                ensure(str(invalid) in str(error) and "--ccomp" in str(error), "compiler path diagnostic lost")
            missing.touch()
            ensure(env.resolve_ccomp() == missing.resolve(), "compiler discovery retained an old fallback")
            ensure(env.resolve_ccomp(fallback) == fallback.resolve(), "explicit compiler must override discovery")


@patch("toolchain.env.typed_ccomp_flag", new=lambda: "-ftest-typed")
def _portable_packet_bundle() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-bundle-") as temporary, ExitStack() as stack:
        workspace = Path(temporary)
        producer_root = workspace / "producer"
        consumer_root = workspace / "consumer"
        outputs = producer_root / "slice-fixture"
        parser_dir = producer_root / "build-fixture"
        local_parser_dir = consumer_root / "build-local"
        for directory in (outputs, parser_dir, local_parser_dir):
            directory.mkdir(parents=True)
        for name in (*slice_harness.holdfast_parser.GENERATED, "holdfast-parser"):
            (parser_dir / name).write_bytes(name.encode())
            (local_parser_dir / name).write_bytes(name.encode())
        parser_hashes = {name: slice_harness._sha256((parser_dir / name).read_bytes())
                         for name in (*slice_harness.holdfast_parser.GENERATED, "holdfast-parser")}
        source_inputs = {"source": "old"}
        execution_fixture = _execution_fixture(outputs, available=True)
        execution = cast("dict[str, object]", execution_fixture["execution_inputs"])
        producer_ccomp = Path(cast("dict[str, dict[str, str]]", execution["files"])["ccomp"]["path"])
        local_tools = consumer_root / "tools"
        local_tools.mkdir()
        local_files: dict[str, dict[str, str]] = {}
        for role, entry in cast("dict[str, dict[str, str]]", execution["files"]).items():
            tool_path = local_tools / role
            tool_path.write_bytes(role.encode("ascii"))
            local_files[role] = {"path": str(tool_path), "sha256": entry["sha256"]}
        local_ccomp = Path(local_files["ccomp"]["path"])
        local_execution = {**execution, "files": local_files}

        proof_report = _proof_fixture(producer_root, outputs, lowered_c=_compiler_source(0))
        consumer_example = consumer_root / slice_harness.EXAMPLE
        consumer_example.parent.mkdir(parents=True, exist_ok=True)
        consumer_example.write_bytes((producer_root / slice_harness.EXAMPLE).read_bytes())
        shutil.copytree(producer_root / "tools/rocq", consumer_root / "tools/rocq")
        report: dict[str, object] = {
            "schema": 2, "scope": "holdfast-first-slice-qualification", "status": "passed",
            "artifact_accepted": False, "source_correspondence": False,
            "production_admission": False, "full_machine_refinement_closed": False,
            "inputs": source_inputs, "producer_revision": "a" * 40,
            **execution_fixture, "toolchain": {}, "runtime": {},
            "parser": {"directory": str(parser_dir), "generated_sha256": parser_hashes,
                       "inputs": {}, "toolchain": {}, "runtime_sha256": "runtime"},
            "parser_outputs": parser_hashes, "directory": str(outputs),
            **proof_report,
            "artifacts_sha256": slice_harness._artifacts(outputs),
        }
        receipt = producer_root / "receipt.json"
        receipt.write_text(json.dumps(report), encoding="utf-8")

        expected_sources = {name: hashlib.sha256(_compiler_source(code)).hexdigest()
                            for code, name in COMPILER_PROGRAMS}
        component_digest = hashlib.sha256(b"checked protected component").hexdigest()
        local_parser_hashes = dict(parser_hashes)
        local_runtime = "runtime"

        def fake_execution_inputs(ccomp_path: Path | None) -> dict[str, object]:
            if ccomp_path == local_ccomp:
                return copy.deepcopy(local_execution)
            return copy.deepcopy(execution)

        @contextmanager
        def fake_cached_build(_root: Path) -> Generator[slice_harness.holdfast_parser.Build]:
            yield slice_harness.holdfast_parser.Build(
                local_parser_dir,
                local_parser_dir / "holdfast-parser",
                {"directory": str(local_parser_dir), "generated_sha256": dict(local_parser_hashes),
                 "inputs": {}, "toolchain": {}, "runtime_sha256": local_runtime},
            )

        expected_provenance = _fixture_lowering((producer_root / slice_harness.EXAMPLE).read_bytes(), outputs)

        def reconstruct(_root: Path, *, compiler_available: bool) -> tuple[dict[str, object], dict[str, str], str | None]:
            provenance = {
                **expected_provenance,
                "source_sha256": slice_harness._sha256((_root / slice_harness.EXAMPLE).read_bytes()),
            }
            if compiler_available:
                return provenance, expected_sources, component_digest
            return provenance, {}, None

        stack.enter_context(patch.object(slice_harness, "_inputs", return_value=source_inputs))
        stack.enter_context(patch.object(slice_harness, "_revision", return_value="a" * 40))
        stack.enter_context(patch.object(slice_harness, "_execution_inputs", side_effect=fake_execution_inputs))
        stack.enter_context(patch.object(slice_harness, "_work_root", return_value=producer_root))
        stack.enter_context(patch.object(slice_harness.holdfast_parser, "_inputs", return_value={}))
        stack.enter_context(patch.object(slice_harness.holdfast_parser.native_runtime, "parser_digest", return_value="runtime"))
        stack.enter_context(patch.object(slice_harness.holdfast_parser, "_toolchain", return_value={}))
        stack.enter_context(patch.object(slice_harness.holdfast_parser, "_work_root", return_value=producer_root))
        stack.enter_context(patch.object(slice_harness.holdfast_parser, "cached_build", side_effect=fake_cached_build))
        stack.enter_context(patch.object(slice_harness.replay, "_toolchain", return_value={}))
        stack.enter_context(patch.object(slice_harness.replay, "_runtime", return_value={}))
        stack.enter_context(patch.object(slice_harness.packet_entry, "observe", return_value=ENTRY_OBSERVATION))
        stack.enter_context(patch.object(slice_harness, "_reconstruct_lowering", side_effect=reconstruct))

        with raises(ValueError, msg="plain receipt accepted --ccomp"):
            slice_harness.verify_bindings(producer_root, receipt, ccomp_path=local_ccomp)

        binding = slice_harness.verify_bindings(producer_root, receipt)
        bundle_dir = workspace / "portable-bundle"
        with packet_bundle.destination(bundle_dir) as pending:
            slice_harness.export_bundle(receipt, binding, pending)

        with raises(ValueError, msg="existing bundle destination allowed overwrite"), \
                packet_bundle.destination(bundle_dir):
            pass

        # Remove the original producer outputs and receipt; the portable bundle stands alone.
        shutil.rmtree(outputs)
        receipt.unlink()

        relocated = slice_harness.verify_bindings(consumer_root, bundle_dir, ccomp_path=local_ccomp)
        ensure(
            relocated["status"] == "matched"
            and relocated["proof_replayed"] is False
            and relocated["artifact_accepted"] is False
            and relocated["production_admission"] is False
            and relocated["receipt_sha256"] == binding["receipt_sha256"],
            f"portable packet verification lost identity or authority bounds: {relocated!r}",
        )

        # Extra attempt.json inside the bundle artifacts must be refused.
        attempt = bundle_dir / "artifacts" / "attempt.json"
        attempt.write_text("{}", encoding="utf-8")
        with raises(ValueError, msg="portable bundle accepted leftover attempt.json"):
            slice_harness.verify_bindings(consumer_root, bundle_dir, ccomp_path=local_ccomp)
        attempt.unlink()

        # Tampering an inventoried bundle artifact must be refused.
        vo_path = bundle_dir / "artifacts" / "FirstSlice.vo"
        original_vo = vo_path.read_bytes()
        vo_path.write_bytes(b"tampered artifact")
        with raises(ValueError, msg="portable bundle accepted tampered artifact"):
            slice_harness.verify_bindings(consumer_root, bundle_dir, ccomp_path=local_ccomp)
        vo_path.write_bytes(original_vo)

        # Mismatched local tool digest must be refused.
        local_files["ccomp"]["sha256"] = "f" * 64
        with raises(ValueError, msg="portable bundle accepted mismatched local ccomp digest"):
            slice_harness.verify_bindings(consumer_root, bundle_dir, ccomp_path=local_ccomp)
        local_files["ccomp"]["sha256"] = cast("dict[str, dict[str, str]]", execution["files"])["ccomp"]["sha256"]

        # Mismatched local parser generated_sha256 must be refused.
        local_parser_hashes["holdfast-parser"] = "0" * 64
        with raises(ValueError, msg="portable bundle accepted mismatched parser outputs"):
            slice_harness.verify_bindings(consumer_root, bundle_dir, ccomp_path=local_ccomp)
        local_parser_hashes["holdfast-parser"] = parser_hashes["holdfast-parser"]

        local_runtime = "other"
        with (patch.object(slice_harness.holdfast_parser.native_runtime, "parser_digest", return_value=local_runtime),
              raises(ValueError, msg="portable bundle accepted mismatched native runtime")):
            slice_harness.verify_bindings(consumer_root, bundle_dir, ccomp_path=local_ccomp)
        local_runtime = "runtime"

        # Relative subject validation rejects traversal, empty, and non-POSIX paths.
        for bad_subject in ("", "../escape", "/abs", "dir\\file", "C:drive"):
            with raises(ValueError, msg=f"accepted unsafe relative bundle subject {bad_subject!r}"):
                packet_bundle.subject(bundle_dir, bad_subject)

        # Symlinked subjects inside a bundle are refused (or plain-file check rejects them).
        symlink_path = bundle_dir / "artifacts" / "alias.txt"
        try:
            symlink_path.symlink_to(vo_path)
        except OSError:
            pass
        else:
            with raises(ValueError, msg="portable bundle accepted symlinked subject"):
                packet_bundle.subject(bundle_dir, "artifacts/alias.txt")
            symlink_path.unlink()

        # Mixing producer and consumer paths inside a receipt is refused by relocation.
        mixed = copy.deepcopy(report)
        mixed["lowered_c"] = str(bundle_dir / "artifacts" / "first_slice.c")
        with raises(ValueError, msg="relocation accepted mixed producer and consumer paths"):
            packet_bundle.relocate(mixed, bundle_dir / "artifacts", consumer_example, slice_harness.EXAMPLE)
        _ = producer_ccomp


def _cli_dispatch() -> None:
    expected = {"status": "matched", "proof_replayed": False, "artifact_accepted": False,
                "receipt_sha256": "a" * 64}
    with patch.object(cli.holdfast_first_slice, "verify_bindings", return_value=expected) as verify, \
            redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
        code = cli.main(["first-slice-bindings", "retained.json"])
    ensure(code == 0 and not err.getvalue() and json.loads(out.getvalue()) == expected,
           "binding CLI altered the receipt verdict")
    ensure(verify.call_args.args[1] == Path("retained.json")
           and verify.call_args.kwargs == {"ccomp_path": None},
           "binding CLI selected another receipt")
    with patch.object(cli.holdfast_first_slice, "verify_bindings", side_effect=ValueError("changed output")), \
            redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
        code = cli.main(["first-slice-bindings", "retained.json"])
    ensure(code == 1 and not out.getvalue() and "changed output" in err.getvalue(),
           "binding CLI published a stale verdict")
    with tempfile.TemporaryDirectory(prefix="holdfast-slice-cli-") as temporary:
        temp_dir = Path(temporary)
        bundle_dest = temp_dir / "exported"
        receipt_path = temp_dir / "retained.json"
        receipt_path.write_text("{}", encoding="utf-8")
        with patch.object(cli.holdfast_first_slice, "verify_bindings", return_value=expected) as verify, \
                patch.object(cli.holdfast_first_slice, "export_bundle") as export, \
                redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
            code = cli.main(["first-slice-bindings", str(receipt_path), "--export-bundle", str(bundle_dest)])
        ensure(code == 0 and not err.getvalue() and json.loads(out.getvalue()) == expected,
               "first-slice-bindings --export-bundle failed")
        ensure(verify.call_args.args[1] == receipt_path and export.called and bundle_dest.is_dir(),
               "first-slice-bindings --export-bundle did not export verified receipt")

        ccomp_path = temp_dir / "ccomp"
        with patch.object(cli.holdfast_first_slice, "verify_bindings", return_value=expected) as verify, \
                redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
            code = cli.main(["first-slice-bindings", str(bundle_dest), "--ccomp", str(ccomp_path)])
        ensure(code == 0 and not err.getvalue() and json.loads(out.getvalue()) == expected,
               "first-slice-bindings bundle --ccomp failed")
        ensure(verify.call_args.args[1] == bundle_dest
               and verify.call_args.kwargs == {"ccomp_path": ccomp_path},
               "first-slice-bindings bundle --ccomp forwarded wrong args")

        with redirect_stdout(out := StringIO()), redirect_stderr(err := StringIO()):
            code = cli.main(["first-slice-bindings", str(bundle_dest), "--export-bundle", str(temp_dir / "again")])
        ensure(code == 1 and not out.getvalue() and "original producer receipt" in err.getvalue(),
               "first-slice-bindings allowed exporting from an existing bundle directory")


def cases() -> list[Case]:
    return [Case("local producer source and dependency inventory", _source_inventory),
            Case("changed inputs withdraw first-slice publication", _publication_freshness),
            Case("retained first-slice identities and malformed refusals", _binding_checks),
            Case("portable packet bundle export, relocation and refusals", _portable_packet_bundle),
            Case("retained proof coverage and assumption consistency", _retained_coverage),
            Case("retained packet layout and source proofs and assumptions", _packet_proof_coverage),
            Case("stdout audit provenance preserves stderr diagnostics", _process_streams),
            Case("proof corruption binds the intended source and type refusal", _corruption_control_subjects),
            Case("retained capacity and semantic refusal coverage", _control_coverage),
            Case("live semantic refusal requires the failing call site", _live_control_location),
            Case("retained capability execution transcripts and images", _execution_coverage),
            Case("retained scalar error-branch image, refusal and passing trace", _scalar_cold_branch_coverage),
            Case("FreeHold target settings and changed compiler mode refusal", _freehold_target_settings),
            Case("explicit compiler replay requires the requested file", _explicit_compiler_path),
            Case("retained optional compiler availability and controls", _compiler_coverage),
            Case("retained compiler process subjects and rehashed contradictions", _compiler_process_coverage),
            Case("simulator transcripts refuse ambiguous verdicts and malformed traces", _simulator_transcript_integrity),
            Case("compiler observations retain complete stage streams", _compiler_observations),
            Case("ccomp assembly cache hits, invalidates, and skips bypass/failures", _compiler_cache_controls),
            Case("simulator observation preserves exact process streams", _simulator_observation),
            Case("first-slice output directory and inventory bounds", _output_bounds),
            Case("first-slice binding CLI and refusal", _cli_dispatch)]
