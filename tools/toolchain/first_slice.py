# SPDX-License-Identifier: Apache-2.0
"""Replay validator Rocq proofs, C lowering, optional FreeHold CompCert and Sail controls.
[Evidence scope](../../docs/language/first-release.md#first-slice-qualification)
"""

import copy
import json
import os
import re
import stat
import struct
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterator, Mapping
from concurrent.futures import ThreadPoolExecutor
from contextlib import AbstractContextManager, ExitStack, nullcontext
from dataclasses import dataclass
from pathlib import Path
from typing import Final, cast

from filelock import FileLock

from cheriasm import image
from toolchain import (
    HoldFastError,
    cheriasm_pin,
    commit_trace,
    corpus,
    dialect,
    env,
    gallina_module_name,
    graded_source,
    packet_bundle,
    packet_entry,
    packet_runtime,
    packet_trace,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain import compiler_diff as cd
from toolchain import (
    elaborate as holdfast_elaborate,
)
from toolchain import elaboration_check as replay
from toolchain import (
    parser as holdfast_parser,
)
from toolchain.atomic import publish_report
from toolchain.borrow_origins import ResultOutcome, ReturnPath
from toolchain.elaborate_types import (
    _INT_SPECS,
    CheckedElaboration,
    RuntimeSignature,
    RuntimeTyping,
    _int_term,
    _parse_numeric_magnitude,
)
from toolchain.hashing import (
    DigestLimitError,
    digest_stream,
    file_sha256,
    file_sha256_many,
    read_bounded,
)
from toolchain.hashing import sha256_bytes as _sha256
from toolchain.jsonutil import canonical_bytes, unique_object

TIMEOUT: Final = 120
EXAMPLE: Final = "examples/first_slice.hf"
_PACKET_EXECUTABLES: Final = ("WritePacket8", "CopyPacketToDst", "ComputePacketChecksum", "PrepareAndValidatePacket")
PACKET_LAYOUT_THEOREMS: Final = (
    "represented_backing_byte",
    "logical_disjoint_matches_backing",
    "framing_accepts_disjoint_backing",
    "valid_short_reaches_framing_refusal",
    "valid_overlap_reaches_framing_refusal",
    "mismatched_cursor_breaks_the_representation",
    "pre_metadata_descriptor_fields_readable",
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


@dataclass(frozen=True)
class PacketProof:
    unit: str
    module: str
    theorems: tuple[str, ...]

    @property
    def source(self) -> str:
        return f"tools/rocq/{self.unit}.v"

    def audit(self) -> str:
        return solver_ledger.build_audit_script(
            f"From HoldFastFirstSlice Require Import {self.unit}.",
            [f"{self.unit}.{self.module}.{name}" for name in self.theorems],
        )

    def commands(self, directory: Path) -> dict[str, list[str]]:
        logical_root = ["-R", str(directory), "HoldFastFirstSlice"]
        compiler = ["rocq", "c", "-q", *logical_root]
        return {
            f"{self.module}.compile.log": _opam([*compiler, f"{self.unit}.v"]),
            f"{self.module}.assumptions.log": _opam([*compiler, f"{self.module}Assumptions.v"]),
            f"{self.module}.kernel.log": _opam(["rocqchk", "-o", *logical_root, f"HoldFastFirstSlice.{self.unit}"]),
        }

    def evidence(self, assumption_output: str, kernel_output: str, allowed_axioms: tuple[str, ...]) -> dict[str, object]:
        _, statements_sha256 = solver_ledger.parse_full_audit(assumption_output, len(self.theorems), self.module, ())
        checked = re.findall(r"(?m)^@?([A-Za-z_][A-Za-z0-9_'.]*)\r?\n\s+:\s", assumption_output)
        targets = [f"{self.module}.{name}" for name in self.theorems]
        if checked != [solver_ledger.STATEMENT_AUDIT_MARKER, *targets]:
            raise ValueError(f"{self.unit} audit checks different statements")
        solver_ledger.audit_rocqchk_context(kernel_output, allowed_axioms=allowed_axioms)
        return {"theorems": list(self.theorems), "statements_sha256": statements_sha256}


PACKET_SPAN_PROOF: Final = PacketProof("packet_span_layout", "PacketSpanLayout", PACKET_LAYOUT_THEOREMS)
PACKET_LAYOUT: Final = PACKET_SPAN_PROOF.source
PACKET_SOURCE_PROOF: Final = PacketProof("packet_source_correspondence", "PacketSourceCorrespondence", (
    "validator_exit_matches_classifier",
    "framing_refusal_preserves_destination",
    "protocol_rejection_zeroes_work_area",
    "destination_suffix_is_preserved",
    "accepted_view_has_read_only_extent",
    "accepted_destination_bytes",
    "destination_metadata_preserved",
    "original_destination_suffix_is_preserved",
))
PACKET_PROOFS: Final = (PACKET_SPAN_PROOF, PACKET_SOURCE_PROOF)

RECEIPT_BYTES: Final = 16 * 1024 * 1024
ARTIFACT_ENTRIES: Final = 4_096
ARTIFACT_BYTES: Final = 256 * 1024 * 1024
PURECAP_CASES: Final = (("pass", "pass", 0), ("bounds-trap", "trap", cd.TRAP_BASE + 28),
                       ("tag-trap", "trap", cd.TRAP_BASE + 28),
                       ("perm-trap", "trap", cd.TRAP_BASE + 28), ("writable-view", "fail", 2))
# Handwritten control, startup and trap instruction families. The assembler also supports vector configuration.
PURECAP_CONTROL_ROWS: Final = tuple(dialect.TABLE[name] for name in (
    "addi", "addiw", "andi", "auipcc", "beq", "bne", "candperm", "cgetlen", "cgetperm", "cgettag",
    "cincoffsetimm", "cjal", "cjalr", "cmove", "csetaddr", "csetbounds", "cspecialrw",
    "csrrs", "lbu", "lc", "lui", "ori", "sb", "sc", "sd", "slli",
))
SCALAR_COLD_BRANCH_WORD: Final = 0x022180D7  # vadd.vv v1,v2,v3
SCALAR_COLD_BRANCH_ELF: Final = Path("scalar-cold-branch/vector-error-branch.elf")
PERTURBED_CASES: Final = (
    (4, "perturbed-empty-view-origin"),
    (6, "perturbed-full-view-origin"),
    (7, "perturbed-wrong-payload-byte"),
    (10, "perturbed-writable-partial-view"),
    (12, "perturbed-stale-trailing-byte"),
    (16, "perturbed-checksum-error-code"),
    (17, "perturbed-unscrubbed-checksum-dst"),
)
_VIEW_PERTURBATIONS: Final = {
    4: "if (out->ok.PayloadView.length == 0UL) out->ok.PayloadView.cursor = pkt->cursor + 4UL;",
    6: "if (out->ok.PayloadView.length == 4UL) out->ok.PayloadView.cursor = pkt->cursor + 4UL;",
    10: "if (out->ok.PayloadView.length == 2UL) out->ok.PayloadView.perm_write = 1;",
}
# A NUL line marks where to render the control after the returned view is initialized.
_VIEW_CONTROL_SITE: Final = re.compile(r"^( *)\x00\n", re.MULTILINE)
_HARNESS_CHECKS: Final = 20

QUALIFIED_Q39_CCOMP: Final = Path("/root/build/lane-q39-replan-20261203/qual-v2-1/qualified/compiler/ccomp")
DEFAULT_CCOMP_CANDIDATES: Final[tuple[str, ...]] = (
    "/root/build/lane-q39-replan-20261203/qual-v2-1/qualified/compiler/ccomp",
    "/root/build/lane-hf-q25ba-85b9462-20261127/ccomp-readonly/compiler/ccomp",
    "/root/build/lane-scalar-effects-20260926/kernel-protected-final/plain/ccomp",
    "/root/build/compiler-unblock-integration-20260921/compiler/ccomp",
)

EXPECTED_LAWS: Final[tuple[str, ...]] = (
    "LawInhabitedByteCase",
    "LawAllocZeroedRead",
    "LawReadOverWriteSame",
    "LawReadOverWriteOther",
    "LawLoopFramePreservesDisjointSuffix",
    "LawFillAndFrame",
    "LawSymbolicFillFrame",
    "LawSliceMetadataAndRead",
    "LawReadOnlyAndInvalidate",
    "LawDisjointCopyAndFrame",
    "LawCapacityInvarianceSmall",
    "LawCapacityInvarianceLarge",
)

EXPECTED_CONTRACT_OBLIGATIONS: Final[tuple[str, ...]] = (
    "PrepareAndValidatePacket_restores_0_Base",
    "PrepareAndValidatePacket_restores_0_Length",
    "PrepareAndValidatePacket_restores_0_Tag",
    "PrepareAndValidatePacket_restores_0_PermRead",
    "PrepareAndValidatePacket_restores_0_PermWrite",
    *(f"PrepareAndValidatePacket_ensures_{index}" for index in range(10)),
)

EXPECTED_SCENARIO_THEOREMS: Final[tuple[str, ...]] = (
    "ValidateEmptyPacketOk",
    "ValidateFullPacketOk",
    "ValidatePartialPacketScrubsStaleAndTrailingBytes",
    "RejectFramingShort",
    "RejectBadMagic",
    "RejectLengthOutOfBounds",
    "RejectChecksumScrubsDestinationAndRestores",
)


@dataclass(frozen=True)
class NegativeControl:
    name: str
    source: str
    expected_kind: str
    expected_substring: str
    expected_location: tuple[int, int]

    @classmethod
    def marked(cls, name: str, source: str, kind: str, message: str) -> NegativeControl:
        """Strip the single fixture marker and retain its one-based diagnostic location."""
        before, after = source.split("/*error*/")
        prefix = before.replace("\r\n", "\n").replace("\r", "\n")
        location = (prefix.count("\n") + 1, len(prefix.rpartition("\n")[2]) + 1)
        return cls(name, before + after, kind, message, location)

    def check_location(self, line: object, column: object) -> None:
        if type(line) is not int or type(column) is not int or (line, column) != self.expected_location:
            expected_line, expected_column = self.expected_location
            raise ValueError(f"negative control {self.name}: expected diagnostic at "
                             f"{expected_line}:{expected_column}, got {line}:{column}")


NEGATIVE_CONTROLS: Final[tuple[NegativeControl, ...]] = (
    NegativeControl.marked(
        "oob-read",
        """module HoldFast.FirstSlice.NegOobRead;
public definition u8 BadRead() =>
    let s = Span.AllocZeroed(64usize, 8usize) in
    /*error*/s[8usize];
""",
        "type",
        "cannot prove Span index is within Span.Length bounds",
    ),
    NegativeControl.marked(
        "oob-write",
        """module HoldFast.FirstSlice.NegOobWrite;
public definition Span<byte> BadWrite() =>
    let s = Span.AllocZeroed(64usize, 8usize) in
    /*error*/s.Write(8usize, 0x01u8);
""",
        "type",
        "cannot prove Span.Write index is within Span.Length bounds",
    ),
    NegativeControl.marked(
        "oob-slice",
        """module HoldFast.FirstSlice.NegOobSlice;
public definition Span<byte> BadSlice() =>
    let s = Span.AllocZeroed(64usize, 8usize) in
    /*error*/s.Slice(5usize, 4usize);
""",
        "type",
        "cannot prove Span.Slice subrange (offset + count <= Span.Length) is in bounds",
    ),
    NegativeControl.marked(
        "oob-fill",
        """module HoldFast.FirstSlice.NegOobFill;
public definition Span<byte> BadFill() =>
    let s = Span.AllocZeroed(64usize, 8usize) in
    /*error*/s.Fill(5usize, 4usize, 0x00u8);
""",
        "type",
        "cannot prove Span.Fill subrange (offset + count <= Span.Length) is in bounds",
    ),
    NegativeControl.marked(
        "overflow-slice-extent",
        """module HoldFast.FirstSlice.NegSliceExtent;
public definition Span<byte> SliceAt(Span<byte> s)
    requires s.CanRead
    => /*error*/s.Slice(usize.Max, 1usize);
""",
        "type",
        "integer addition on 'usize' may overflow",
    ),
    NegativeControl.marked(
        "overflow-fill-extent",
        """module HoldFast.FirstSlice.NegFillExtent;
public definition Span<byte> FillAt(Span<byte> s)
    requires s.CanWrite
    => /*error*/s.Fill(1usize, usize.Max, 0u8);
""",
        "type",
        "integer addition on 'usize' may overflow",
    ),
    NegativeControl.marked(
        "mutate-in-borrow",
        """module HoldFast.FirstSlice.NegMutateInBorrow;
public definition Span<byte> BadBorrowWrite(in Span<byte> pkt)
    requires pkt.CanRead
    requires pkt.CanWrite
    requires pkt.Length >= 4usize
=>
    /*error*/pkt.Write(0usize, 0xAAu8);
""",
        "type",
        "cannot mutate a read-only 'in Span<byte>' borrow",
    ),
    NegativeControl.marked(
        "mutate-readonly-view",
        """module HoldFast.FirstSlice.NegMutateReadOnly;
public definition Span<byte> BadViewWrite() =>
    let s = Span.AllocZeroed(64usize, 8usize) in
    let ro = s.ReadOnly() in
    /*error*/ro.Write(0usize, 0xAAu8);
""",
        "type",
        "cannot prove Span has valid tag and write permission (Span.CanWrite)",
    ),
    NegativeControl.marked(
        "mutate-readonly-record-view",
        """module HoldFast.FirstSlice.NegMutateRecordView;
public record ValidatedPacket<region 'dst>(usize CopiedBytes, in<'dst> Span<byte> PayloadView);
public Span<byte> BadRecordViewWrite<region 'dst>(ValidatedPacket<'dst> pkt)
    requires pkt.PayloadView.CanRead && pkt.PayloadView.Length >= 1usize
{
    var v = pkt.PayloadView;
    /*error*/v[0usize] = 0xAAu8;
    return v;
}
""",
        "type",
        "cannot mutate a read-only 'in' parameter",
    ),
    NegativeControl.marked(
        "read-invalidated-view",
        """module HoldFast.FirstSlice.NegReadInvalidated;
public definition u8 BadInvalidRead() =>
    let s = Span.AllocZeroed(64usize, 8usize) in
    let inv = s.Invalidate() in
    /*error*/inv[0usize];
""",
        "type",
        "cannot prove Span has valid tag and read permission (Span.CanRead)",
    ),
    NegativeControl.marked(
        "overlapping-copyprefix",
        """module HoldFast.FirstSlice.NegOverlapCopy;
public definition Span<byte> BadOverlapCopy() =>
    let s = Span.AllocZeroed(64usize, 8usize) in
    let sub = s.Slice(2usize, 4usize) in
    /*error*/s.CopyPrefix(sub, 4usize);
""",
        "type",
        "cannot prove Span.CopyPrefix source and destination extents are disjoint",
    ),
    NegativeControl.marked(
        "foreign-restore",
        """module HoldFast.FirstSlice.NegForeignRestore;
public definition Span<byte> BadRestore() =>
    let dst = Span.AllocZeroed(64usize, 8usize) in
    let other = Span.AllocZeroed(64usize, 4usize).Slice(0usize, 4usize) in
    /*error*/dst.Restore(other);
""",
        "type",
        "Span.Restore requires a slice derived from its parent",
    ),
    NegativeControl.marked(
        "broken-restores-contract",
        """module HoldFast.FirstSlice.NegBrokenRestores;
public definition Span<byte> BadRestores(/*error*/ref Span<byte> dst)
    requires dst.CanRead
    requires dst.CanWrite
    requires dst.Length >= 8usize
=>
    dst.Slice(0usize, 4usize);
""",
        "type",
        "assertion could not be established",
    ),
    NegativeControl.marked(
        "restore-then-return-view",
        """module HoldFast.FirstSlice.NegRestoreThenReturnView;
public Span<byte> BadReturnRestoredView(ref Span<byte> dst)
    ~> writes(dst)
    requires dst.CanRead && dst.CanWrite && dst.Length >= 8usize
{
    let roView = dst.Slice(0usize, 4usize).ReadOnly();
    dst.Restore(roView);
    /*error*/return roView;
}
""",
        "type",
        "cannot return a view borrowed from a span that was already restored",
    ),
    NegativeControl.marked(
        "capability-fabrication",
        """module HoldFast.FirstSlice.NegCapabilityFabrication;
public Span<byte> BadFabricate(usize addr)
{
    return /*error*/Span.AllocZeroed(addr, 8usize);
}
""",
        "type",
        "Span.AllocZeroed(base, length) is a specification constructor",
    ),
    NegativeControl.marked(
        "missing-write-effect",
        """module HoldFast.FirstSlice.NegMissingWriteEffect;
public Unit BadWriteEffect(ref Span<byte> dst, in Span<byte> pkt)
    /*error*/~> reads(dst), reads(pkt)
    requires dst.CanRead && dst.CanWrite && dst.Length >= 1usize
{
    dst[0usize] = 0x00u8;
}
""",
        "type",
        "callable mutates parameter 'dst' not declared in ~> writes(...)",
    ),
    NegativeControl.marked(
        "wrong-expected-byte",
        """module HoldFast.FirstSlice.NegWrongByte;
theorem BadByte()
    ensures
        let s = Span.AllocZeroed(64usize, 8usize).Write(0usize, 0x10u8) in
        s[0usize] == 0x99u8
proof {
    let s = Span.AllocZeroed(64usize, 8usize).Write(0usize, 0x10u8);
    /*error*/assert s[0usize] == 0x99u8;
}
""",
        "type",
        "assertion could not be established",
    ),
    NegativeControl.marked(
        "stale-input-leak",
        """module HoldFast.FirstSlice.NegStaleLeak;
theorem BadStale()
    ensures
        let dirty = Span.AllocZeroed(64usize, 8usize).Fill(0usize, 8usize, 0xEEu8) in
        let cleaned = dirty.Fill(0usize, 8usize, 0x00u8) in
        cleaned[6usize] == 0xEEu8
proof {
    let dirty = Span.AllocZeroed(64usize, 8usize).Fill(0usize, 8usize, 0xEEu8);
    let cleaned = dirty.Fill(0usize, 8usize, 0x00u8);
    /*error*/assert cleaned[6usize] == 0xEEu8;
}
""",
        "type",
        "assertion could not be established",
    ),
    NegativeControl.marked(
        "loop-frame-overlap",
        """module HoldFast.FirstSlice.NegLoopFrameOverlap;
public theorem BadLoopFrame(ref Span<byte> s, usize bound, usize frameIdx)
    requires s.CanRead && s.CanWrite
    requires bound <= s.Length
    requires frameIdx < bound && frameIdx < s.Length
    ensures s[frameIdx] == old(s[frameIdx])
proof {
    foreach (let i in 0usize..bound)
        invariant i <= bound
        invariant s.CanRead && s.CanWrite && s.Length == old(s.Length)
        /*error*/invariant s[frameIdx] == old(s[frameIdx])
        decreases bound - i
    {
        s[i] = 0xAAu8;
    }
    assert s[frameIdx] == old(s[frameIdx]);
}
""",
        "type",
        "loop invariant could not be established on loop inductive step",
    ),
)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _inputs(root: Path) -> dict[str, str]:
    """Bind the local producer implementation, syntax, locks and encoding data."""
    paths = {EXAMPLE, *(proof.source for proof in PACKET_PROOFS), "tools/run.py", "tools/pyproject.toml", "tools/uv.lock",
             "tools/opam/rocq.lock", "tools/opam/menhir.lock",
             *dialect.assembly_inputs(root)}
    paths.update(f"tools/toolchain/parser/{name}" for name in holdfast_parser.SOURCES)
    paths.update(f"tools/rocq/{name}" for name in graded_source.SUPPORT_FILES)
    paths.update(path.relative_to(root).as_posix()
                 for path in (root / "tools/toolchain").rglob("*.py"))
    authored = {name: root / name for name in sorted(paths)}
    files = list(authored.values())
    # Preserve distinct names on Windows directories that opt into case sensitivity.
    if len(set(files)) != len(files):
        return {name: file_sha256(path) for name, path in authored.items()}
    digests = file_sha256_many(files)
    return {name: digests[path] for name, path in authored.items()}


def verify_committed_inputs(root: Path, inputs: Mapping[str, str], closure: Mapping[str, str]) -> None:
    """Bind a checked receipt to Git and the [external assembler](../README.md#shared-cheri-assembler)."""
    pin = "tools/cheriasm-pin.json"
    pin_sha = closure.get(pin)
    if pin_sha is None or inputs.get(pin) != pin_sha:
        raise ValueError(f"packet receipt requires the committed {pin}")
    if dialect.TABLE_PATH not in inputs:
        raise ValueError(f"packet receipt lacks {dialect.TABLE_PATH}")
    prefix = "tools/cheriasm/"
    if any(path.startswith(prefix) for path in closure):
        raise ValueError("packet source closure contains tracked CheriAsm files")
    files = cheriasm_pin.verified_files(root / "tools", pin_sha)
    external = {prefix + name: digest for name, digest in files.items()}
    for path in sorted(inputs.keys() | external.keys()):
        expected = external.get(path) if path.startswith(prefix) else closure.get(path)
        if expected is None or inputs.get(path) != expected:
            raise ValueError(f"packet replay input differs from the committed source or CheriAsm pin: {path}")


def _revision(root: Path) -> str:
    revisions = corpus._git(root, "log", "-1", "--format=%H%x00")
    if len(revisions) != 1 or re.fullmatch(r"[0-9a-f]{40,64}", revisions[0]) is None:
        raise ValueError("first-slice producer revision is unavailable")
    return revisions[0]


def _execution_inputs(ccomp_path: Path | None) -> dict[str, object]:
    compiler = _resolve_ccomp(ccomp_path)
    loaded = env.load(toolchain=False)
    files = {"simulator": loaded.simulator, "profile": loaded.profile,
             "python": Path(sys.executable)}
    if compiler is not None:
        files["ccomp"] = compiler
    return {"files": {name: {"path": str(path.resolve()), "sha256": file_sha256(path)}
                      for name, path in files.items()},
            "compcert_available": compiler is not None, "python_version": sys.version}


def _receipt_directory(name: str, parent: Path, prefix: str) -> Path:
    path = Path(name)
    if (not path.is_absolute() or not path.is_dir() or path.is_symlink()
            or path.resolve().parent != parent.resolve()
            or re.fullmatch(re.escape(prefix) + r"[a-z0-9_]+", path.name) is None):
        raise ValueError("first-slice receipt directory is outside its local output scope")
    return path


def _artifacts(directory: Path) -> dict[str, str]:
    """Inventory retained outputs without including the self-referential journal."""
    files: dict[str, str] = {}
    size = 0
    if directory.is_symlink() or directory.is_junction() or not directory.is_dir():
        raise ValueError("first-slice output directory is missing or redirected")
    for index, path in enumerate(directory.rglob("*"), 1):
        if index > ARTIFACT_ENTRIES:
            raise ValueError("first-slice output inventory exceeds its entry bound")
        if path.is_symlink() or path.is_junction():
            raise ValueError("first-slice output contains an alias")
        if not path.is_dir() and not stat.S_ISREG(path.lstat().st_mode):
            raise ValueError("first-slice output contains a nonregular subject")
        if path.is_file() and path != directory / "attempt.json":
            with path.open("rb") as stream:
                try:
                    digest, length = digest_stream(stream, chunk_size=65_536, limit=ARTIFACT_BYTES - size)
                except DigestLimitError as error:
                    raise ValueError("first-slice output inventory exceeds its byte bound") from error
            size += length
            files[str(path)] = digest
    if not files:
        raise ValueError("first-slice output inventory is empty")
    return dict(sorted(files.items()))


def _reported_outputs(report: dict[str, object]) -> dict[str, str]:
    """Recheck the producer's explicit source and generated-output identities."""
    outputs: dict[str, str] = {}
    for field in ("source", "gallina", "lowered_c"):
        name, digest = report.get(field), report.get(f"{field}_sha256")
        if not isinstance(name, str) or not isinstance(digest, str):
            raise TypeError(f"first-slice {field} identity is missing or malformed")
        _require(file_sha256(Path(name)) == digest,
                 f"first-slice {field} changed after its producer observation")
        outputs[name] = digest
    return outputs


def _stream_identity(stdout: str, stderr: str) -> dict[str, object]:
    streams = {"stdout": stdout.encode("utf-8"), "stderr": stderr.encode("utf-8")}
    return {key: value for name, raw in streams.items()
            for key, value in ((f"{name}_bytes", len(raw)), (f"{name}_sha256", _sha256(raw)))}


def _read_retained_stdout(step: dict[str, object], *, raw: bytes | None = None) -> bytes:
    """Recover the explicitly bound stdout prefix without filtering process diagnostics."""
    if raw is None:
        raw = Path(str(step["log"])).read_bytes()
    stdout_bytes, stderr_bytes = step.get("stdout_bytes"), step.get("stderr_bytes")
    if (type(stdout_bytes) is not int or type(stderr_bytes) is not int
            or stdout_bytes < 0 or stderr_bytes < 0 or stdout_bytes + stderr_bytes != len(raw)):
        raise ValueError("first-slice receipt process stream lengths are malformed")
    stdout, stderr = raw[:stdout_bytes], raw[stdout_bytes:]
    if step.get("stdout_sha256") != _sha256(stdout) or step.get("stderr_sha256") != _sha256(stderr):
        raise ValueError("first-slice receipt process stream hashes changed")
    return stdout


def validate_simulator_transcript(transcript: str, returncode: int, *,
                                  text: memoryview | None = None) -> tuple[str, int | None, list[str]]:
    """Require one unambiguous terminal verdict and validate each declared trace row."""
    terminals: list[str] = []
    instruction_order = -1
    for raw in transcript.splitlines():
        line = raw.rstrip()
        if line.lstrip().startswith(("SUCCESS", "FAILURE")):
            terminal = re.fullmatch(r"(?:SUCCESS|FAILURE: ([0-9]+)(?: \(0x([0-9a-fA-F]{8})\))?)", line)
            if terminal is None:
                raise ValueError("first-slice simulator terminal verdict is malformed")
            if terminal[2] is not None and int(terminal[2], 16) != int(terminal[1]):
                raise ValueError("first-slice simulator terminal decimal and hexadecimal codes disagree")
            terminals.append(line)
        parts = line.split()
        if not parts or parts[0] not in {"I", "X", "S", "C", "R", "W", "T"}:
            continue
        if terminals:
            raise ValueError("first-slice simulator commit record follows its terminal verdict")
        if not line.isascii() or commit_trace.RECORD_RE.fullmatch(line) is None:
            raise ValueError("first-slice simulator commit record is malformed")
        if parts[0] == "I":
            order = int(parts[1])
            if order != instruction_order + 1:
                raise ValueError("first-slice simulator retirement sequence is incomplete or out of order")
            instruction_order = order
            if text is not None:
                pc, word = int(parts[2], 16), int(parts[3], 16)
                at = pc - cd.asm.TEXT_BASE
                if order == 0 and at != 0:
                    raise ValueError(f"first-slice simulator initial PC {pc:#x} differs from image entry"
                                     f" {cd.asm.TEXT_BASE:#x}")
                if at < 0 or at % 4 or at + 4 > len(text) or struct.unpack_from("<I", text, at)[0] != word:
                    raise ValueError(f"first-slice simulator instruction {word:#010x} at PC {pc:#x}"
                                     " disagrees with the linked executable text")
        elif instruction_order < 0:
            raise ValueError("first-slice simulator effect precedes its first instruction")
        elif parts[0] in {"R", "W"}:
            width = int(parts[2])
            if width < 1 or len(parts[4]) != width * 2:
                raise ValueError("first-slice simulator memory record width differs from its value")
    if len(terminals) != 1 or "trap loop" in transcript or instruction_order < 0:
        raise ValueError("first-slice simulator transcript lacks an unambiguous completed execution")
    verdict, code, _ = cd.htif_verdict("\n".join(terminals), returncode)
    if verdict == "no-verdict":
        raise ValueError("first-slice simulator process contradicts its terminal verdict")
    return verdict, code, commit_trace.normalize_records(transcript.splitlines())


def _corrupted_proof(gallina: str) -> str:
    return gallina + (
        "\nDefinition holdfast_corrupted_check : @Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool "
        "Corelib.Init.Datatypes.true Corelib.Init.Datatypes.false := "
        "@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.bool Corelib.Init.Datatypes.true.\n"
    )


def _check_corruption_refusal(gallina: str, code: int, transcript: str) -> None:
    """Require a normal checker refusal at the deliberately false appended definition."""
    sites = re.findall(r'File "([^"\n]+)", line ([0-9]+), characters [0-9]+-[0-9]+:\s*Error:', transcript)
    if (code <= 0 or len(sites) != 1 or Path(sites[0][0]).name != "FirstSliceCorrupted.v"
            or sites[0][1] != str(gallina.count("\n") + 2) or transcript.count("Error:") != 1
            or "has type" not in transcript or "while it is expected to have type" not in transcript):
        raise ValueError("first-slice proof-corruption control did not reach its intended type refusal")


def _verify_retained_proof_steps(report: dict[str, object], directory: Path,
                                 artifacts: dict[str, object]) -> dict[str, bytes]:
    """Bind every declared process observation and the required local proof steps."""
    steps = report.get("steps")
    if not isinstance(steps, list) or not steps or len(steps) > ARTIFACT_ENTRIES:
        raise ValueError("first-slice receipt process coverage is missing or exceeds its bound")
    required = {
        "FirstSlice.compile.log": _opam(["rocq", "c", "-q", "-R", str(directory),
                                          "HoldFastFirstSlice", "FirstSlice.v"]),
        "FirstSlice.assumptions.log": _opam(["rocq", "c", "-q", "-R", str(directory),
                                              "HoldFastFirstSlice", "FirstSliceAssumptions.v"]),
        "FirstSlice.kernel.log": _opam(["rocqchk", "-o", "-R", str(directory), "HoldFastFirstSlice",
                                         "HoldFastFirstSlice.FirstSlice"]),
        "CapSmall.compile.log": _opam(["rocq", "c", "-q", "-R", str(directory),
                                        "HoldFastFirstSlice", "CapSmall.v"]),
        "CapLarge.compile.log": _opam(["rocq", "c", "-q", "-R", str(directory),
                                        "HoldFastFirstSlice", "CapLarge.v"]),
        "CapGate.kernel.log": _opam(["rocqchk", "-o", "-R", str(directory), "HoldFastFirstSlice",
                                      "HoldFastFirstSlice.CapSmall", "HoldFastFirstSlice.CapLarge"]),
        "FirstSliceCorrupted.compile.log": _opam(["rocq", "c", "-q", "-R", str(directory),
                                                   "HoldFastFirstSlice", "FirstSliceCorrupted.v"]),
    }
    for proof in PACKET_PROOFS:
        required.update(proof.commands(directory))
    covered: dict[str, bytes] = {}
    for step in steps:
        if not isinstance(step, dict):
            raise TypeError("first-slice receipt process observation is malformed")
        command, log = step.get("command"), step.get("log")
        native = "cwd" in step or "returncode" in step
        if native:
            working, code = step.get("cwd"), step.get("returncode")
            _require(not any(key in step for key in ("directory", "exit", "status")),
                     "first-slice receipt mixes process producer formats")
        else:
            working, code = step.get("directory"), step.get("exit")
            _require(step.get("status") == "passed" and step.get("expected_refusal", False) is False,
                     "first-slice receipt replay probe did not pass")
        refused = step.get("expected_refusal", False)
        if (not isinstance(command, list) or not command or len(command) > 128
                or any(not isinstance(argument, str) or not argument for argument in command)
                or type(code) is not int or type(refused) is not bool
                or working != str(directory) or not isinstance(log, str)
                or log not in artifacts or step.get("log_sha256") != artifacts[log]
                or Path(log).parent != directory):
            raise ValueError("first-slice receipt process observation is not bound to retained output")
        name = Path(log).name
        if refused != (name == "FirstSliceCorrupted.compile.log") or (code != 0) != refused:
            raise ValueError("first-slice receipt process verdict contradicts its declared coverage")
        if name in required:
            if not native or command != required[name]:
                raise ValueError("first-slice receipt proof command differs from its declared subject")
            if name in covered:
                raise ValueError("first-slice receipt repeats a required proof observation")
            covered[name] = _read_retained_stdout(step)
            if refused:
                _check_corruption_refusal((directory / "FirstSlice.v").read_text(encoding="utf-8"),
                                          code, Path(log).read_text(encoding="utf-8"))
    if covered.keys() != required.keys() or report.get("proof_corruption_refused") is not True:
        raise ValueError("first-slice receipt omits required local proof or corruption coverage")
    return covered


def _verify_retained_negative_controls(report: dict[str, object], directory: Path,
                                       artifacts: dict[str, object]) -> None:
    """Require the declared capacity and semantic-refusal coverage without replay."""
    capacity = report.get("capacity_invariance")
    fields = {"small_capacity", "large_capacity", "obligation_count", "work_steps",
              "reduction_steps", "gallina_bytes", "kernel_checked"}
    if (not isinstance(capacity, dict) or capacity.keys() != fields
            or capacity.get("small_capacity") != "8usize"
            or capacity.get("large_capacity") != "1_000_000_000usize"
            or capacity.get("kernel_checked") is not True):
        raise ValueError("first-slice receipt capacity coverage is missing or malformed")
    for field in ("obligation_count", "work_steps", "reduction_steps", "gallina_bytes"):
        count = capacity.get(field)
        if type(count) is not int or count < (0 if field == "reduction_steps" else 1):
            raise ValueError("first-slice receipt capacity metrics are malformed")
    for stem in ("CapSmall", "CapLarge"):
        for extension in ("hf", "v", "vo"):
            if str(directory / f"{stem}.{extension}") not in artifacts:
                raise ValueError("first-slice receipt omits a required capacity proof artifact")
        literal = capacity["small_capacity" if stem == "CapSmall" else "large_capacity"]
        if (directory / f"{stem}.hf").read_bytes() != _capacity_fixture(str(literal)):
            raise ValueError("first-slice receipt capacity source differs from its declared subject")
        if len((directory / f"{stem}.v").read_bytes()) != capacity["gallina_bytes"]:
            raise ValueError("first-slice receipt capacity size differs from retained Gallina")
    controls = report.get("negative_controls")
    if (not isinstance(controls, list) or len(controls) != len(NEGATIVE_CONTROLS)
            or type(report.get("negative_controls_count")) is not int
            or report["negative_controls_count"] != len(NEGATIVE_CONTROLS)):
        raise ValueError("first-slice receipt semantic-refusal coverage is incomplete")
    expected = {control.name: control for control in NEGATIVE_CONTROLS}
    seen: set[str] = set()
    for row in controls:
        if not isinstance(row, dict) or not isinstance(row.get("name"), str):
            raise TypeError("first-slice receipt semantic-refusal observation is malformed")
        name = row["name"]
        control = expected.get(name)
        if (control is None or name in seen or row.get("parsed_surface") is not True
                or row.get("category") != control.expected_kind
                or not isinstance(row.get("message"), str)
                or control.expected_substring not in row["message"]):
            raise ValueError("first-slice receipt semantic-refusal subject or verdict changed")
        control.check_location(row.get("line"), row.get("column"))
        path = directory / "negative-controls" / f"{name}.hf"
        if str(path) not in artifacts or path.read_bytes() != control.source.encode("utf-8"):
            raise ValueError("first-slice receipt semantic-refusal source differs from its declared subject")
        seen.add(name)


def _verify_retained_simulator_process(process: object, elf: Path, simulator: str, profile: str,
                                       artifacts: dict[str, object], text: memoryview) -> tuple[str, int | None, list[str]]:
    log = elf.with_suffix(".sail.log")
    command = [simulator, "--config", profile, "--trace-commit", "--inst-limit", str(cd.INST_LIMIT),
               "--terminal-log", str(elf.with_suffix(".term")), str(elf)]
    if (not isinstance(process, dict) or process.get("command") != command
            or type(process.get("returncode")) is not int or process["returncode"] < 0
            or process.get("log") != str(log) or str(log) not in artifacts
            or process.get("log_sha256") != artifacts[str(log)] or str(elf) not in artifacts):
        raise ValueError("first-slice receipt simulator process subject changed")
    raw = log.read_bytes()
    if _sha256(raw) != artifacts[str(log)]:
        raise ValueError("first-slice receipt simulator log changed")
    _read_retained_stdout(process, raw=raw)
    return validate_simulator_transcript(raw.decode("utf-8"), process["returncode"], text=text)


def _verify_retained_execution(report: dict[str, object], directory: Path,
                               artifacts: dict[str, object]) -> dict[str, object] | None:
    """Compare the retained summaries with observations derived from their artifacts."""
    execution, runs, compiler = (report.get(key) for key in ("execution_inputs", "purecap_cheri_runs", "compcert_sail"))
    if not isinstance(runs, dict) or any(not isinstance(row, dict) for row in runs.values()):
        raise ValueError("first-slice receipt capability execution coverage is incomplete")
    if not isinstance(compiler, dict):
        raise TypeError("first-slice receipt CompCert coverage is malformed")
    if isinstance(execution, dict) and compiler.get("available") is not execution.get("compcert_available"):
        raise ValueError("first-slice receipt CompCert availability contradicts execution identity")
    purecap, compcert, entry = _derive_execution(
        execution, {name: row.get("process") for name, row in runs.items()},
        report.get("scalar_cold_branch"), compiler.get("programs"), directory, artifacts,
    )
    for mode, derived in purecap.items():
        expected = {key: value for key, value in derived.items() if key != "process"}
        retained = {key: runs[mode].get(key) for key in expected}
        if canonical_bytes(retained) != canonical_bytes(expected):
            raise ValueError("first-slice receipt capability image, trace or verdict changed")
    if compcert == {"available": False}:
        if compiler != compcert or compiler.get("available") is not False:
            raise ValueError("first-slice receipt unavailable CompCert carries execution claims")
    else:
        expected = {key: value for key, value in compcert.items() if key != "programs"}
        retained = {key: compiler.get(key) for key in expected}
        if canonical_bytes(retained) != canonical_bytes(expected):
            raise ValueError("first-slice receipt CompCert subjects, execution summary or controls changed")
    return entry


def _derive_execution(
    execution: object, purecap_processes: dict[str, object], cold_branch: object, programs: object,
    directory: Path, artifacts: dict[str, object],
) -> tuple[dict[str, dict[str, object]], dict[str, object], dict[str, object] | None]:
    if not isinstance(execution, dict) or not isinstance(execution.get("files"), dict):
        raise TypeError("first-slice receipt execution identities are malformed")
    files = execution["files"]
    for key in ("simulator", "profile"):
        if not isinstance(files.get(key), dict) or not isinstance(files[key].get("path"), str):
            raise TypeError("first-slice receipt simulator or profile identity is missing")
    if purecap_processes.keys() != {case[0] for case in PURECAP_CASES}:
        raise ValueError("first-slice receipt capability execution coverage is incomplete")
    available = execution.get("compcert_available")
    if type(available) is not bool or ("ccomp" in files) is not available:
        raise ValueError("first-slice receipt CompCert availability contradicts execution identity")
    simulator, profile = files["simulator"]["path"], files["profile"]["path"]
    purecap: dict[str, dict[str, object]] = {}
    for mode, verdict, code in PURECAP_CASES:
        process = purecap_processes[mode]
        elf = directory / f"purecap_{mode}.elf"
        retained_image = elf.read_bytes()
        control_text = _check_purecap_control_image(retained_image)
        observation = _verify_retained_simulator_process(process, elf, simulator, profile, artifacts, control_text)
        observed_verdict, observed_code, records = observation
        refused, regenerated, _, image_bytes = cd.assemble_bytes_cached(_purecap_cheri_asm_stream(mode), elf.stem)
        if (refused or regenerated != retained_image
                or (observed_verdict, observed_code) != (verdict, code) or not records):
            raise ValueError("first-slice receipt capability image, trace or verdict changed")
        purecap[mode] = {"verdict": verdict, "code": code, "records": len(records),
                         "trace_digest": commit_trace.digest(records), "cap_roundtrip": cd.cap_roundtrip(records),
                         "image_bytes": image_bytes, "process": process}
        if mode == "pass":
            _verify_retained_scalar_cold_branch(cold_branch, directory, artifacts, simulator, profile,
                                                retained_image, observation)
    if not available:
        return purecap, {"available": False}, None
    compiler, entry = _derive_compilation(programs, files, directory, artifacts)
    return purecap, compiler, entry


def _derive_compilation(programs: object, files: dict[str, object], directory: Path,
                        artifacts: dict[str, object]) -> tuple[dict[str, object], dict[str, object]]:
    """Bind each compiler reading and derive its summary from retained process subjects."""
    clight, assembly = directory / "first_slice/first_slice.light.c", directory / "first_slice/first_slice.s"
    compiler_file = files["ccomp"]
    if (not isinstance(compiler_file, dict) or not isinstance(compiler_file.get("path"), str)
            or not isinstance(compiler_file.get("sha256"), str)
            or str(clight) not in artifacts or str(assembly) not in artifacts):
        raise ValueError("first-slice receipt CompCert subjects changed")
    compiler: dict[str, object] = {
        "available": True, "ccomp_path": compiler_file["path"], "ccomp_sha256": compiler_file["sha256"],
        "clight_path": str(clight), "clight_sha256": artifacts[str(clight)],
        "asm_sha256": artifacts[str(assembly)],
        "programs": programs, "perturbed_controls": [
            {"name": label, "check_id": check, "verdict": "fail", "target_code": check, "interp_code": check}
            for check, label in PERTURBED_CASES
        ],
    }
    expected = {"first_slice": 0, **{label: check for check, label in PERTURBED_CASES}}
    if not isinstance(programs, list) or len(programs) != len(expected):
        raise ValueError("first-slice receipt compiler process coverage is incomplete")
    ccomp, simulator, profile = (cast("dict[str, object]", files[key])["path"]
                                for key in ("ccomp", "simulator", "profile"))
    command = [ccomp, env.typed_ccomp_flag(), "-dclight"]
    seen: set[str] = set()
    entry_observations: dict[str, object] = {}
    for program in programs:
        if not isinstance(program, dict) or not isinstance(program.get("name"), str):
            raise TypeError("first-slice receipt compiler program is malformed")
        name = program["name"]
        if (name not in expected or name in seen or type(program.get("expect")) is not int
                or program["expect"] != expected[name]):
            raise ValueError("first-slice receipt compiler program subject changed")
        seen.add(name)
        fresh, interpreted = directory / name, directory / f"{name}.interp"
        source, unit, interp_unit = directory / f"{name}.c", fresh / f"{name}.i", interpreted / f"{name}.i"
        assembly, elf = fresh / f"{name}.s", directory / f"{name}.elf"
        subjects = ((source, "source_sha256"), (unit, "preprocessed_sha256"),
                    (interp_unit, "preprocessed_sha256"))
        if any(str(path) not in artifacts or artifacts[str(path)] != program.get(field)
               for path, field in subjects) or str(assembly) not in artifacts or str(elf) not in artifacts:
            raise ValueError("first-slice receipt compiler source or effective input changed")
        required = {
            str(fresh / f"{name}.preprocess.log"):
                ([*command, "-E", source.name, "-o", str(unit)], str(directory)),
            str(fresh / f"{name}.compile.log"):
                ([*command, "-S", unit.name, "-o", assembly.name], str(fresh)),
            str(interpreted / f"{name}.interpret.log"):
                ([*command, "-interp", interp_unit.name], str(interpreted)),
            str(directory / f"{name}.sail.log"):
                ([simulator, "--config", profile, "--trace-commit", "--inst-limit", str(cd.INST_LIMIT),
                  "--terminal-log", str(directory / f"{name}.term"), str(elf)], None),
        }
        processes = program.get("processes")
        if not isinstance(processes, list) or len(processes) != len(required):
            raise ValueError("first-slice receipt compiler process coverage is incomplete")
        observed: dict[str, str] = {}
        linked = elf.read_bytes()
        text = _linked_text(linked)
        records: list[str] = []
        for process in processes:
            if not isinstance(process, dict) or not isinstance(process.get("log"), str):
                raise TypeError("first-slice receipt compiler process is malformed")
            log = process["log"]
            process_exit = expected[name] if log.endswith(".interpret.log") else 0
            if (log not in required or log in observed or process.get("command") != required[log][0]
                    or process.get("cwd") != required[log][1] or log not in artifacts
                    or process.get("log_sha256") != artifacts[log]
                    or type(process.get("returncode")) is not int or process["returncode"] < 0
                    or (not log.endswith(".sail.log") and process["returncode"] != process_exit)):
                raise ValueError("first-slice receipt compiler process subject or verdict changed")
            raw = Path(log).read_bytes()
            if _sha256(raw) != artifacts[log]:
                raise ValueError("first-slice receipt compiler process log changed")
            stdout = _read_retained_stdout(process, raw=raw).decode("utf-8")
            observed[log] = stdout
            if log.endswith(".interpret.log"):
                ended = cd._TERMINATED_RE.findall(stdout)
                if len(ended) != 1 or int(ended[0]) != expected[name]:
                    raise ValueError("first-slice receipt interpreter transcript contradicts its verdict")
            elif log.endswith(".sail.log"):
                transcript = raw.decode("utf-8")
                verdict, code, records = validate_simulator_transcript(transcript, process["returncode"], text=text)
                if ((verdict, code) != ("pass" if expected[name] == 0 else "fail", expected[name])
                        or not records):
                    raise ValueError("first-slice receipt compiler target transcript contradicts its verdict")
                if name == "first_slice":
                    compiler.update(interp_exit_code=0, sail_verdict=verdict, sail_records=len(records),
                                    sail_trace_digest=commit_trace.digest(records),
                                    sail_cap_roundtrip=cd.cap_roundtrip(records))
        assembly_raw = assembly.read_bytes()
        if _sha256(assembly_raw) != artifacts[str(assembly)]:
            raise ValueError("first-slice receipt compiler assembly changed")
        stream = assembly_raw.decode("utf-8")
        refused, regenerated, symbol_items, image_bytes = cd.assemble_bytes_cached(stream, name)
        if (refused or regenerated != linked
                or type(program.get("image_bytes")) is not int or program["image_bytes"] != image_bytes):
            raise ValueError("first-slice receipt compiler image differs from retained assembly")
        labels = dict(symbol_items)
        if name == "first_slice":
            compiler["asm_lines"] = len(stream.splitlines())
        addresses = range(cd.asm.TEXT_BASE, cd.asm.TEXT_BASE + len(text))
        entry_observations[name] = packet_entry.observe(records, labels, addresses, expected[name])
    return compiler, entry_observations


def _packet_word_sites(operations: list[dict[str, object]]) -> dict[tuple[int, int], dict[str, object]]:
    sites: dict[tuple[int, int], dict[str, object]] = {}
    for op in operations:
        if op.get("operation") in {"+", "-", "*", "/", "%"}:
            if op.get("operation") != "+" or op.get("width") != "usize":
                raise ValueError(
                    f"partial word operation {op.get('operation')!r} ({op.get('width')}) lacks a checked guard theorem"
                )
            start, end = cast("list[int]", op["span"])
            if (start, end) in sites:
                raise ValueError(f"packet word operation has repeated lowering at bytes {start}..{end}")
            sites[start, end] = op
    return sites


def _check_packet_return_paths(checked: CheckedElaboration, result_returns: list[ReturnPath]) -> tuple[ReturnPath, ...]:
    validator = _PACKET_EXECUTABLES[-1]
    checked_returns = next((item.paths for item in checked.borrow_origins if item.callable == validator), ())
    if not checked_returns or tuple(sorted(result_returns, key=lambda path: path.span)) != checked_returns:
        raise ValueError("lowered packet result returns differ from the checked return origins")
    return checked_returns


def _lowering_provenance(
    checked: CheckedElaboration,
    generated: str,
    operations: list[dict[str, object]],
    correspondence: dict[str, object],
    word_sites: dict[tuple[int, int], dict[str, object]],
    result_returns: list[ReturnPath],
) -> dict[str, object]:
    guards: dict[tuple[int, int], list[str]] = {}
    module = gallina_module_name(checked.module)
    for name in solver_ledger.word_exports(checked.gallina):
        _, start, end, _ = name.rsplit("_", 3)
        guards.setdefault((int(start), int(end)), []).append(f"{module}.{name}")
    if guards.keys() != word_sites.keys():
        raise ValueError("emitted packet word equations do not cover the lowered operation sites")
    checked_returns = _check_packet_return_paths(checked, result_returns)
    return {
        "schema": 2,
        "source_sha256": checked.source_sha256,
        "syntax_sha256": _sha256(checked.syntax),
        "gallina_sha256": _sha256(checked.gallina.encode()),
        "lowered_c_sha256": _sha256(generated.encode()),
        "integer_arithmetic_and_literals": operations,
        "executable_signatures": correspondence["executable_signatures"],
        "resolved_calls": correspondence["resolved_calls"],
        "packet_return_paths": [
            {"span": list(path.span), "outcome": path.outcome, "observed_inputs": list(path.observed_inputs)}
            for path in checked_returns
        ],
        "partial_word_guards": [
            {**operation, "guard_theorems": guards[site]} for site, operation in word_sites.items()
        ],
    }


def _elaborate_packet(
    source: bytes, parsed: object, *, phase: Callable[[str], AbstractContextManager[object]] = nullcontext,
) -> CheckedElaboration:
    def additions(value: object) -> Iterator[tuple[int, int]]:
        if isinstance(value, dict):
            kind = value.get("kind")
            if kind in {"assert", "proof", "contract"}:
                return
            if kind == "binary" and _node_text(value["operator"]) == "+":
                start, end = cast("list[int]", value["span"])
                yield start, end
            for child in value.values():
                yield from additions(child)
        elif isinstance(value, list):
            for child in value:
                yield from additions(child)

    declarations = _extract_decl_map(parsed)
    selection = frozenset(site for name in _PACKET_EXECUTABLES
                          for site in additions(declarations.get(name, {}).get("body")))
    return holdfast_elaborate._checked_elaboration(
        source, parsed, phase=phase, require_word_proofs=selection, observe_borrow_origins=True,
    )[0]


def packet_gallina(root: Path) -> bytes:
    """Elaborate the checkout's validator with the first-slice qualification settings."""
    source = holdfast_parser.read_source(root / EXAMPLE)
    with holdfast_parser.cached_build(root) as compiled:
        parsed = holdfast_parser.parse_source(compiled, source, surface=True)
    return _elaborate_packet(source, parsed).gallina.encode("utf-8")


def _packet_lowering(
    source: bytes, parsed: object, checked: CheckedElaboration, controls: tuple[tuple[int, str], ...],
) -> tuple[dict[int, str], dict[str, object]]:
    operations: list[dict[str, object]] = []
    correspondence: dict[str, object] = {}
    result_returns: list[ReturnPath] = []
    sources = _lower_c_variants(source, parsed, (0, *(check for check, _ in controls)),
                                checked=checked, observations=operations, correspondence=correspondence,
                                result_returns=result_returns)
    word_sites = _packet_word_sites(operations)
    return sources, _lowering_provenance(checked, sources[0], operations, correspondence, word_sites, result_returns)


def _reconstruct_lowering(
    root: Path, *, compiler_available: bool,
) -> tuple[dict[str, object], dict[str, str], str | None]:
    source = (root / EXAMPLE).read_bytes()
    with holdfast_parser.cached_build(root) as local:
        parsed = holdfast_parser.parse_source(local, source, surface=True)
    controls = PERTURBED_CASES if compiler_available else ()
    checked = _elaborate_packet(source, parsed)
    sources, provenance = _packet_lowering(source, parsed, checked, controls)
    compiler_sources: dict[str, str] = {}
    protected_component_sha256 = None
    if compiler_available:
        compiler_sources["first_slice"] = _sha256(sources[0].encode())
        compiler_sources.update((name, _sha256(sources[check].encode())) for check, name in controls)
        protected_component_sha256 = _sha256(lower_protected_component(source, parsed, checked=checked).encode())
    return provenance, compiler_sources, protected_component_sha256


def _verify_retained_proof(root: Path, report: dict[str, object], directory: Path,
                           artifacts: dict[str, object]) -> dict[str, object]:
    """Recheck retained declarations and assumption ledgers without native proof replay."""
    for field, path in (("source", root / EXAMPLE), ("gallina", directory / "FirstSlice.v"),
                         ("lowered_c", directory / "first_slice.c")):
        if report.get(field) != str(path):
            raise ValueError(f"first-slice receipt {field} names another subject")
    outputs = _reported_outputs(report)
    if any(artifacts.get(str(directory / name)) != outputs.get(str(directory / name))
           for name in ("FirstSlice.v", "first_slice.c")):
        raise ValueError("first-slice receipt generated identities differ from its output inventory")
    for name in ("FirstSlice.vo", "FirstSliceCorrupted.v", "FirstSliceAssumptions.v", "FirstSliceAssumptions.vo",
                 "FirstSlice.assumptions.log"):
        if str(directory / name) not in artifacts:
            raise ValueError("first-slice receipt omits a required retained proof artifact")
    gallina = (directory / "FirstSlice.v").read_text(encoding="utf-8")
    if (directory / "FirstSliceCorrupted.v").read_bytes() != _corrupted_proof(gallina).encode("utf-8"):
        raise ValueError("first-slice receipt corrupted proof differs from its declared subject")
    modules = re.findall(r"^Module ((?:HoldFast_|HoldFastEncoded_)[A-Za-z0-9_]+)\.$", gallina, flags=re.MULTILINE)
    exports = [*solver_ledger.math_exports(gallina), *solver_ledger.word_exports(gallina)]
    if modules != [gallina_module_name("HoldFast.FirstSlice")] or len(set(exports)) != len(exports):
        raise ValueError("first-slice receipt Gallina module or exports are malformed")
    for suffix in (*EXPECTED_LAWS, *EXPECTED_CONTRACT_OBLIGATIONS, *EXPECTED_SCENARIO_THEOREMS):
        if not any(name.endswith(f"_{suffix}") for name in exports):
            raise ValueError(f"first-slice receipt omits required local obligation '{suffix}'")
    expected_query = solver_ledger.build_audit_script(
        "From HoldFastFirstSlice Require Import FirstSlice.",
        [f"FirstSlice.{modules[0]}.{name}" for name in exports],
    )
    if (directory / "FirstSliceAssumptions.v").read_text(encoding="utf-8") != expected_query:
        raise ValueError("first-slice receipt assumption query omits or changes an audited export")
    covered = _verify_retained_proof_steps(report, directory, artifacts)
    trusted = solver_ledger.ledger(gallina)
    first_slice_axioms = tuple(f"HoldFastFirstSlice.FirstSlice.{modules[0]}.{entry.axiom}" for entry in trusted)
    packet_audits: dict[str, object] = {}
    for proof in PACKET_PROOFS:
        if artifacts.get(str(directory / f"{proof.unit}.v")) != file_sha256(root / proof.source):
            raise ValueError(f"first-slice receipt {proof.unit} proof differs from the checkout")
        query = directory / f"{proof.module}Assumptions.v"
        for path in (query, query.with_suffix(".vo"), directory / f"{proof.unit}.vo"):
            if str(path) not in artifacts:
                raise ValueError(f"first-slice receipt omits {path.name}")
        if query.read_bytes() != proof.audit().encode("utf-8"):
            raise ValueError(f"first-slice receipt {proof.unit} assumption query changed")
        evidence = proof.evidence(
            covered[f"{proof.module}.assumptions.log"].decode("utf-8"),
            (directory / f"{proof.module}.kernel.log").read_text(encoding="utf-8"),
            first_slice_axioms if proof == PACKET_SOURCE_PROOF else (),
        )
        if report.get(proof.unit) != evidence:
            raise ValueError(f"first-slice receipt {proof.unit} evidence differs from its audit")
        packet_audits[proof.unit] = evidence
    reported, statements_sha256 = solver_ledger.parse_full_audit(
        covered["FirstSlice.assumptions.log"].decode("utf-8"), len(exports), modules[0], trusted,
    )
    solver_ledger.audit_rocqchk_context(
        (directory / "FirstSlice.kernel.log").read_text(encoding="utf-8"),
        allowed_axioms=first_slice_axioms,
    )
    solver_ledger.audit_rocqchk_context(
        (directory / "CapGate.kernel.log").read_text(encoding="utf-8"),
        allowed_axioms=(),
    )
    if (type(report.get("assumption_exports_count")) is not int
            or report["assumption_exports_count"] != len(exports)
            or report.get("statements_sha256") != statements_sha256
            or type(report.get("solver_trusted_count")) is not int
            or report["solver_trusted_count"] != len(trusted)
            or report.get("solver_trusted_axioms") != reported
            or report.get("accepted") is not (not trusted)
            or report.get("kernel_checked") is not (not trusted)):
        raise ValueError("first-slice receipt source-proof status contradicts its retained assumption ledger")
    if CheckedElaboration.encode_syntax(report.get("inventory")) != CheckedElaboration.encode_syntax(
            build_foundation_inventory(trusted)):
        raise ValueError("first-slice receipt foundation inventory differs from the checkout or retained assumption ledger")
    return {"assumption_exports_count": len(exports), "statements_sha256": statements_sha256,
            "solver_trusted_count": len(trusted), **packet_audits}


def _unqualified_deployed_claims() -> dict[str, str]:
    return {
        "packet_functional_result": (
            "Checked packet outcome and destination byte effects for the exact admitted image and entry point"
        ),
        "returned_view_authority": (
            "Checked read-only destination view bounds, origin and permissions for the exact admitted image and entry point"
        ),
        "entry_descriptor_validity": (
            "Checked machine-level validity of both borrowed descriptors before the first metadata read "
            "for the exact admitted image and entry point"
        ),
    }


def _opam(arguments: list[str]) -> list[str]:
    return ["opam", "exec", "--switch", proofenv.ROCQ_SWITCH, "--", *arguments]


def _run(command: list[str], cwd: Path, log_path: Path,
         steps: list[dict[str, object]], *, timing: packet_trace.Recorder | None = None) -> str:
    solver_ledger.check_prover_flags(command)
    run_env = (
        rocq_cache.scrubbed_checker_env()
        if any(Path(arg).name == "rocqchk" for arg in command)
        else None
    )
    started = time.monotonic_ns()
    child: dict[str, object] = {}
    if timing is None:
        completed = subprocess.run(command, cwd=cwd, env=run_env, capture_output=True, encoding="utf-8",
                                   errors="replace", timeout=TIMEOUT, check=False)
    else:
        phase, worker = packet_trace.PROOF_STEPS[log_path.name]
        with timing.span(phase), subprocess.Popen(command, cwd=cwd, env=run_env, stdout=subprocess.PIPE,
                stderr=subprocess.PIPE, encoding="utf-8", errors="replace") as process:
            child["observed_pid"] = process.pid
            with timing.span(worker, process.pid):
                try:
                    stdout, stderr = process.communicate(timeout=TIMEOUT)
                except BaseException:
                    process.kill()
                    process.communicate()
                    raise
        completed = subprocess.CompletedProcess(command, process.returncode, stdout, stderr)
    elapsed_ns = time.monotonic_ns() - started
    combined = completed.stdout + completed.stderr
    log_path.write_text(combined, encoding="utf-8", newline="")
    steps.append({
        "command": command,
        "cwd": str(cwd),
        "returncode": completed.returncode,
        "elapsed_ns": elapsed_ns,
        **child,
        "timeout_seconds": TIMEOUT,
        "log": str(log_path),
        "log_sha256": file_sha256(log_path),
        **_stream_identity(completed.stdout, completed.stderr),
    })
    if completed.returncode != 0:
        raise ValueError(f"command failed ({completed.returncode}): {' '.join(command)}\n{combined[-600:]}")
    return completed.stdout


def _replay_packet_proof(proof: PacketProof, root: Path, directory: Path, steps: list[dict[str, object]],
                         allowed_axioms: tuple[str, ...]) -> dict[str, object]:
    source = (root / proof.source).read_bytes()
    if solver_ledger.ledger(source.decode("utf-8")):
        raise ValueError(f"{proof.unit} proof introduces solver-trusted obligations")
    (directory / f"{proof.unit}.v").write_bytes(source)
    (directory / f"{proof.module}Assumptions.v").write_bytes(proof.audit().encode("utf-8"))
    outputs = {name: _run(command, directory, directory / name, steps)
               for name, command in proof.commands(directory).items()}
    return proof.evidence(
        outputs[f"{proof.module}.assumptions.log"],
        (directory / f"{proof.module}.kernel.log").read_text(encoding="utf-8"), allowed_axioms,
    )


def _work_root(root: Path) -> Path:
    directory = env.lane_root(env.lane_of(root)) / "holdfast-first-slice"
    kind = env.filesystem(directory)
    if not kind or kind in env.CROSS_OS_FILESYSTEMS | env.VOLATILE_FILESYSTEMS:
        raise ValueError("HoldFast first-slice outputs require a persistent native filesystem")
    directory.mkdir(parents=True, exist_ok=True)
    return directory


def _capacity_fixture(capacity_literal: str) -> bytes:
    text = f"""module HoldFast.FirstSlice.CapGate;

public Span<byte> PrepareSliceHeader(ref Span<byte> dst)
    ~> writes(dst)
    requires dst.CanRead
    requires dst.CanWrite
    requires dst.Length >= 8usize
    ensures dst.Length == old(dst.Length)
    ensures result.Length == 4usize
    ensures !result.CanWrite
{{
    foreach (let i in 0usize..dst.Length)
        invariant i <= dst.Length
        invariant dst.CanRead && dst.CanWrite && dst.Base == old(dst.Base) && dst.Length == old(dst.Length)
        decreases dst.Length - i
    {{
        dst[i] = 0x00u8;
    }}
    dst[0usize] = 0x56u8;
    dst[3usize] = 0x01u8;
    let roView = dst.Slice(0usize, 4usize).ReadOnly();
    return roView;
}}

theorem CapacityLaw(ref Span<byte> s)
    requires s.CanRead && s.CanWrite && s.Length == {capacity_literal}
    ensures s.Length == {capacity_literal}
        && s[0usize] == 0x56u8
        && s[3usize] == 0x01u8
proof {{
    let roView = PrepareSliceHeader(ref s);
    assert s.Length == {capacity_literal}
        && roView.Length == 4usize
        && !roView.CanWrite
        && s[0usize] == 0x56u8
        && s[3usize] == 0x01u8;
}}
"""
    return text.encode("utf-8")


def build_foundation_inventory(trusted: tuple[solver_ledger.TrustedObligation, ...] | None = None) -> dict[str, object]:
    """Return the checked laws, assumptions and [packet pilot blockers](../../PLAN.md#q25ba)."""
    inventory: dict[str, object] = {
        "carrier_representation": (
            "holdfast_Span (holdfast_ByteStore = nat -> holdfast_u8, Base, Length, Tag, PermRead, PermWrite)"
        ),
        "carrier_laws": list(EXPECTED_LAWS),
        "validator_contract_obligations": [
            name.removeprefix("PrepareAndValidatePacket_") for name in EXPECTED_CONTRACT_OBLIGATIONS
        ],
        "scenario_theorems": list(EXPECTED_SCENARIO_THEOREMS),
        "global_assumptions": "exactly the solver-trust ledger recorded at qualification",
        "missing_deployed_evidence": _unqualified_deployed_claims(),
        "blocking_dependencies": {
            "Q35b / Q35o / Q35p": (
                "FreeHold reports a strict Rocq 9.3.0 whole-term build and kernel assumption audit of "
                "canonical rv64d.v with private tag-outcome support. The sequential emulator isolation check "
                "passed for its frozen inputs. F-480 is closed under R-06-011 and R-05-164, which admit the "
                "31 named floating-point axioms solely for the emitted canonical Sail term and proofs loading it. "
                "Q35o hosted immutable emitter qualification, Q35p semantic binding qualification, and "
                "Q35b whole-term replay and exact assumption closure on qualified support remain open."
            ),
            "Q35n / Q35q": (
                "The native Sail support census and cold production support carriage in the shared proof "
                "switch remain open (F-778)."
            ),
            "Q35c / Q35m / Q35k / Q35l": (
                "Machine-logic dependency chain (Islaris / Lithium / Katamaran) reached its bounded "
                "refusal endpoint at Rocq 9.3.0 (Q35m, F-785, F-786), leaving Q35k (unary safety "
                "over rv64d.v) and Q35l (byte-instance laws over rv64d.v) blocked and byte-instance / "
                "scoped-resources uncommissioned in docs/hardware/cheri-foundation-map.md."
            ),
            "Q2b": (
                "tools/bedrock2-lowering/DescriptorCheck.v targets BasicC64Semantics (flat byte-array "
                "read-only check without destination initialization, byte copy or CHERI capability tags)."
            ),
            "Q35d / M1.2g / Q35j": (
                "Mechanized Sail-to-Clight/CompCert refinement and the stock-to-contained Clight "
                "bridge remain open."
            ),
            "Q39": (
                "FreeHold Q39-i qualified the locked purecap compiler builds and consumer replays. "
                "Q39-ii still requires passing Host CI and cold Guest CI for the settled compiler and consumers."
            ),
            "Q43": (
                "FreeHold Q43 demonstrates unchanged complete-tier compiler reuse locally. "
                "Q43-ii still requires passing Host CI and cold Guest CI for the settled complete-tier reuse inputs."
            ),
            "M7.1": (
                "FreeHold owes the authenticated installed packet validator image, composition-bound import sentry, "
                "IDL layout and caller authority derivation, raw-entry exclusion, and exact-image admission."
            ),
            "Q25am": (
                "machine-logic owes the operational and resource interpretation and adequacy for the "
                "validator on the qualified canonical Sail term."
            ),
            "Q25an": (
                "concrete-resources owes the CHERI byte, frame, initialization, loan restoration and "
                "returned-view laws for the validator's Span<byte> operations on that interpretation."
            ),
            "Q25as": (
                "core-soundness owes the concrete interpretation of the validator's synchronous core "
                "and its authority, effect, proof isolation and all-exit restoration laws."
            ),
            "Q25at": (
                "core-frontend owes checked correspondence between the exact validator SourcePackage, "
                "its interpreted core and frontend erasure, including source-bound partial word guards."
            ),
            "Q25ao": (
                "retained-compiler owes the validator's Clight and purecap ABI refinement through the "
                "retained compiler to canonical Sail execution, including failure exits."
            ),
            "Q25ap": (
                "context-preservation owes the validator's contextual security proof, including "
                "foreign entry descriptor validity before the first metadata read and returned-view authority."
            ),
            "Q25aq": (
                "artifact-admission owes the validator's independently checked TAL and exact-image "
                "admission receipt, including the scalar-profile control on the release image."
            ),
        },
        "unrun_or_pending_checks": [
            "Whole-term rv64d.v strict replay and assumption closure with qualified production support "
            "(Q35b / Q35n / Q35o / Q35p / Q35q)",
            "Q35l byte-instance refinement proof over rv64d.v (blocked by Q35b / Q35k / Q35m)",
            "Mechanized Sail-to-Clight/CompCert refinement theorem for first_slice.c (owned by Q35d / M1.2g)",
            "User-managed Host CI and cold Guest CI runs, including Q39-ii and Q43-ii (deferred to user handoff)",
        ],
    }
    if trusted is not None:
        inventory["solver_trusted_obligations"] = [entry.as_json() for entry in trusted]
        inventory["global_assumptions"] = (
            f"{len(trusted)} solver-trusted axioms; no other assumptions" if trusted
            else "Closed under the global context (0 axioms)"
        )
    return inventory


def _extract_decl_map(parsed: object) -> dict[str, dict[str, object]]:
    envelope = cast("dict[str, object]", parsed)
    ast_root = cast("dict[str, object]", envelope.get("ast", envelope))
    decls = cast("list[dict[str, object]]", ast_root.get("declarations", []))
    found: dict[str, dict[str, object]] = {}
    for decl in decls:
        name_node = decl.get("name")
        if isinstance(name_node, dict) and isinstance(name_node.get("text"), str):
            found[str(name_node["text"])] = decl
    return found


def _node_text(node: object) -> str:
    if isinstance(node, str):
        return node
    if isinstance(node, dict):
        if isinstance(node.get("text"), str):
            return str(node["text"])
        if isinstance(node.get("name"), dict):
            return _node_text(node["name"])
    raise ValueError(f"expected named AST node, got {node!r}")


def _type_info(type_node: object) -> tuple[str | None, str]:
    if not isinstance(type_node, dict):
        raise TypeError(f"expected type AST node, got {type_node!r}")
    kind = str(type_node.get("kind", ""))
    if kind == "modified_type":
        mod = _node_text(type_node.get("modifier"))
        inner_node = type_node.get("type") if type_node.get("type") is not None else type_node.get("value")
        _, inner = _type_info(inner_node)
        return mod, inner
    if kind == "type":
        return None, _node_text(type_node.get("name"))
    raise ValueError(f"unsupported type AST node kind {kind!r}")


def _packet_abi_type(node: object) -> str:
    ty = cast("dict[str, object]", node)
    while ty["kind"] in {"group_type", "type_argument"}:
        ty = cast("dict[str, object]", ty["type"])
    if ty["kind"] == "lifetime":
        return _node_text(ty["name"])
    if ty["kind"] == "modified_type":
        lifetime = ty.get("lifetime")
        region = f"<{_packet_abi_type(lifetime)}>" if lifetime is not None else ""
        return f"{ty['modifier']}{region} {_packet_abi_type(ty['type'])}"
    if ty["kind"] != "type":
        return "<unsupported type>"
    name = _node_text(ty["name"])
    if name == "byte":
        name = "u8"
    arguments = cast("list[object]", ty["arguments"])
    return f"{name}<{', '.join(map(_packet_abi_type, arguments))}>" if arguments else name


def _packet_abi_region(declaration: dict[str, object]) -> str:
    generics = cast("list[dict[str, object]]", declaration["generics"])
    if len(generics) != 1 or generics[0]["mode"] != "region":
        raise ValueError(f"packet ABI {_node_text(declaration['name'])} requires one region parameter")
    return _node_text(generics[0]["name"])


def _check_packet_abi(declarations: dict[str, dict[str, object]]) -> None:
    """Check the [public entry and result ABI](../../docs/language/first-release.md#first-slice-qualification)."""
    entry = declarations["PrepareAndValidatePacket"]
    record = declarations["ValidatedPacket"]
    error = declarations["ValidationError"]
    for declaration in (entry, record, error):
        if declaration["modifiers"] != ["public"]:
            raise ValueError(f"packet ABI requires public {_node_text(declaration['name'])}")

    entry_region = _packet_abi_region(entry)
    parameters = cast("list[dict[str, object]]", entry["parameters"])
    expected_parameters = [f"ref<{entry_region}> Span<u8>", "in Span<u8>"]
    if ([_packet_abi_type(param["type"]) for param in parameters] != expected_parameters
            or any(param["grade"] is not None or param.get("const") for param in parameters)):
        raise ValueError("packet ABI PrepareAndValidatePacket requires a region-bound ref destination and an in packet")
    if _packet_abi_type(entry["result"]) != f"Result<ValidatedPacket<{entry_region}>, ValidationError>":
        raise ValueError("packet ABI PrepareAndValidatePacket result must carry the destination region")

    record_region = _packet_abi_region(record)
    fields = cast("list[dict[str, object]]", record["parameters"])
    expected_fields = [("CopiedBytes", "usize"), ("PayloadView", f"in<{record_region}> Span<u8>")]
    if ([(_node_text(field["name"]), _packet_abi_type(field["type"])) for field in fields] != expected_fields
            or any(field["grade"] is not None or field.get("const") for field in fields)):
        raise ValueError("packet ABI ValidatedPacket requires CopiedBytes and a region-bound shared PayloadView")

    constructors = cast("list[dict[str, object]]", error["constructors"])
    expected_errors = ["FramingShort", "BadMagicOrFlags", "LengthOutOfBounds", "ChecksumRejected"]
    if (error["generics"] or [_node_text(ctor["name"]) for ctor in constructors] != expected_errors
            or any(ctor["parameters"] or ctor["result"] is not None for ctor in constructors)):
        raise ValueError("packet ABI ValidationError requires the four payload-free cases in their declared ABI order")


def _c_scalar_type(type_name: str) -> str:
    if type_name in ("u8", "byte"):
        return "unsigned char"
    if type_name == "usize":
        return "unsigned long"
    if type_name in ("bool", "ValidationError"):
        return "int"
    if type_name == "Span":
        return "struct holdfast_span_byte"
    if type_name == "ValidatedPacket":
        return "struct holdfast_ValidatedPacket"
    if type_name == "Result":
        return "struct holdfast_Result_ValidatedPacket_ValidationError"
    if type_name in ("unit", "Unit"):
        return "void"
    raise ValueError(f"unsupported C lowering type {type_name!r}")


def _unwrap_arg(node: object) -> dict[str, object]:
    if not isinstance(node, dict):
        raise TypeError(f"expected AST argument node, got {node!r}")
    if node.get("kind") == "argument":
        val = node.get("value")
        if isinstance(val, dict):
            return cast("dict[str, object]", val)
    return cast("dict[str, object]", node)


def _lower_union_to_c(decl: dict[str, object]) -> tuple[str, dict[str, int]]:
    uname = _node_text(decl.get("name"))
    ctors = cast("list[dict[str, object]]", decl.get("constructors", []))
    if not ctors:
        raise ValueError(f"union {uname} missing AST constructors")
    lines: list[str] = []
    ctor_map: dict[str, int] = {}
    for idx, ctor in enumerate(ctors, start=1):
        cname = _node_text(ctor.get("name"))
        ctor_map[cname] = idx
        lines.append(f"#define VOS_ERR_{cname} {idx}")
    return "\n".join(lines), ctor_map


def _lower_record_to_c(decl: dict[str, object]) -> tuple[str, list[tuple[str, str]]]:
    rname = _node_text(decl.get("name"))
    params = cast("list[dict[str, object]]", decl.get("parameters", []))
    if not params:
        raise ValueError(f"record {rname} missing AST parameters")
    lines = [f"struct holdfast_{rname} {{"]
    fields: list[tuple[str, str]] = []
    for param in params:
        pname = _node_text(param.get("name"))
        _, ptype = _type_info(param.get("type"))
        fields.append((pname, ptype))
        lines.append(f"    {_c_scalar_type(ptype)} {pname};")
    lines.append("};")
    return "\n".join(lines), fields


_SPAN_INSTANCE_METHODS = frozenset({
    "ReadOnly", "Invalidate", "Disjoint", "Write", "Fill", "Slice", "CopyPrefix", "Restore",
})


def _span_receiver(expr: dict[str, object]) -> dict[str, object]:
    callee = cast("dict[str, object]", expr["callee"])
    return _unwrap_arg(callee["value"])


def _span_call_method(expr: dict[str, object], *methods: str) -> str | None:
    if expr.get("kind") != "call":
        return None
    callee = expr.get("callee")
    if not isinstance(callee, dict) or callee.get("kind") != "member":
        return None
    receiver = callee.get("value")
    method_name = _node_text(callee.get("name"))
    if isinstance(receiver, dict) and receiver.get("kind") == "name" and _node_text(receiver) == "Span":
        ok = method_name == "AllocZeroed"
    else:
        ok = method_name in _SPAN_INSTANCE_METHODS
    if not ok:
        return None
    if not methods or method_name in methods:
        return method_name
    return None


def _lower_function_to_c(
    decl: dict[str, object],
    signature: RuntimeSignature,
    runtime: RuntimeTyping,
    ctor_map: dict[str, int],
    record_fields: dict[str, list[tuple[str, str]]],
    literal_type: Callable[[dict[str, object]], str],
    function_names: set[str],
    resolve_call: Callable[[dict[str, object]], str],
    integer_operation: Callable[[dict[str, object]], tuple[str, str]],
    observations: list[dict[str, object]] | None = None,
    *,
    mark_view_control: bool = False,
    result_returns: list[ReturnPath] | None = None,
) -> str:
    fname = signature.name
    ret_type = signature.result
    body = decl.get("body")
    if not isinstance(body, dict) or body.get("kind") != "block":
        raise ValueError(f"function {fname} missing executable AST block body")
    if ret_type is None:
        raise ValueError(f"function {fname} has no checked runtime result representation")

    ptr_spans: set[str] = set()
    c_params: list[str] = []
    if ret_type == "Span":
        c_ret = "void"
        c_params.append("struct holdfast_span_byte *out")
    elif ret_type == "Result":
        c_ret = "void"
        c_params.append("struct holdfast_Result_ValidatedPacket_ValidationError *out")
    elif ret_type in record_fields:
        c_ret = "void"
        c_params.append(f"struct holdfast_{ret_type} *out")
    else:
        c_ret = _c_scalar_type(ret_type)

    binding_names = {name for name, _ in signature.parameters}
    for pname, ptype in signature.parameters:
        if ptype is None:
            raise ValueError(f"parameter {pname} of {fname} has no checked runtime representation")
        if ptype == "Span":
            ptr_spans.add(pname)
            c_params.append(f"struct holdfast_span_byte *{pname}")
        else:
            c_params.append(f"{_c_scalar_type(ptype)} {pname}")

    local_spans: list[str] = []
    local_scalars: list[tuple[str, str]] = []

    def claim_local_name(statement: dict[str, object]) -> str:
        binder = cast("dict[str, object]", statement["name"])
        name = _node_text(binder)
        if name in binding_names:
            start = cast("list[int]", binder["span"])[0]
            raise ValueError(f"packet function {fname} reuses runtime binding '{name}' at byte {start}")
        binding_names.add(name)
        return name

    def branch(node: object) -> list[dict[str, object]]:
        statement = _unwrap_arg(node)
        if statement["kind"] == "block":
            return cast("list[dict[str, object]]", statement["statements"])
        return [statement]

    def collect_locals(stmts: list[dict[str, object]]) -> None:
        for st in stmts:
            skind = str(st.get("kind", ""))
            if skind in ("var", "let", "typed_local"):
                vname = claim_local_name(st)
                representation = runtime.representation(st)
                if representation == "Span":
                    local_spans.append(vname)
                elif representation == "Nat":
                    raise ValueError(f"packet local {vname} requires an explicit type annotation or suffix")
                else:
                    local_scalars.append((_c_scalar_type(representation), vname))
            elif skind == "foreach":
                local_scalars.append(("unsigned long", claim_local_name(st)))
                collect_locals(branch(st["body"]))
            elif skind == "if":
                collect_locals(branch(st["then"]))
                if st.get("else") is not None:
                    collect_locals(branch(st["else"]))

    body_stmts = cast("list[dict[str, object]]", body.get("statements", []))
    collect_locals(body_stmts)

    def span_ptr_expr(expr: dict[str, object]) -> str:
        node = _unwrap_arg(expr)
        if node.get("kind") == "unary" and _node_text(node.get("operator")) in ("ref", "in"):
            node = _unwrap_arg(node.get("value"))
        if node.get("kind") == "name":
            vname = _node_text(node)
            if vname in ptr_spans:
                return vname
            if vname in local_spans:
                return f"&{vname}"
        raise ValueError(f"expected Span variable in {fname}, got {expr!r}")

    used_names = binding_names | function_names | {"out"}
    backing = "backing"
    while backing in used_names:
        backing += "_"
    c_params.insert(0, f"unsigned char *{backing}")
    temp_index = 0

    def temp(c_ty: str) -> str:
        nonlocal temp_index
        while True:
            name = f"holdfast_eval_{temp_index}"
            temp_index += 1
            if name not in used_names:
                used_names.add(name)
                local_scalars.append((c_ty, name))
                return name

    def ordered(nodes: list[dict[str, object]], prefix: list[str]) -> list[str]:
        # Span arguments denote stable addresses. Scalar arguments can read or change the referenced storage.
        values = []
        for node in nodes:
            if ((node["kind"] == "unary" and _node_text(node["operator"]) in ("in", "ref"))
                or (node["kind"] == "name" and (_node_text(node) in ptr_spans or _node_text(node) in local_spans))):
                values.append(span_ptr_expr(node))
                continue
            value = lower_expr(node, prefix)
            if len(nodes) > 1 and node["kind"] not in ("bool", "nat", "name"):
                saved = temp(_c_scalar_type(runtime.representation(node)))
                prefix.append(f"{saved} = {value};")
                value = saved
            values.append(value)
        return values

    def observed(node: dict[str, object], operation: str, width: str, expression: str,
                 operands: list[dict[str, object]] | None = None) -> str:
        if observations is not None:
            observation = {"declaration": fname, "span": node["span"], "kind": node["kind"],
                           "operation": operation, "width": width, "c_expression": expression}
            if operands is not None:
                observation["operand_spans"] = [operand["span"] for operand in operands]
            observations.append(observation)
        return expression

    def scalar_representation(node: dict[str, object]) -> str:
        representation = literal_type(node) if node["kind"] == "nat" else runtime.representation(node)
        return "u8" if representation == "byte" else representation

    def bitwise_expr(op: str, width: str, lhs: str, rhs: str) -> str:
        c_type = _c_scalar_type(width)
        promoted = "unsigned int" if c_type == "unsigned char" else c_type
        return f"({c_type})(({promoted}){lhs} {op} ({promoted}){rhs})"

    def lower_expr(expr: object, prefix: list[str]) -> str:
        node = _unwrap_arg(expr)
        ekind = str(node.get("kind", ""))
        if ekind == "nat":
            width = literal_type(node)
            digits = cast("str", node["value"]).replace("_", "")
            # C treats leading zeros as octal, while HoldFast uses decimal.
            magnitude = digits if digits.lower().startswith("0x") else str(_parse_numeric_magnitude(digits))
            return observed(node, "literal", width, magnitude + ("UL" if width == "usize" else "U"))
        if ekind == "bool":
            return "1" if node.get("value") is True else "0"
        if ekind == "name":
            vname = _node_text(node)
            if vname in ctor_map:
                return f"VOS_ERR_{vname}"
            return vname
        if ekind == "unary":
            op = _node_text(node.get("operator"))
            if op in ("ref", "in"):
                return span_ptr_expr(node)
            if op == "!":
                return f"!{lower_expr(node['value'], prefix)}"
            if op == "~":
                checked_op, width = integer_operation(node)
                c_type = _c_scalar_type(width)
                promoted = "unsigned int" if c_type == "unsigned char" else c_type
                operand = lower_expr(node["value"], prefix)
                return observed(node, checked_op, width, f"({c_type})({checked_op}({promoted})({operand}))")
            raise ValueError(f"unsupported packet unary operator {op!r} in {fname}")
        if ekind == "member":
            method_name = _node_text(node.get("name"))
            rname = _node_text(node.get("value"))
            c_field = {"Length": "length", "Base": "base", "Tag": "tag"}.get(method_name)
            if c_field is None:
                raise ValueError(f"unsupported member {method_name!r} in {fname}")
            return f"{rname}->{c_field}" if rname in ptr_spans else f"{rname}.{c_field}"
        if ekind == "index":
            s_ptr = span_ptr_expr(cast("dict[str, object]", node.get("value")))
            idx_c = lower_expr(node.get("index"), prefix)
            return f"holdfast_span_read({backing}, {s_ptr}, {idx_c})"
        if ekind == "binary":
            op = _node_text(node.get("operator"))
            if op in ("&&", "||"):
                left = lower_expr(node["left"], prefix)
                guarded: list[str] = []
                right = lower_expr(node["right"], guarded)
                if not guarded:
                    return f"({left} {op} {right})"
                result = temp("int")
                prefix.append(f"{result} = {left};")
                guard = result if op == "&&" else f"!{result}"
                prefix.append(f"if ({guard}) {{")
                prefix.extend(f"    {line}" for line in guarded)
                prefix.extend((f"    {result} = {right};", "}"))
                return result
            operands = [_unwrap_arg(node["left"]), _unwrap_arg(node["right"])]
            if op in {"&", "|", "^"}:
                bit_op, width = integer_operation(node)
                lhs, rhs = ordered(operands, prefix)
                expression = bitwise_expr(bit_op, width, lhs, rhs)
                return observed(node, bit_op, width, expression)
            if op in {"+", "-", "*", "/", "%"}:
                checked_op, width = integer_operation(node)
                if any(scalar_representation(operand) != width for operand in operands):
                    raise ValueError(f"packet integer operand representation disagrees with {width} at {node['span']}")
                lhs, rhs = ordered(operands, prefix)
                return observed(node, checked_op, width, f"({lhs} {checked_op} {rhs})", operands)
            if op in {"==", "!="}:
                left, right = map(scalar_representation, operands)
                if left != right or left not in {"u8", "usize", "bool", "ValidationError"}:
                    raise ValueError(f"unsupported packet comparison {op!r} of {left} and {right} in {fname}")
                lhs, rhs = ordered(operands, prefix)
                return f"({lhs} {op} {rhs})"
            if op in {"<", "<=", ">", ">="}:
                checked_op, _ = integer_operation(node)
                lhs, rhs = ordered(operands, prefix)
                return f"({lhs} {checked_op} {rhs})"
            raise ValueError(f"unsupported packet binary operator {op!r} in {fname}")
        if ekind == "call":
            callee = cast("dict[str, object]", node.get("callee", {}))
            args = [_unwrap_arg(a) for a in cast("list[object]", node.get("arguments", []))]
            if callee.get("kind") == "member":
                rname = _node_text(callee.get("value"))
                method_name = _node_text(callee.get("name"))
                if method_name == "Disjoint":
                    return f"holdfast_span_disjoint({span_ptr_expr(_span_receiver(node))}, {span_ptr_expr(args[0])})"
                if rname == "usize" and method_name == "From":
                    return f"(unsigned long){lower_expr(args[0], prefix)}"
            if callee.get("kind") == "name":
                cname = _node_text(callee)
                if cname in ctor_map:
                    return f"VOS_ERR_{cname}"
                cname = resolve_call(node)
                c_args = ordered(args, prefix)
                return f"{cname}({', '.join([backing, *c_args])})"
        raise ValueError(f"unsupported expression in {fname}: {node!r}")

    def lower_span_init(dst_ptr: str, expr: dict[str, object], prefix: list[str], *,
                        returned_view_origins: list[str] | None = None) -> list[str]:
        method_name = _span_call_method(expr)
        args = [_unwrap_arg(a) for a in cast("list[object]", expr.get("arguments", []))]
        if method_name == "AllocZeroed":
            return [f"holdfast_span_alloc_zeroed({backing}, {dst_ptr}, {', '.join(ordered(args, prefix))});"]
        if method_name == "Slice":
            return [f"holdfast_span_slice({dst_ptr}, {', '.join(ordered([_span_receiver(expr), *args], prefix))});"]
        if method_name in ("Invalidate", "ReadOnly"):
            c_fn = "holdfast_span_invalidate" if method_name == "Invalidate" else "holdfast_span_readonly"
            inner = _span_receiver(expr)
            if _span_call_method(inner) is not None:
                fields = ("tag", "perm_read", "perm_write") if method_name == "Invalidate" else ("perm_write",)
                if (returned_view_origins is not None and method_name == "ReadOnly"
                        and _span_call_method(inner, "Slice") is not None):
                    returned_view_origins.append(span_ptr_expr(_span_receiver(inner)))
                return [
                    *lower_span_init(dst_ptr, inner, prefix),
                    *(f"({dst_ptr})->{field} = 0;" for field in fields),
                ]
            return [f"{c_fn}({dst_ptr}, {span_ptr_expr(inner)});"]
        raise ValueError(f"unsupported Span initializer {method_name!r} in {fname}")

    def lower_span_result(dst_ptr: str, expr: dict[str, object], prefix: list[str], *,
                          returned_view_origins: list[str] | None = None) -> list[str]:
        value = expr
        if expr["kind"] == "unary" and _node_text(expr["operator"]) == "in":
            value = _unwrap_arg(expr["value"])
        if _span_call_method(value) is not None:
            return lower_span_init(dst_ptr, value, prefix, returned_view_origins=returned_view_origins)
        return [f"holdfast_span_copy_meta({dst_ptr}, {span_ptr_expr(expr)});"]

    def compound_rhs(st: dict[str, object], read: str, prefix: list[str]) -> str:
        op, width = integer_operation(st)
        old = temp(_c_scalar_type(width))
        prefix.append(f"{old} = {read};")
        rhs = lower_expr(st["value"], prefix)
        expression = bitwise_expr(op, width, old, rhs) if op in {"&", "|", "^"} else f"({old} {op} {rhs})"
        return observed(st, op, width, expression)

    def lower_stmts(stmts: list[dict[str, object]], indent: str) -> list[str]:
        out_lines: list[str] = []
        for st in stmts:
            skind = str(st.get("kind", ""))
            if skind in {"assert", "proof"}:
                continue
            prefix: list[str] = []
            first_line = len(out_lines)
            if skind in ("var", "let", "typed_local"):
                vname = _node_text(st.get("name"))
                val = cast("dict[str, object]", st.get("value", {}))
                if vname in local_spans:
                    out_lines.extend(f"{indent}{line}" for line in lower_span_init(f"&{vname}", val, prefix))
                else:
                    out_lines.append(f"{indent}{vname} = {lower_expr(val, prefix)};")
            elif skind == "assignment":
                target = cast("dict[str, object]", st.get("target", {}))
                val = cast("dict[str, object]", st.get("value", {}))
                compound = _node_text(st["operator"]) != "="
                if target.get("kind") == "index":
                    s_ptr = span_ptr_expr(cast("dict[str, object]", target.get("value")))
                    if compound:
                        idx_c = temp("unsigned long")
                        index_value = lower_expr(target["index"], prefix)
                        prefix.append(f"{idx_c} = {index_value};")
                        rhs = compound_rhs(st, f"holdfast_span_read({backing}, {s_ptr}, {idx_c})", prefix)
                    else:
                        idx_c, rhs = ordered([_unwrap_arg(target["index"]), val], prefix)
                    out_lines.append(f"{indent}holdfast_span_write({backing}, {s_ptr}, {idx_c}, {rhs});")
                elif target.get("kind") == "name":
                    tname = _node_text(target)
                    rhs = compound_rhs(st, tname, prefix) if compound else lower_expr(val, prefix)
                    out_lines.append(f"{indent}{tname} = {rhs};")
                else:
                    raise ValueError(f"unsupported assignment target in {fname}: {target!r}")
            elif skind == "expression_statement":
                val = cast("dict[str, object]", st.get("value", {}))
                method_name = _span_call_method(val)
                args = [_unwrap_arg(a) for a in cast("list[object]", val.get("arguments", []))]
                if method_name == "Fill":
                    s_ptr = span_ptr_expr(_span_receiver(val))
                    scalars = ", ".join(ordered(args, prefix))
                    out_lines.append(f"{indent}holdfast_span_fill({backing}, {s_ptr}, {scalars});")
                elif method_name == "CopyPrefix":
                    d_ptr = span_ptr_expr(_span_receiver(val))
                    s_ptr = span_ptr_expr(args[0])
                    count = lower_expr(args[1], prefix)
                    out_lines.append(f"{indent}holdfast_span_copy_prefix({backing}, {d_ptr}, {s_ptr}, {count});")
                elif method_name == "Restore":
                    span_ptr_expr(_span_receiver(val))
                    span_ptr_expr(args[0])
                else:
                    out_lines.append(f"{indent}{lower_expr(val, prefix)};")
            elif skind == "foreach":
                iname = _node_text(st.get("name"))
                rng = cast("dict[str, object]", st.get("range", {}))
                first, last = _unwrap_arg(rng["start"]), _unwrap_arg(rng["end"])
                start_c = lower_expr(first, prefix)
                if first["kind"] != "nat":
                    saved = temp("unsigned long")
                    prefix.append(f"{saved} = {start_c};")
                    start_c = saved
                end_c = lower_expr(last, prefix)
                if last["kind"] != "nat":
                    saved = temp("unsigned long")
                    prefix.append(f"{saved} = {end_c};")
                    end_c = saved
                out_lines.append(f"{indent}for ({iname} = {start_c}; {iname} < {end_c}; {iname}++) {{")
                out_lines.extend(lower_stmts(branch(st["body"]), indent + "    "))
                out_lines.append(f"{indent}}}")
            elif skind == "if":
                cond_c = lower_expr(st.get("condition"), prefix)
                out_lines.append(f"{indent}if ({cond_c}) {{")
                out_lines.extend(lower_stmts(branch(st["then"]), indent + "    "))
                if st.get("else") is not None:
                    out_lines.append(f"{indent}}} else {{")
                    out_lines.extend(lower_stmts(branch(st["else"]), indent + "    "))
                out_lines.append(f"{indent}}}")
            elif skind == "return":
                raw_val = st.get("value")
                if raw_val is None:
                    out_lines.append(f"{indent}return;")
                    continue
                val = _unwrap_arg(raw_val)
                if ret_type == "Span":
                    out_lines.extend(f"{indent}{line}" for line in lower_span_result("out", val, prefix))
                    out_lines.append(f"{indent}return;")
                elif ret_type == "Result":
                    callee = cast("dict[str, object]", val.get("callee", {}))
                    cname = _node_text(callee)
                    r_args = [_unwrap_arg(a) for a in cast("list[object]", val.get("arguments", []))]
                    view_origins: list[str] | None = [] if result_returns is not None else None
                    outcome: ResultOutcome
                    if cname == "Err" and len(r_args) == 1:
                        outcome = "Err"
                        out_lines.append(f"{indent}out->is_ok = 0;")
                        out_lines.append(f"{indent}out->err = {lower_expr(r_args[0], prefix)};")
                        out_lines.append(f"{indent}out->ok.CopiedBytes = 0UL;")
                        destination = signature.parameters[0][0]
                        out_lines.append(f"{indent}holdfast_span_invalidate(&out->ok.PayloadView, {destination});")
                        out_lines.append(f"{indent}return;")
                    elif cname == "Ok" and len(r_args) == 1:
                        outcome = "Ok"
                        ok_inner = r_args[0]
                        ok_args = [_unwrap_arg(a) for a in cast("list[object]", ok_inner.get("arguments", []))]
                        fields = record_fields["ValidatedPacket"]
                        if len(ok_args) != len(fields):
                            raise ValueError(f"ValidatedPacket in {fname} expected {len(fields)} fields, got {len(ok_args)}")
                        out_lines.append(f"{indent}out->is_ok = 1;")
                        out_lines.append(f"{indent}out->err = 0;")
                        for (f_name, f_type), arg_val in zip(fields, ok_args, strict=True):
                            if f_type == "Span":
                                out_lines.extend(f"{indent}{line}" for line in
                                                 lower_span_result(f"&out->ok.{f_name}", arg_val, prefix,
                                                                   returned_view_origins=view_origins))
                                if mark_view_control:
                                    out_lines.append(f"{indent}\0")
                            else:
                                out_lines.append(f"{indent}out->ok.{f_name} = {lower_expr(arg_val, prefix)};")
                        out_lines.append(f"{indent}return;")
                    else:
                        raise ValueError(f"unsupported Result return in {fname}: {val!r}")
                    if result_returns is not None and view_origins is not None:
                        start, end = cast("list[int]", st["span"])
                        if outcome == "Ok" and view_origins != [signature.parameters[0][0]]:
                            raise ValueError(f"packet success at {start}..{end} requires a read-only destination slice")
                        result_returns.append(ReturnPath((start, end), outcome, tuple(view_origins)))
                elif ret_type in record_fields:
                    fields = record_fields[ret_type]
                    args = [_unwrap_arg(a) for a in cast("list[object]", val.get("arguments", []))]
                    if len(args) != len(fields):
                        raise ValueError(f"record return in {fname} expected {len(fields)} fields, got {len(args)}")
                    for (f_name, f_type), arg_val in zip(fields, args, strict=True):
                        if f_type == "Span":
                            out_lines.extend(f"{indent}{line}" for line in
                                             lower_span_result(f"&out->{f_name}", arg_val, prefix))
                        else:
                            out_lines.append(f"{indent}out->{f_name} = {lower_expr(arg_val, prefix)};")
                    out_lines.append(f"{indent}return;")
                else:
                    out_lines.append(f"{indent}return {lower_expr(val, prefix)};")
            else:
                raise ValueError(f"unsupported statement kind {skind!r} in {fname}")
            out_lines[first_line:first_line] = [f"{indent}{line}" for line in prefix]
        return out_lines

    param_sig = ",\n    ".join(c_params) if c_params else "void"
    header = f"static {c_ret} {fname}(\n    {param_sig})\n{{"
    stmt_lines = lower_stmts(body_stmts, "    ")
    decl_lines = [
        *(f"    struct holdfast_span_byte {s_name};" for s_name in local_spans),
        *(f"    {c_ty} {v_name};" for c_ty, v_name in local_scalars),
    ]
    all_body = [*decl_lines, *([""] if decl_lines and stmt_lines else []), *stmt_lines]
    return "\n".join([header, *all_body, "}"])


def lower_to_c(
    source: bytes, parsed: object, *, perturb_check: int = 0, checked: CheckedElaboration | None = None,
    observations: list[dict[str, object]] | None = None,
) -> tuple[str, int]:
    """Lower one packet validator and its behavioral harness."""
    return _lower_c_variants(source, parsed, (perturb_check,), checked=checked,
                             observations=observations)[perturb_check], _HARNESS_CHECKS


def lower_protected_component(
    source: bytes, parsed: object, *, checked: CheckedElaboration | None = None,
) -> str:
    """Lower the same packet body behind a dedicated development entry symbol."""
    if checked is None:
        checked = _elaborate_packet(source, parsed)
    result_returns: list[ReturnPath] = []
    generated = _lower_c_variants(source, parsed, (0,), checked=checked, protected_component=True,
                                  result_returns=result_returns)[0]
    _check_packet_return_paths(checked, result_returns)
    return generated


def _lower_c_variants(
    source: bytes, parsed: object, perturb_checks: tuple[int, ...], *, checked: CheckedElaboration | None = None,
    observations: list[dict[str, object]] | None = None, protected_component: bool = False,
    correspondence: dict[str, object] | None = None,
    result_returns: list[ReturnPath] | None = None,
) -> dict[int, str]:
    """Check the frozen ValidationError, ValidatedPacket, WritePacket8, CopyPacketToDst,
    ComputePacketChecksum and PrepareAndValidatePacket signatures, carrier laws and seven
    scenarios before freehold-scalar-source-v1 C lowering.
    """
    if checked is None:
        checked = holdfast_elaborate.elaborate(source, parsed)
    elif checked.source_sha256 != _sha256(source) or checked.syntax != CheckedElaboration.encode_syntax(parsed):
        raise ValueError("packet elaboration belongs to different source or syntax")
    decl_map = _extract_decl_map(json.loads(checked.syntax))
    required_callables = (
        ("ValidationError", "union"),
        ("ValidatedPacket", "record"),
        *((name, "function") for name in _PACKET_EXECUTABLES),
        ("LawInhabitedByteCase", "theorem"),
        ("LawAllocZeroedRead", "theorem"),
        ("LawReadOverWriteSame", "theorem"),
        ("LawReadOverWriteOther", "theorem"),
        ("LawLoopFramePreservesDisjointSuffix", "theorem"),
        ("LawFillAndFrame", "theorem"),
        ("LawSymbolicFillFrame", "theorem"),
        ("LawSliceMetadataAndRead", "theorem"),
        ("LawReadOnlyAndInvalidate", "theorem"),
        ("LawDisjointCopyAndFrame", "theorem"),
        ("LawCapacityInvarianceSmall", "theorem"),
        ("LawCapacityInvarianceLarge", "theorem"),
        ("ValidateEmptyPacketOk", "theorem"),
        ("ValidateFullPacketOk", "theorem"),
        ("ValidatePartialPacketScrubsStaleAndTrailingBytes", "theorem"),
        ("RejectFramingShort", "theorem"),
        ("RejectBadMagic", "theorem"),
        ("RejectLengthOutOfBounds", "theorem"),
        ("RejectChecksumScrubsDestinationAndRestores", "theorem"),
    )
    for name, expected_kind in required_callables:
        decl_node = decl_map.get(name)
        actual = str(decl_node.get("kind", "")) if isinstance(decl_node, dict) else None
        if actual != expected_kind:
            raise ValueError(f"first_slice AST missing executable declaration {name} ({expected_kind}), got {actual}")
        if expected_kind == "function" and cast("list[int]", decl_map[name]["span"])[0] in checked.recursive_declarations:
            raise ValueError(f"packet function {name!r} is recursive and has no admitted stack bound")
    _check_packet_abi(decl_map)

    def literal_type(node: dict[str, object]) -> str:
        width = node.get("suffix")
        if not width:
            width = checked.contextual_literal_types.get(cast("list[int]", node["span"])[0])
        if width is None:
            raise ValueError("unconstrained packet integer literal requires an explicit type annotation or suffix")
        if width not in ("usize", "u8", "byte"):
            raise ValueError(f"packet literal requires a usize or byte representation, got {width!r}")
        return cast("str", width)

    union_c, ctor_map = _lower_union_to_c(decl_map["ValidationError"])
    record_c, packet_fields = _lower_record_to_c(decl_map["ValidatedPacket"])
    record_fields = {"ValidatedPacket": packet_fields}
    functions = [decl_map[name] for name, kind in required_callables if kind == "function"]
    function_sites = [cast("list[int]", function["span"])[0] for function in functions]
    if any(site not in checked.runtime.signatures for site in function_sites):
        raise ValueError("packet functions lack checked runtime signatures")
    signatures = [checked.runtime.signatures[site] for site in function_sites]
    functions_by_site = dict(zip(function_sites, (signature.name for signature in signatures), strict=True))
    function_names = set(functions_by_site.values())
    if correspondence is not None:
        correspondence["executable_signatures"] = [
            {
                "name": signature.name,
                "span": decl["span"],
                "parameters": [[param_name, param_type] for param_name, param_type in signature.parameters],
                "result": signature.result,
            }
            for decl, signature in zip(functions, signatures, strict=True)
        ]
        correspondence["resolved_calls"] = []

    def resolve_call(node: dict[str, object]) -> str:
        node_span = cast("list[int]", node["span"])
        site = checked.call_declarations.get(node_span[0])
        if site is None or site not in functions_by_site:
            raise ValueError("packet call requires a resolved declaration in the executable subset")
        callee_name = functions_by_site[site]
        if correspondence is not None:
            callers = [
                signature.name
                for decl, signature in zip(functions, signatures, strict=True)
                if cast("list[int]", decl["span"])[0] <= node_span[0] < node_span[1] <= cast("list[int]", decl["span"])[1]
            ]
            if len(callers) != 1:
                raise ValueError(f"packet call at {node_span} lacks a unique enclosing declaration")
            cast("list[dict[str, object]]", correspondence["resolved_calls"]).append({
                "caller": callers[0],
                "span": node_span,
                "callee": callee_name,
                "callee_span": decl_map[callee_name]["span"],
            })
        return callee_name

    def integer_operation(node: dict[str, object]) -> tuple[str, str]:
        operator = _unwrap_arg(node["operator"])
        start = cast("list[int]", operator["span"])[0]
        fact = checked.integer_operations.get(start)
        op = _node_text(operator)
        if node["kind"] == "assignment":
            op = op.removesuffix("=")
        if fact is None or fact[0] != op:
            raise ValueError("packet integer operation lacks a checked representation")
        if fact[1] not in {"u8", "usize"}:
            raise ValueError(f"unsupported packet integer representation {fact[1]!r} at byte {start}")
        return fact

    mark_view_control = any(check in _VIEW_PERTURBATIONS for check in perturb_checks)
    fn_c_blocks = [
        _lower_function_to_c(function, signature, checked.runtime, ctor_map, record_fields, literal_type,
                             function_names, resolve_call, integer_operation, observations,
                             mark_view_control=mark_view_control and signature.name == "PrepareAndValidatePacket",
                             result_returns=result_returns if signature.name == "PrepareAndValidatePacket" else None)
        for function, signature in zip(functions, signatures, strict=True)
    ]
    lowered_functions_c = "\n\n".join(fn_c_blocks)
    if mark_view_control and len(_VIEW_CONTROL_SITE.findall(lowered_functions_c)) != 1:
        raise ValueError("packet view control requires a unique returned-view initialization")
    source_hash = checked.source_sha256
    return {check: _render_c_harness(source_hash, union_c, record_c, lowered_functions_c, check,
                                     protected_component=protected_component)
            for check in perturb_checks}


def _render_c_harness(source_hash: str, union_c: str, record_c: str, functions_c: str, perturb_check: int,
                      *, protected_component: bool = False) -> str:
    mutation = _VIEW_PERTURBATIONS.get(perturb_check)
    lowered_functions_c = _VIEW_CONTROL_SITE.sub(
        "" if mutation is None else lambda match: f"{match[1]}{mutation}\n", functions_c,
    )

    def exp(check_num: int, val: int) -> int:
        return val + (1 if check_num == perturb_check else 0)

    component = f"""/* SPDX-License-Identifier: Apache-2.0 */
/* Lowered from examples/first_slice.hf (SHA256: {source_hash}) */
/* Source profile: freehold-scalar-source-v1 */

{union_c}

struct holdfast_span_byte {{
    unsigned long cursor;
    unsigned long base;
    unsigned long length;
    int tag;
    int perm_read;
    int perm_write;
}};

{record_c}

struct holdfast_Result_ValidatedPacket_ValidationError {{
    int is_ok;
    int err;
    struct holdfast_ValidatedPacket ok;
}};

static void holdfast_span_copy_meta(struct holdfast_span_byte *dst, struct holdfast_span_byte *src)
{{
    dst->cursor = src->cursor;
    dst->base = src->base;
    dst->length = src->length;
    dst->tag = src->tag;
    dst->perm_read = src->perm_read;
    dst->perm_write = src->perm_write;
}}

static void holdfast_span_alloc_zeroed(
    unsigned char *backing,
    struct holdfast_span_byte *out,
    unsigned long base,
    unsigned long length)
{{
    unsigned long i;
    for (i = 0UL; i < length; i++) {{
        backing[base + i] = 0U;
    }}
    out->cursor = base;
    out->base = base;
    out->length = length;
    out->tag = 1;
    out->perm_read = 1;
    out->perm_write = 1;
}}

static unsigned char holdfast_span_read(unsigned char *backing, struct holdfast_span_byte *s, unsigned long idx)
{{
    return backing[s->cursor + idx];
}}

static void holdfast_span_write(
    unsigned char *backing,
    struct holdfast_span_byte *s,
    unsigned long idx,
    unsigned char val)
{{
    backing[s->cursor + idx] = val;
}}

static void holdfast_span_fill(
    unsigned char *backing,
    struct holdfast_span_byte *s,
    unsigned long off,
    unsigned long count,
    unsigned char val)
{{
    unsigned long i;
    for (i = 0UL; i < count; i++) {{
        backing[s->cursor + off + i] = val;
    }}
}}

static void holdfast_span_slice(
    struct holdfast_span_byte *out,
    struct holdfast_span_byte *s,
    unsigned long off,
    unsigned long count)
{{
    out->cursor = s->cursor + off;
    out->base = s->base + off;
    out->length = count;
    out->tag = s->tag;
    out->perm_read = s->perm_read;
    out->perm_write = s->perm_write;
}}

static void holdfast_span_readonly(struct holdfast_span_byte *out, struct holdfast_span_byte *s)
{{
    holdfast_span_copy_meta(out, s);
    out->perm_write = 0;
}}

static void holdfast_span_invalidate(struct holdfast_span_byte *out, struct holdfast_span_byte *s)
{{
    out->cursor = s->cursor;
    out->base = s->base;
    out->length = s->length;
    out->tag = 0;
    out->perm_read = 0;
    out->perm_write = 0;
}}

static int holdfast_span_disjoint(struct holdfast_span_byte *a, struct holdfast_span_byte *b)
{{
    if (a->length == 0UL || b->length == 0UL) {{
        return 1;
    }}
    if (a->base <= b->base) {{
        return a->length <= b->base - a->base;
    }}
    return b->length <= a->base - b->base;
}}

static void holdfast_span_copy_prefix(
    unsigned char *backing,
    struct holdfast_span_byte *dst,
    struct holdfast_span_byte *src,
    unsigned long count)
{{
    unsigned long i;
    for (i = 0UL; i < count; i++) {{
        backing[dst->cursor + i] = backing[src->cursor + i];
    }}
}}

{lowered_functions_c}
"""
    if protected_component:
        return component + """
void __holdfast_packet_raw_entry(
    unsigned char *arena,
    struct holdfast_Result_ValidatedPacket_ValidationError *out,
    struct holdfast_span_byte *dst,
    struct holdfast_span_byte *pkt)
{
    PrepareAndValidatePacket(arena, out, dst, pkt);
}
"""
    return component + f"""
static int packet_view_matches(struct holdfast_span_byte *view, unsigned long base, unsigned long length)
{{
    return view->cursor == base && view->base == base && view->length == length
        && view->tag == 1 && view->perm_read == 1 && view->perm_write == 0;
}}

int main(void)
{{
    unsigned char arena[136];
    unsigned char before[8];
    unsigned long i;
    struct holdfast_span_byte dst;
    struct holdfast_span_byte pkt;
    struct holdfast_Result_ValidatedPacket_ValidationError out;

    /* 1. ValidateEmptyPacketOk: valid 0-byte payload + live frame preservation at index 8 */
    holdfast_span_alloc_zeroed(arena, &dst, 64UL, 10UL);
    holdfast_span_write(arena, &dst, 8UL, 0xC3U);
    holdfast_span_alloc_zeroed(arena, &pkt, 128UL, 8UL);
    WritePacket8(arena, &pkt, 0x56U, 0x00U, 0x5AU, 0x01U, 0x00U, 0x00U, 0x00U, 0x00U);
    PrepareAndValidatePacket(arena, &out, &dst, &pkt);
    if (out.is_ok != {exp(1, 1)})
        return 1;
    if (out.err != {exp(2, 0)})
        return 2;
    if (out.ok.CopiedBytes != {exp(3, 0)}UL)
        return 3;
    if (!packet_view_matches(&out.ok.PayloadView, 68UL, 0UL))
        return 4;
    if (dst.base != 64UL || dst.length != {exp(5, 10)}UL || dst.perm_write != 1 || holdfast_span_read(arena, &dst, 8UL) != 0xC3U)
        return 5;

    /* 2. ValidateFullPacketOk: valid 4-byte payload [0x10, 0x20, 0x30, 0x40] */
    holdfast_span_alloc_zeroed(arena, &dst, 64UL, 8UL);
    holdfast_span_alloc_zeroed(arena, &pkt, 128UL, 8UL);
    WritePacket8(arena, &pkt, 0x56U, 0x04U, 0x1EU, 0x01U, 0x10U, 0x20U, 0x30U, 0x40U);
    PrepareAndValidatePacket(arena, &out, &dst, &pkt);
    if (out.is_ok != 1 || out.err != 0 || out.ok.CopiedBytes != 4UL
        || !packet_view_matches(&out.ok.PayloadView, 68UL, 4UL))
        return 6;
    if (holdfast_span_read(arena, &out.ok.PayloadView, 0UL) != {exp(7, 0x10)}U)
        return 7;
    if (holdfast_span_read(arena, &out.ok.PayloadView, 1UL) != 0x20U
        || holdfast_span_read(arena, &out.ok.PayloadView, 2UL) != 0x30U
        || holdfast_span_read(arena, &out.ok.PayloadView, 3UL) != {exp(8, 0x40)}U)
        return 8;
    if (holdfast_span_read(arena, &dst, 0UL) != 0x56U || holdfast_span_read(arena, &dst, 7UL) != 0x40U)
        return 9;

    /* 3. ValidatePartialPacketScrubsStaleAndTrailingBytes: 2-byte payload scrubs [6..8) and preserves frame [8..10) */
    holdfast_span_alloc_zeroed(arena, &dst, 64UL, 10UL);
    holdfast_span_fill(arena, &dst, 0UL, 10UL, 0xAAU);
    holdfast_span_alloc_zeroed(arena, &pkt, 128UL, 8UL);
    WritePacket8(arena, &pkt, 0x56U, 0x02U, 0x6BU, 0x01U, 0x11U, 0x22U, 0xDEU, 0xADU);
    PrepareAndValidatePacket(arena, &out, &dst, &pkt);
    if (out.is_ok != 1 || out.ok.CopiedBytes != 2UL
        || !packet_view_matches(&out.ok.PayloadView, 68UL, 2UL))
        return 10;
    if (holdfast_span_read(arena, &out.ok.PayloadView, 0UL) != 0x11U || holdfast_span_read(arena, &out.ok.PayloadView, 1UL) != 0x22U)
        return 11;
    if (holdfast_span_read(arena, &dst, 6UL) != {exp(12, 0x00)}U || holdfast_span_read(arena, &dst, 7UL) != 0x00U || holdfast_span_read(arena, &dst, 9UL) != 0xAAU)
        return 12;

    /* 4. RejectFramingShort: pkt.length < 4 */
    holdfast_span_alloc_zeroed(arena, &dst, 64UL, 8UL);
    holdfast_span_alloc_zeroed(arena, &pkt, 128UL, 3UL);
    PrepareAndValidatePacket(arena, &out, &dst, &pkt);
    if (out.is_ok != 0 || out.err != {exp(13, 1)} || out.ok.PayloadView.tag != 0)
        return 13;

    /* 5. RejectBadMagic: header magic != 0x56 */
    holdfast_span_alloc_zeroed(arena, &dst, 64UL, 8UL);
    holdfast_span_alloc_zeroed(arena, &pkt, 128UL, 8UL);
    WritePacket8(arena, &pkt, 0x00U, 0x02U, 0x3AU, 0x01U, 0xAAU, 0xCCU, 0x00U, 0x00U);
    PrepareAndValidatePacket(arena, &out, &dst, &pkt);
    if (out.is_ok != 0 || out.err != {exp(14, 2)} || out.ok.PayloadView.tag != 0)
        return 14;

    /* 6. RejectLengthOutOfBounds: rawLen == 5 > 4 */
    holdfast_span_alloc_zeroed(arena, &dst, 64UL, 8UL);
    holdfast_span_alloc_zeroed(arena, &pkt, 128UL, 8UL);
    WritePacket8(arena, &pkt, 0x56U, 0x05U, 0x5FU, 0x01U, 0x10U, 0x20U, 0x30U, 0x40U);
    PrepareAndValidatePacket(arena, &out, &dst, &pkt);
    if (out.is_ok != 0 || out.err != {exp(15, 3)} || out.ok.PayloadView.tag != 0)
        return 15;

    /* 7. RejectChecksumScrubsDestinationAndRestores: bad checksum scrubs [0..8), preserves frame at 8, restores dst */
    holdfast_span_alloc_zeroed(arena, &dst, 64UL, 10UL);
    holdfast_span_fill(arena, &dst, 0UL, 10UL, 0x77U);
    holdfast_span_alloc_zeroed(arena, &pkt, 128UL, 8UL);
    WritePacket8(arena, &pkt, 0x56U, 0x04U, 0xFFU, 0x01U, 0x10U, 0x20U, 0x30U, 0x40U);
    PrepareAndValidatePacket(arena, &out, &dst, &pkt);
    if (out.is_ok != 0 || out.err != {exp(16, 4)} || out.ok.PayloadView.tag != 0)
        return 16;
    if (holdfast_span_read(arena, &dst, 0UL) != {exp(17, 0x00)}U
        || holdfast_span_read(arena, &dst, 4UL) != 0x00U
        || holdfast_span_read(arena, &dst, 7UL) != 0x00U
        || holdfast_span_read(arena, &dst, 8UL) != 0x77U)
        return 17;
    if (dst.base != 64UL || dst.length != 10UL || dst.perm_write != 1)
        return 18;

    /* Overlapping byte views over the same allocation must be rejected before either view writes. */
    holdfast_span_alloc_zeroed(arena, &dst, 64UL, 8UL);
    holdfast_span_alloc_zeroed(arena, &pkt, 68UL, 8UL);
    WritePacket8(arena, &pkt, 0x56U, 0x04U, 0x1EU, 0x01U, 0x10U, 0x20U, 0x30U, 0x40U);
    holdfast_span_write(arena, &dst, 0UL, 0xA3U);
    for (i = 0UL; i < 8UL; i++) {{
        before[i] = holdfast_span_read(arena, &dst, i);
    }}
    if (before[4] != 0x56U || before[7] != 0x01U)
        return 19;
    PrepareAndValidatePacket(arena, &out, &dst, &pkt);
    if (out.is_ok != 0 || out.err != VOS_ERR_FramingShort || out.ok.PayloadView.tag != 0)
        return 19;
    for (i = 0UL; i < 8UL; i++) {{
        if (holdfast_span_read(arena, &dst, i) != before[i])
            return 19;
    }}

    /* Bad flags take precedence over the oversized length; preserve the suffix. */
    holdfast_span_alloc_zeroed(arena, &dst, 64UL, 10UL);
    holdfast_span_fill(arena, &dst, 0UL, 10UL, 0xA5U);
    holdfast_span_alloc_zeroed(arena, &pkt, 128UL, 8UL);
    WritePacket8(arena, &pkt, 0x56U, 0x05U, 0x00U, 0x00U, 0x11U, 0x22U, 0x33U, 0x44U);
    PrepareAndValidatePacket(arena, &out, &dst, &pkt);
    if (out.is_ok != 0 || out.err != VOS_ERR_BadMagicOrFlags || out.ok.PayloadView.tag != 0)
        return 20;
    for (i = 0UL; i < 8UL; i++) {{
        if (holdfast_span_read(arena, &dst, i) != 0x00U)
            return 20;
    }}
    if (holdfast_span_read(arena, &dst, 8UL) != 0xA5U || holdfast_span_read(arena, &dst, 9UL) != 0xA5U)
        return 20;

    return 0;
}}
"""


def _linked_text(raw: bytes) -> memoryview:
    """Read the executable PT_LOAD bytes of the fixed-address differential harness."""
    if (len(raw) < image.EHDR_SIZE or raw[:7] != b"\x7fELF\x02\x01\x01"
            or struct.unpack_from("<HH", raw, 16) != (image.ET_EXEC, image.EM_RISCV)):
        raise ValueError("linked image requires a little-endian ELF64 RISC-V executable")
    entry, table = struct.unpack_from("<QQ", raw, 24)
    if entry != cd.asm.TEXT_BASE:
        raise ValueError(f"linked image entry {entry:#x} differs from the harness entry {cd.asm.TEXT_BASE:#x}")
    stride, count = struct.unpack_from("<HH", raw, 54)
    if (table != image.EHDR_SIZE or stride != image.PHDR_SIZE or count != 2
            or table + stride * count > len(raw)):
        raise ValueError("linked image requires the text and data load headers")
    text = memoryview(raw)[:0]
    for index, (flags, base) in enumerate(((image.PF_R | image.PF_X, cd.asm.TEXT_BASE),
                                           (image.PF_R | image.PF_W, cd.asm.DATA_BASE))):
        kind, perms, offset, virtual, physical, size, memory, _ = struct.unpack_from(
            "<IIQQQQQQ", raw, table + stride * index)
        if (kind != image.PT_LOAD or perms != flags or virtual != base or physical != base
                or size != memory or not size or offset < table + stride * count or offset + size > len(raw)):
            raise ValueError(f"linked image has an invalid load segment at {base:#x}")
        if flags & image.PF_X:
            if base + size > cd.asm.DATA_BASE:
                raise ValueError("linked executable text exceeds its slot")
            text = memoryview(raw)[offset:offset + size]
    return text


def _check_purecap_control_image(raw: bytes) -> memoryview:
    """Check all loaded instructions of the local control ELF, including untaken branches."""
    text = _linked_text(raw)
    if len(text) % 4:
        raise ValueError("purecap control text ends within an instruction")
    for at in range(0, len(text), 4):
        word, = struct.unpack_from("<I", text, at)
        if not any(dialect.matches_encoding(row, word) for row in PURECAP_CONTROL_ROWS):
            raise ValueError(f"purecap control instruction {word:#010x} at PC {cd.asm.TEXT_BASE + at:#x}"
                             " is outside its scalar instruction profile")
    return text


def _purecap_cheri_asm_stream(mode: str) -> str:
    """Copy the fixture, narrow its payload view and check live capability fields and traps."""
    # Expanded permission bit 1 grants data loads. The regression mask also leaves data stores enabled.
    view_mask = "0xFF7" if mode == "writable-view" else "0x002"
    tail_op = {
        "pass": """\
        lbu     t0, 0(c13)
        li      t1, 0x10
        bne     t0, t1, __slice_fail
        lbu     t0, 3(c13)
        li      t1, 0x40
        bne     t0, t1, __slice_fail
        cgetlen t0, c13
        li      t1, 4
        bne     t0, t1, __slice_fail
        cgettag t0, c13
        li      t1, 1
        bne     t0, t1, __slice_fail
        cgetlen t0, c12
        li      t1, 8
        bne     t0, t1, __slice_fail
        cgetperm t0, c13
        li      t1, 2
        bne     t0, t1, __slice_bad_permissions
        li      a0, 0
        j       __slice_ret
""",
        "bounds-trap": """\
        lbu     t0, 4(c13)
        li      a0, 99
        j       __slice_ret
""",
        "tag-trap": """\
        cmove   c13, cnull
        lbu     t0, 0(c13)
        li      a0, 98
        j       __slice_ret
""",
        "perm-trap": """\
        sb      t0, 0(c13)
        li      a0, 97
        j       __slice_ret
""",
    }["pass" if mode == "writable-view" else mode]
    return f"""\
        .text
        .globl main
main:
        cincoffsetimm c2, c2, -32
        sc      c1, 16(c2)
        # Derive dst capability c12 = [c2, c2+8)
        cmove   c12, c2
        li      t0, 8
        csetbounds c12, c12, t0
        # Derive pkt capability c14 = [c2+8, c2+16)
        cincoffsetimm c14, c2, 8
        li      t0, 8
        csetbounds c14, c14, t0
        # Populate pkt = [0x56, 0x04, 0x1E, 0x01, 0x10, 0x20, 0x30, 0x40]
        li      t0, 0x56
        sb      t0, 0(c14)
        li      t0, 0x04
        sb      t0, 1(c14)
        li      t0, 0x1E
        sb      t0, 2(c14)
        li      t0, 0x01
        sb      t0, 3(c14)
        li      t0, 0x10
        sb      t0, 4(c14)
        li      t0, 0x20
        sb      t0, 5(c14)
        li      t0, 0x30
        sb      t0, 6(c14)
        li      t0, 0x40
        sb      t0, 7(c14)
        # Copy header + 4-byte payload into dst (c12)
        lbu     t0, 0(c14)
        sb      t0, 0(c12)
        lbu     t0, 1(c14)
        sb      t0, 1(c12)
        lbu     t0, 2(c14)
        sb      t0, 2(c12)
        lbu     t0, 3(c14)
        sb      t0, 3(c12)
        lbu     t0, 4(c14)
        sb      t0, 4(c12)
        lbu     t0, 5(c14)
        sb      t0, 5(c12)
        lbu     t0, 6(c14)
        sb      t0, 6(c12)
        lbu     t0, 7(c14)
        sb      t0, 7(c12)
        # Narrow PayloadView capability c13 = Span.ReadOnly(Span.Slice(dst, 4, 4))
        cincoffsetimm c13, c12, 4
        li      t0, 4
        csetbounds c13, c13, t0
        li      t0, {view_mask}
        candperm c13, c13, t0
{tail_op}\
__slice_bad_permissions:
        li      a0, 2
        j       __slice_ret
__slice_fail:
        li      a0, 1
__slice_ret:
        lc      c1, 16(c2)
        cincoffsetimm c2, c2, 32
        cjalr   cnull, cra, 0
"""


def _cold_branch_image(original: bytes, word: int) -> tuple[bytes, int]:
    """Replace the passing control's error return instruction, preserving its layout."""
    stream = cd.compose(_purecap_cheri_asm_stream("pass"))
    _, symbols, _ = cd.asm.Assembler(stream).assemble(record_sites=False)
    _, pc = symbols["__slice_fail"]
    start, = struct.unpack_from("<Q", original, image.EHDR_SIZE + 8)
    site = start + pc - cd.asm.TEXT_BASE
    if original[site:site + 4] != bytes.fromhex("1b051000"):  # addiw a0, zero, 1
        raise ValueError("purecap error-branch control did not find the one-word failure return")
    return original[:site] + word.to_bytes(4, "little") + original[site + 4:], pc


def _run_scalar_cold_branch(simulator: list[str], profile: Path, directory: Path) -> dict[str, object]:
    """Retain the cold error-branch variant and its passing target run."""
    original = (directory / "purecap_pass.elf").read_bytes()
    mutant, pc = _cold_branch_image(original, SCALAR_COLD_BRANCH_WORD)
    elf = directory / SCALAR_COLD_BRANCH_ELF
    elf.parent.mkdir()
    elf.write_bytes(mutant)
    observations: list[dict[str, object]] = []
    simulation = cd.run_image(simulator, profile, elf, elf.parent, observations=observations)
    if simulation.verdict != "pass" or not observations:
        raise ValueError(f"purecap error-branch control lost its passing execution: {simulation.detail}")
    return {"pc": pc, "word": SCALAR_COLD_BRANCH_WORD, "process": observations[0]}


def _verify_retained_scalar_cold_branch(row: object, directory: Path, artifacts: dict[str, object],
                                        simulator: str, profile: str, original: bytes,
                                        passing: tuple[str, int | None, list[str]]) -> None:
    """Recheck the exact one-word mutation, scalar refusal and unchanged passing trace."""
    word = SCALAR_COLD_BRANCH_WORD
    mutant, pc = _cold_branch_image(original, word)
    elf = directory / SCALAR_COLD_BRANCH_ELF
    if (not isinstance(row, dict) or type(row.get("pc")) is not int or row["pc"] != pc
            or type(row.get("word")) is not int or row["word"] != word or not elf.is_file()
            or elf.read_bytes() != mutant):
        raise ValueError("first-slice receipt scalar error-branch mutation changed or is missing")
    try:
        _check_purecap_control_image(mutant)
    except ValueError as error:
        if f"instruction {word:#010x} at PC {pc:#x}" not in str(error):
            raise
    else:
        raise ValueError("purecap error-branch control unexpectedly passed the scalar profile")
    if _verify_retained_simulator_process(row.get("process"), elf, simulator, profile, artifacts,
                                          _linked_text(mutant)) != passing:
        raise ValueError("purecap error-branch control changed the passing Sail trace")


def default_freehold_ccomp() -> Path | None:
    """Return the first installed FreeHold typed CompCert binary from `DEFAULT_CCOMP_CANDIDATES`."""
    return _resolve_ccomp(None)


def _resolve_ccomp(ccomp_path: Path | None) -> Path | None:
    if ccomp_path is not None:
        if not ccomp_path.is_file():
            raise ValueError(f"--ccomp requires the FreeHold typed compiler executable at {ccomp_path}")
        return ccomp_path.resolve()
    for candidate in DEFAULT_CCOMP_CANDIDATES:
        path = Path(candidate)
        if path.is_file():
            return path.resolve()
    return None


def _run_negative_controls(compiled: holdfast_parser.Build, directory: Path) -> list[dict[str, object]]:
    results: list[dict[str, object]] = []
    sources = directory / "negative-controls"
    sources.mkdir()
    for ctrl in NEGATIVE_CONTROLS:
        raw = ctrl.source.encode("utf-8")
        (sources / f"{ctrl.name}.hf").write_bytes(raw)
        # Must parse cleanly as schema-2 surface syntax; syntax refusal is never a semantic control.
        parsed = holdfast_parser.parse_source(compiled, raw, surface=True)
        try:
            holdfast_elaborate.elaborate(raw, parsed)
        except HoldFastError as error:
            if error.kind != ctrl.expected_kind or ctrl.expected_substring not in error.message:
                raise ValueError(
                    f"negative control {ctrl.name}: expected {ctrl.expected_kind} containing "
                    f"'{ctrl.expected_substring}', got {error.kind}: {error.message}"
                ) from error
            ctrl.check_location(error.line, error.column)
            results.append({
                "name": ctrl.name,
                "parsed_surface": True,
                "category": error.kind,
                "line": error.line,
                "column": error.column,
                "message": error.message,
            })
        else:
            raise ValueError(f"negative control {ctrl.name} was unexpectedly accepted")
    return results


def _check_capacity_structure(small_state: holdfast_elaborate._Elaborator,
                              large_state: holdfast_elaborate._Elaborator) -> None:
    small_literal = small_state.render(_int_term(_INT_SPECS["usize"], 8))
    large_literal = large_state.render(_int_term(_INT_SPECS["usize"], 1_000_000_000))
    if not any(large_literal in decl for decl in large_state.output):
        raise ValueError("capacity-invariance gate did not exercise the large capacity numeral")
    if small_state.output != [decl.replace(large_literal, small_literal) for decl in large_state.output]:
        raise ValueError("capacity-invariance gate changed proof structure beyond the encoded capacity numeral")


def _run_capacity_invariance_gate(
    compiled: holdfast_parser.Build,
    directory: Path,
    steps: list[dict[str, object]],
) -> dict[str, object]:
    small_src = _capacity_fixture("8usize")
    large_src = _capacity_fixture("1_000_000_000usize")
    (directory / "CapSmall.hf").write_bytes(small_src)
    (directory / "CapLarge.hf").write_bytes(large_src)
    small_parsed = holdfast_parser.parse_source(compiled, small_src, surface=True)
    large_parsed = holdfast_parser.parse_source(compiled, large_src, surface=True)
    small_elab, small_state = holdfast_elaborate._checked_elaboration(small_src, small_parsed)
    large_elab, large_state = holdfast_elaborate._checked_elaboration(large_src, large_parsed)

    small_work = holdfast_elaborate.MAX_WORK - small_state.work
    large_work = holdfast_elaborate.MAX_WORK - large_state.work
    small_red = holdfast_elaborate.MAX_REDUCTIONS - small_state.reductions
    large_red = holdfast_elaborate.MAX_REDUCTIONS - large_state.reductions

    if len(small_state.output) != len(large_state.output):
        raise ValueError(
            f"capacity-invariance gate failed: obligation count differs ({len(small_state.output)} vs {len(large_state.output)})"
        )
    if small_work != large_work or small_red != large_red:
        raise ValueError(
            f"capacity-invariance gate failed: work/reduction profile differs "
            f"(small={small_work}/{small_red}, large={large_work}/{large_red})"
        )
    _check_capacity_structure(small_state, large_state)
    # The concrete usize encoder uses the same number of nibbles at both capacities.
    if len(small_elab.gallina) != len(large_elab.gallina):
        raise ValueError(
            f"capacity-invariance gate failed: emitted Gallina byte length differs "
            f"({len(small_elab.gallina)} vs {len(large_elab.gallina)})"
        )

    small_v = directory / "CapSmall.v"
    large_v = directory / "CapLarge.v"
    small_v.write_text(small_elab.gallina, encoding="utf-8", newline="")
    large_v.write_text(large_elab.gallina, encoding="utf-8", newline="")

    def compile_cap(target_name: str, log_name: str) -> list[dict[str, object]]:
        local_steps: list[dict[str, object]] = []
        _run(_opam(["rocq", "c", "-q", "-R", str(directory), "HoldFastFirstSlice", target_name]),
             directory, directory / log_name, local_steps)
        return local_steps

    with ThreadPoolExecutor(max_workers=2) as pool:
        cap_results = list(pool.map(
            compile_cap,
            (small_v.name, large_v.name),
            ("CapSmall.compile.log", "CapLarge.compile.log"),
        ))
    for local_steps in cap_results:
        steps.extend(local_steps)
    _run(_opam(["rocqchk", "-o", "-R", str(directory), "HoldFastFirstSlice",
                "HoldFastFirstSlice.CapSmall", "HoldFastFirstSlice.CapLarge"]),
         directory, directory / "CapGate.kernel.log", steps)
    solver_ledger.audit_rocqchk_context(
        (directory / "CapGate.kernel.log").read_text(encoding="utf-8"),
        allowed_axioms=(),
    )
    return {
        "small_capacity": "8usize",
        "large_capacity": "1_000_000_000usize",
        "obligation_count": len(small_state.output),
        "work_steps": small_work,
        "reduction_steps": small_red,
        "gallina_bytes": len(small_elab.gallina),
        "kernel_checked": True,
    }


def _qualify_attempt(
    root: Path,
    directory: Path,
    steps: list[dict[str, object]],
    ccomp_path: Path | None,
    compiled: holdfast_parser.Build,
    timing: packet_trace.Recorder | None = None,
) -> dict[str, object]:
    source_path = root / EXAMPLE
    source = holdfast_parser.read_source(source_path)
    resolved_ccomp = _resolve_ccomp(ccomp_path)
    controls = PERTURBED_CASES if resolved_ccomp is not None else ()
    phase = nullcontext if timing is None else timing.span
    with phase("packet"):
        if timing is not None:
            timing.source_size(len(source))
        with phase("parse"):
            parsed = holdfast_parser.parse_source(compiled, source, surface=True)

        translated = _elaborate_packet(source, parsed, phase=phase)
        if translated != _elaborate_packet(source, parsed):
            raise ValueError("first_slice.hf elaboration is nondeterministic")
        exports = [*solver_ledger.math_exports(translated.gallina), *solver_ledger.word_exports(translated.gallina)]
        for required_suffix in (*EXPECTED_LAWS, *EXPECTED_CONTRACT_OBLIGATIONS, *EXPECTED_SCENARIO_THEOREMS):
            if not any(exp.endswith(f"_{required_suffix}") for exp in exports):
                raise ValueError(f"emitted Gallina is missing required obligation '{required_suffix}'")

        gallina_path = directory / "FirstSlice.v"
        gallina_path.write_text(translated.gallina, encoding="utf-8", newline="")
        _run(
            _opam(["rocq", "c", "-q", "-R", str(directory), "HoldFastFirstSlice", gallina_path.name]),
            directory,
            directory / "FirstSlice.compile.log",
            steps,
            timing=timing,
        )

        module = gallina_module_name(translated.module)
        audited = [f"{module}.{name}" for name in exports]
        assumptions_path = directory / "FirstSliceAssumptions.v"
        assumptions_path.write_text(
            solver_ledger.build_audit_script(
                "From HoldFastFirstSlice Require Import FirstSlice.",
                [f"FirstSlice.{name}" for name in audited],
            ),
            encoding="utf-8",
            newline="",
        )
        assumptions_out = _run(
            _opam(["rocq", "c", "-q", "-R", str(directory), "HoldFastFirstSlice", assumptions_path.name]),
            directory,
            directory / "FirstSlice.assumptions.log",
            steps,
            timing=timing,
        )
        trusted = solver_ledger.ledger(translated.gallina)
        reported_trust, statements_sha256 = solver_ledger.parse_full_audit(
            assumptions_out, len(audited), module, trusted,
        )

        _run(
            _opam(["rocqchk", "-o", "-R", str(directory), "HoldFastFirstSlice", "HoldFastFirstSlice.FirstSlice"]),
            directory,
            directory / "FirstSlice.kernel.log",
            steps,
            timing=timing,
        )
        first_slice_axioms = tuple(f"HoldFastFirstSlice.FirstSlice.{module}.{entry.axiom}" for entry in trusted)
        solver_ledger.audit_rocqchk_context(
            (directory / "FirstSlice.kernel.log").read_text(encoding="utf-8"),
            allowed_axioms=first_slice_axioms,
        )

        with phase("lower-to-c"):
            sources, provenance = _packet_lowering(source, parsed, translated, controls)
        c_source = sources[0]

    # Require the kernel to reject a corrupted copy of FirstSlice.v.
    corrupted_v = directory / "FirstSliceCorrupted.v"
    corrupted_text = _corrupted_proof(translated.gallina)
    corrupted_v.write_text(corrupted_text, encoding="utf-8", newline="")
    corrupt_proc = subprocess.run(
        _opam(["rocq", "c", "-q", "-R", str(directory), "HoldFastFirstSlice", corrupted_v.name]),
        cwd=directory,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=TIMEOUT,
        check=False,
    )
    corruption_log = directory / "FirstSliceCorrupted.compile.log"
    corruption_log.write_text(corrupt_proc.stdout + corrupt_proc.stderr, encoding="utf-8", newline="")
    steps.append({"command": corrupt_proc.args, "cwd": str(directory),
                  "returncode": corrupt_proc.returncode, "expected_refusal": True,
                  "log": str(corruption_log), "log_sha256": file_sha256(corruption_log),
                  **_stream_identity(corrupt_proc.stdout, corrupt_proc.stderr)})
    _check_corruption_refusal(translated.gallina, corrupt_proc.returncode,
                              corrupt_proc.stdout + corrupt_proc.stderr)

    packet_layout = _replay_packet_proof(PACKET_SPAN_PROOF, root, directory, steps, ())
    packet_source = _replay_packet_proof(PACKET_SOURCE_PROOF, root, directory, steps, first_slice_axioms)

    # Check that a much larger capacity leaves the proof skeleton unchanged.
    cap_gate = _run_capacity_invariance_gate(compiled, directory, steps)

    neg_controls = _run_negative_controls(compiled, directory)

    c_path = directory / "first_slice.c"
    c_path.write_text(c_source, encoding="utf-8", newline="\n")

    loaded_env = env.load(toolchain=False)
    profile = loaded_env.profile.resolve()
    sim_path = loaded_env.simulator.resolve()
    if not sim_path.is_file():
        raise ValueError(f"Sail emulator not found at {sim_path}; run `python tools/run.py model build`")
    simulator = [str(sim_path)]

    # Execute the handwritten capability and fault controls in the Sail simulator.
    purecap_processes: dict[str, object] = {}
    for mode, expected_verdict, expected_code in PURECAP_CASES:
        asm_stream = _purecap_cheri_asm_stream(mode)
        asm_elf = directory / f"purecap_{mode}.elf"
        refusals, _ = cd.assemble(asm_stream, f"purecap_{mode}", asm_elf)
        if refusals:
            raise ValueError(f"purecap_{mode} assembly refused: {refusals}")
        _check_purecap_control_image(asm_elf.read_bytes())
        processes: list[dict[str, object]] = []
        simulation = cd.run_image(simulator, profile, asm_elf, directory, observations=processes)
        if simulation.verdict != expected_verdict or simulation.htif_code != expected_code:
            raise ValueError(
                f"purecap_{mode} expected ({expected_verdict}, {expected_code}), "
                f"got ({simulation.verdict}, {simulation.htif_code}): {simulation.detail}"
            )
        purecap_processes[mode] = processes[0]
    scalar_cold_branch = _run_scalar_cold_branch(simulator, profile, directory)

    # Compare CompCert's Clight interpretation with Sail execution of its compiled output.
    programs: list[dict[str, object]] = []
    assembly_sha256: str | None = None
    if resolved_ccomp is not None:
        ccomp_cmd = [str(resolved_ccomp), env.typed_ccomp_flag(), "-dclight"]

        def run_control(case: tuple[int, str]) -> tuple[dict[str, object], str]:
            check_id, label = case
            program = cd.Program(label, "given", sources[check_id], _HARNESS_CHECKS, check_id)
            processes: list[dict[str, object]] = []
            run = cd.run_program(program, ccomp_cmd, directory, simulator, profile, "",
                                 interp=True, observations=processes)
            if (not cd.as_expected(run) or run.interpreted is None or run.interpreted.program_exit_code != check_id
                    or run.simulation is None or run.compiled is None):
                subject = (f"perturbed C control {label} (check {check_id}) did not fail as expected"
                           if check_id else "CompCert/Sail execution of first_slice.c failed")
                raise ValueError(
                    f"{subject}: verdict={run.verdict}, detail={run.detail}, interp={run.interpreted}"
                )
            if check_id == 0 and not (directory / "first_slice/first_slice.light.c").is_file():
                raise ValueError("CompCert -dclight did not emit first_slice.light.c")
            return {
                "name": label, "expect": check_id, "source_sha256": run.source_sha256,
                "preprocessed_sha256": run.compiled.preprocessed.sha256,
                "image_bytes": run.image_bytes, "processes": processes,
            }, run.compiled.stream_sha256

        cases = ((0, "first_slice"), *controls)
        with ThreadPoolExecutor(max_workers=min(4, os.process_cpu_count() or 1, len(cases))) as pool:
            runs = list(pool.map(run_control, cases))
        programs = [program for program, _ in runs]
        assembly_sha256 = runs[0][1]

    artifacts: dict[str, object] = dict(_artifacts(directory))
    if assembly_sha256 is not None and artifacts.get(str(directory / "first_slice/first_slice.s")) != assembly_sha256:
        raise ValueError("first-slice assembly changed after compilation")
    purecap_runs, ccomp_evidence, entry_observations = _derive_execution(
        _execution_inputs(ccomp_path), purecap_processes, scalar_cold_branch, programs, directory, artifacts,
    )
    return {
        # Acceptance also requires an empty solver-trust ledger.
        "status": "passed",
        "accepted": not trusted,
        "source": str(source_path),
        "source_sha256": _sha256(source),
        "gallina": str(gallina_path),
        "gallina_sha256": file_sha256(gallina_path),
        "kernel_checked": not trusted,
        "solver_trusted_count": len(trusted),
        "solver_trusted_axioms": reported_trust,
        "assumption_exports_count": len(exports),
        "statements_sha256": statements_sha256,
        "packet_span_layout": packet_layout,
        "packet_source_correspondence": packet_source,
        "proof_corruption_refused": True,
        "capacity_invariance": cap_gate,
        "negative_controls_count": len(neg_controls),
        "negative_controls": neg_controls,
        "lowering_provenance": provenance,
        "lowered_c": str(c_path),
        "lowered_c_sha256": file_sha256(c_path),
        "purecap_cheri_runs": purecap_runs,
        "scalar_cold_branch": scalar_cold_branch,
        "compcert_sail": ccomp_evidence,
        "target_entry_observations": entry_observations,
        "inventory": build_foundation_inventory(trusted),
    }


def qualify(root: Path, *, ccomp_path: Path | None = None, trace_phases: bool = False) -> dict[str, object]:
    """Qualify the development harness without a source or machine admission verdict."""
    work = _work_root(root)
    with FileLock(work / "qualification.lock", timeout=5):
        latest = work / "qualification.json"
        latest.unlink(missing_ok=True)
        directory = Path(tempfile.mkdtemp(prefix="slice-", dir=work))
        steps: list[dict[str, object]] = []
        attempt: dict[str, object] = {
            "schema": 2,
            "scope": "holdfast-first-slice-qualification",
            "status": "running",
            "directory": str(directory),
            "steps": steps,
            "full_machine_refinement_closed": False,
            "source_correspondence": False,
            "artifact_accepted": False,
            "production_admission": False,
            "remaining_chain_owners": [
                "Q35b", "Q35o", "Q35p", "Q35n", "Q35q", "Q35k", "Q35l", "Q35d", "M1.2g",
            ],
            "inventory": build_foundation_inventory(),
        }
        publish_report(directory / "attempt.json", attempt)
        timing = packet_trace.Recorder() if trace_phases else None
        try:
            execution = _execution_inputs(ccomp_path)
            inputs = _inputs(root)
            revision = _revision(root)
            tools = replay._toolchain(root, directory, steps)
            runtime = replay._runtime(directory, steps)
            compiled = holdfast_parser.build(root)
            parser_receipt = copy.deepcopy(compiled.receipt)
            outputs = replay._parser_outputs(compiled)
            attempt.update({"inputs": inputs, "producer_revision": revision,
                            "toolchain": tools, "runtime": runtime,
                            "execution_inputs": execution, "parser": parser_receipt,
                            "parser_outputs": outputs})
            publish_report(directory / "attempt.json", attempt)
            if timing is not None:
                prover_files = cast("dict[str, str]", runtime["files_sha256"])
                attempt["trace_runtime_sha256"] = packet_runtime.identity(compiled.executable, prover_files, directory)
            attempt.update(_qualify_attempt(root, directory, steps, ccomp_path, compiled, timing))
            if timing is not None:
                _require(packet_runtime.identity(compiled.executable, cast("dict[str, str]", runtime["files_sha256"]),
                                                 directory) == attempt["trace_runtime_sha256"],
                         "packet compiler runtime changed during measurement")
                timeline = timing.export(packet_trace.subjects(attempt), "passed")
                _check_trace(root, attempt, timeline, steps)
                publish_report(directory / packet_trace.FILENAME, timeline)
                attempt["compiler_trace"] = str(directory / packet_trace.FILENAME)
            reported_outputs = _reported_outputs(attempt)
            produced_outputs = _artifacts(directory)
            for proof in PACKET_PROOFS:
                _require(produced_outputs.get(str(directory / f"{proof.unit}.v")) == inputs[proof.source],
                         f"{proof.unit} changed before its proof replay")
            _require(_inputs(root) == inputs and _revision(root) == revision
                     and replay._toolchain(root, directory, steps) == tools
                     and replay._runtime(directory, steps) == runtime
                     and _execution_inputs(ccomp_path) == execution,
                     "first-slice inputs, toolchain or runtime changed during qualification")
            _require(compiled.receipt == parser_receipt and replay._parser_outputs(compiled) == outputs
                     and holdfast_parser._toolchain(root) == parser_receipt["toolchain"],
                     "first-slice parser identity changed during qualification")
            replay._observations([], steps)
            final_outputs = _artifacts(directory)
            _require(_reported_outputs(attempt) == reported_outputs
                     and all(final_outputs.get(name) == digest for name, digest in produced_outputs.items()),
                     "first-slice outputs changed during final identity checks")
            attempt["artifacts_sha256"] = final_outputs
        except (Exception, KeyboardInterrupt) as error:
            if timing is not None:
                outcome = "cancelled" if isinstance(error, KeyboardInterrupt) else "refused"
                publish_report(directory / packet_trace.FILENAME, timing.export(packet_trace.digest(attempt.get("inputs")), outcome))
            attempt.update({
                "status": "failed",
                "kernel_checked": False,
                "accepted": False,
                "error": f"{type(error).__name__}: {error}",
            })
            publish_report(directory / "attempt.json", attempt)
            raise
        else:
            publish_report(directory / "attempt.json", attempt)
            publish_report(latest, attempt)
            return attempt


def _check_trace(root: Path, receipt: dict[str, object], timeline: dict[str, object],
                 steps: list[dict[str, object]]) -> None:
    workers = {packet_trace.PROOF_STEPS[log][1]: cast("int", step.get("observed_pid")) for step in steps
               if (log := Path(str(step.get("log"))).name) in packet_trace.PROOF_STEPS}
    packet_trace.validate(timeline, packet_trace.subjects(receipt), (root / EXAMPLE).stat().st_size, workers)
    durations = {event["name"]: event["dur"] for event in cast("list[dict[str, object]]", timeline["traceEvents"])
                 if event["ph"] == "X"}
    proof_steps = [step for step in steps if Path(str(step.get("log"))).name in packet_trace.PROOF_STEPS]
    if len(proof_steps) != len(packet_trace.PROOF_STEPS):
        raise ValueError("packet trace proof step inventory is incomplete or duplicated")
    for step in proof_steps:
        phase, child = packet_trace.PROOF_STEPS[Path(str(step["log"])).name]
        elapsed = step.get("elapsed_ns")
        if type(elapsed) is not int or elapsed < 0 or any(
                cast("int", durations[name]) > (elapsed + 999) // 1000 for name in (phase, child)):
            raise ValueError("packet proof interval exceeds its observed command lifetime")


def verify_bindings(root: Path, receipt_path: Path, *, ccomp_path: Path | None = None) -> dict[str, object]:
    """Check a local receipt or a transported copy against the locally selected producers."""
    bundle = receipt_path.absolute() if receipt_path.is_dir() else None
    if bundle is not None:
        receipt_path = packet_bundle.subject(bundle, "qualification.json")
    elif ccomp_path is not None:
        raise ValueError("--ccomp selects the consumer compiler for a portable packet bundle")
    with receipt_path.open("rb") as stream:
        raw = read_bounded(stream, RECEIPT_BYTES)
    if len(raw) > RECEIPT_BYTES:
        raise ValueError("first-slice receipt exceeds its size bound")
    try:
        value = json.loads(raw, object_pairs_hook=unique_object)
    except (ValueError, RecursionError) as error:
        raise ValueError("first-slice receipt is malformed") from error
    if (not isinstance(value, dict) or type(value.get("schema")) is not int or value["schema"] != 2
            or value.get("scope") != "holdfast-first-slice-qualification" or value.get("status") != "passed"):
        raise ValueError("first-slice receipt has unsupported scope, schema or status")
    original = cast("dict[str, object]", value)
    with ExitStack() as lease:
        return _bind_receipt(root, receipt_path, original, raw, bundle, ccomp_path, lease)


def _bind_receipt(root: Path, receipt_path: Path, original: dict[str, object], raw: bytes,
                  bundle: Path | None, ccomp_path: Path | None, lease: ExitStack) -> dict[str, object]:
    receipt = original
    if bundle is not None:
        packet_bundle.subject(bundle, "artifacts/FirstSlice.v")
        receipt = packet_bundle.relocate(original, bundle / "artifacts", root / EXAMPLE, EXAMPLE)
    if receipt.get("inputs") != _inputs(root) or receipt.get("producer_revision") != _revision(root):
        raise ValueError("first-slice receipt source inputs or producer revision changed")
    missing = _unqualified_deployed_claims()
    inventory = receipt.get("inventory")
    if (any(receipt.get(key) is not False for key in (
            "artifact_accepted", "source_correspondence", "production_admission", "full_machine_refinement_closed"))
            or not isinstance(inventory, dict) or inventory.get("missing_deployed_evidence") != missing):
        claims = ", ".join(missing)
        raise ValueError(f"first-slice receipt lacks exact-image evidence for {claims}")
    execution = receipt.get("execution_inputs")
    if not isinstance(execution, dict) or not isinstance(execution.get("files"), dict):
        raise TypeError("first-slice receipt execution identities are malformed")
    ccomp = execution["files"].get("ccomp")
    if ccomp is not None and (not isinstance(ccomp, dict) or not isinstance(ccomp.get("path"), str)):
        raise ValueError("first-slice receipt compiler identity is malformed")
    compiler = ccomp_path if bundle is not None else None if ccomp is None else Path(ccomp["path"])

    def execution_matches() -> bool:
        local = _execution_inputs(compiler)
        return local == execution if bundle is None else packet_bundle.match_execution(execution, local)

    if not execution_matches():
        raise ValueError("first-slice receipt execution inputs changed")
    parser_receipt = receipt.get("parser")
    if (not isinstance(parser_receipt, dict) or not isinstance(parser_receipt.get("directory"), str)
            or not isinstance(parser_receipt.get("generated_sha256"), dict)):
        raise TypeError("first-slice receipt parser identity is malformed")
    if bundle is None:
        directory = _receipt_directory(parser_receipt["directory"], holdfast_parser._work_root(root), "build-")
        compiled = holdfast_parser.Build(directory, directory / "holdfast-parser", parser_receipt)
    else:
        packet_bundle.producer_path(parser_receipt["directory"], prefix="build-")
        compiled = lease.enter_context(holdfast_parser.cached_build(root))
        if (parser_receipt["generated_sha256"] != compiled.receipt["generated_sha256"]
                or parser_receipt.get("runtime_sha256") != compiled.receipt["runtime_sha256"]):
            raise ValueError("transported packet parser outputs or runtime differ from the local build")
    if (parser_receipt.get("inputs") != holdfast_parser._inputs(root)
            or parser_receipt.get("toolchain") != holdfast_parser._toolchain(root)
            or replay._parser_outputs(compiled) != receipt.get("parser_outputs")):
        raise ValueError("first-slice receipt parser identities changed")
    artifacts = receipt.get("artifacts_sha256")
    directory_name = receipt.get("directory")
    if not isinstance(directory_name, str) or not isinstance(artifacts, dict):
        raise TypeError("first-slice receipt output inventory is malformed")
    output_directory = (bundle / "artifacts" if bundle is not None
                        else _receipt_directory(directory_name, _work_root(root), "slice-"))
    if (bundle is not None and (output_directory / "attempt.json").exists()) or _artifacts(output_directory) != artifacts:
        raise ValueError("first-slice receipt outputs changed")
    source_proof_audit = _verify_retained_proof(root, receipt, output_directory, artifacts)
    timeline_path = output_directory / packet_trace.FILENAME
    if "compiler_trace" in receipt or str(timeline_path) in artifacts:
        if receipt.get("compiler_trace") != str(timeline_path) or timeline_path.stat().st_size > packet_trace.MAX_BYTES:
            raise ValueError("packet compiler trace path or size changed")
        timeline = json.loads(timeline_path.read_bytes(), object_pairs_hook=unique_object)
        _check_trace(root, original, timeline, cast("list[dict[str, object]]", original["steps"]))
    provenance, compiler_sources, protected_component_sha256 = _reconstruct_lowering(
        root, compiler_available=ccomp is not None,
    )
    if (CheckedElaboration.encode_syntax(receipt.get("lowering_provenance")) != CheckedElaboration.encode_syntax(provenance)
            or any(receipt.get(key) != provenance[key] for key in ("source_sha256", "gallina_sha256", "lowered_c_sha256"))):
        raise ValueError("retained packet lowering or generated subjects differ from the checked source")
    for name, digest in compiler_sources.items():
        if artifacts.get(str(output_directory / f"{name}.c")) != digest:
            raise ValueError(f"retained compiler source {name}.c differs from the checked lowering")
    _verify_retained_negative_controls(receipt, output_directory, artifacts)
    entry_observations = _verify_retained_execution(receipt, output_directory, artifacts)
    if CheckedElaboration.encode_syntax(receipt.get("target_entry_observations")) != (
            CheckedElaboration.encode_syntax(entry_observations)):
        raise ValueError("first-slice receipt target entry observations differ from retained traces")
    with tempfile.TemporaryDirectory(prefix="bindings-", dir=_work_root(root)) as temporary:
        steps: list[dict[str, object]] = []
        runtime = replay._runtime(Path(temporary), steps)
        if (replay._toolchain(root, Path(temporary), steps) != receipt.get("toolchain")
                or runtime != receipt.get("runtime")):
            raise ValueError("first-slice receipt prover or runtime changed")
        if "compiler_trace" in receipt and packet_runtime.identity(
                compiled.executable, cast("dict[str, str]", runtime["files_sha256"]),
                output_directory) != receipt.get("trace_runtime_sha256"):
            raise ValueError("packet compiler trace runtime changed")
    if (receipt.get("inputs") != _inputs(root) or receipt.get("producer_revision") != _revision(root)
            or not execution_matches()
            or parser_receipt.get("inputs") != holdfast_parser._inputs(root)
            or parser_receipt.get("toolchain") != holdfast_parser._toolchain(root)
            or replay._parser_outputs(compiled) != receipt.get("parser_outputs")
            or _artifacts(output_directory) != artifacts):
        raise ValueError("first-slice receipt inputs or outputs changed during binding check")
    with receipt_path.open("rb") as stream:
        if read_bounded(stream, RECEIPT_BYTES) != raw:
            raise ValueError("first-slice receipt changed during binding check")
    return {"schema": 1, "scope": "holdfast-first-slice-binding-check", "status": "matched",
            "receipt": str(receipt_path), "receipt_sha256": _sha256(raw),
            "inputs": receipt["inputs"], "execution_inputs": execution,
            "protected_component_sha256": protected_component_sha256,
            "source_proof_audit": source_proof_audit,
            "proof_replayed": False, "artifact_accepted": False, "production_admission": False,
            "missing_deployed_evidence": missing}


def export_bundle(receipt: Path, binding: dict[str, object], directory: Path) -> None:
    """Copy the exact verified receipt and its inventoried bytes into a new staging directory."""
    raw, report = packet_bundle.read_report(receipt, RECEIPT_BYTES, str(binding["receipt_sha256"]))
    origin = packet_bundle.producer_path(report["directory"], prefix="slice-")
    files = {packet_bundle.producer_path(name).relative_to(origin).as_posix(): digest
             for name, digest in cast("dict[str, str]", report["artifacts_sha256"]).items()}
    packet_bundle.copy_files(origin, files, directory / "artifacts",
                             max_entries=ARTIFACT_ENTRIES, max_bytes=ARTIFACT_BYTES)
    (directory / "qualification.json").write_bytes(raw)
