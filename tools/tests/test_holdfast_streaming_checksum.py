# SPDX-License-Identifier: Apache-2.0
"""Replay the partition law and exercise the emitted streaming checksum."""

from __future__ import annotations

from typing import cast

from tests.harness import TOOLS, Case, ensure
from toolchain import elaborate, parser, rocq_cache, solver_ledger, sync_lowering

INDEPENDENT_CASES = True


def _check_partition_theorem() -> None:
    source = (TOOLS / "rocq" / "streaming_checksum.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(source)
    ensure(not solver_ledger.ledger(source), "streaming proof introduced axioms")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("streaming_checksum.v", source.encode("utf-8"))],
        audit_imports=("streaming_checksum",),
        theorem_refs=(
            "StreamingChecksumModel.update_empty",
            "StreamingChecksumModel.update_app",
            "StreamingChecksumModel.update_partition",
            "StreamingChecksumModel.update_preserves_history",
        ),
        module_name="StreamingChecksumModel",
        prefix="holdfast-streaming-partition-",
    )
    ensure(not axioms, f"streaming proof has kernel assumptions: {axioms}")


def _check_erasure_and_native_partitions() -> None:
    root = TOOLS.parent
    source = (root / "examples" / "streaming_checksum.hf").read_bytes()
    proof_only = b"assert AcceptedBytes(Seq.Empty<byte>(), in chunk) == chunk.Model;"
    ensure(source.count(proof_only) == 1, "expected one proof-only use of the accepted-byte model")
    changed_proof = source.replace(proof_only, b"assert chunk.Model == chunk.Model;")
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        changed_parsed = parser.parse_source(compiled, changed_proof, surface=True)
    checked = elaborate.elaborate(source, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    ensure(not solver_ledger.ledger(checked.gallina), "streaming source admitted a proof obligation")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("StreamingChecksum.v", checked.gallina.encode("utf-8"))],
        audit_imports=("StreamingChecksum",),
        theorem_refs=("HoldFast_StreamingChecksum.holdfast_d0_AcceptedBytes", "HoldFast_StreamingChecksum.holdfast_d1_Update"),
        module_name="HoldFast_StreamingChecksum",
        prefix="holdfast-streaming-source-",
    )
    ensure(not axioms, f"streaming source has kernel assumptions: {axioms}")

    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    changed_lowered = sync_lowering.lower_module(changed_proof, changed_parsed)
    ensure(lowered.c_source == changed_lowered.c_source, "proof-only history changed the emitted C bytes")
    signatures = cast("list[dict[str, object]]", lowered.receipt["executable_signatures"])
    ensure(
        [{key: value for key, value in signature.items() if key != "span"} for signature in signatures] == [{
            "name": "Update",
            "parameters": [["state", "u8"], ["chunk", "Span"]],
            "result": "u8",
        }],
        "streaming checksum grew a represented history or changed its public signature",
    )
    driver = (TOOLS / "tests" / "fixtures" / "streaming_checksum.c").read_text(encoding="utf-8")
    result = sync_lowering.verify_lowered_c(lowered, driver)
    ensure(result["stdout"] == "65536 partitions\n", f"unexpected native partition report: {result}")


def cases() -> list[Case]:
    return [
        Case("Rocq checksum partition and accepted history laws", _check_partition_theorem, lane="toolchain"),
        Case("streaming checksum history erasure and native partition observations", _check_erasure_and_native_partitions,
             lane="toolchain"),
    ]
