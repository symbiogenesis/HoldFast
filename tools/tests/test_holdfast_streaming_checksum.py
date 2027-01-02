# SPDX-License-Identifier: Apache-2.0
"""Check the streaming laws and replay the emitted helpers in an ordered prefix scan."""

from __future__ import annotations

from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    elaborate,
    parser,
    rocq_cache,
    solver_ledger,
    streaming_schedule,
    sync_lowering,
)

INDEPENDENT_CASES = True


def _check_partition_theorem() -> None:
    source = (TOOLS / "rocq" / "streaming_checksum.v").read_text(encoding="utf-8")
    ensure(not solver_ledger.ledger(source), "streaming proof introduced axioms")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("streaming_checksum.v", source.encode("utf-8"))],
        audit_imports=("streaming_checksum",),
        theorem_refs=(
            "StreamingChecksumModel.update_empty",
            "StreamingChecksumModel.update_app",
            "StreamingChecksumModel.update_partition",
            "StreamingChecksumModel.update_preserves_history",
            "StreamingChecksumModel.compose_identity",
            "StreamingChecksumModel.compose_assoc",
            "StreamingChecksumModel.advance_compose",
            "StreamingChecksumModel.summarize_bytes",
            "StreamingChecksumModel.chunk_correct",
            "StreamingChecksumModel.sweep_bytes",
            "StreamingChecksumModel.reduction_correct",
            "StreamingChecksumModel.scan_correct",
            "StreamingChecksumModel.scan_prefix",
            "StreamingChecksumModel.balanced_correct",
        ),
        module_name="StreamingChecksumModel",
        prefix="holdfast-streaming-partition-",
    )
    ensure(not axioms, f"streaming proof has kernel assumptions: {axioms}")


def _check_erasure_and_native_partitions() -> None:
    root = TOOLS.parent
    source = (root / streaming_schedule.SOURCE).read_bytes()
    proof_only = b"assert AcceptedBytes(Seq.Empty<byte>(), in chunk) == chunk.Model;"
    ensure(source.count(proof_only) == 1, "expected one proof-only use of the accepted-byte model")
    changed_proof = source.replace(proof_only, b"assert chunk.Model == chunk.Model;")
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        changed_parsed = parser.parse_source(compiled, changed_proof, surface=True)
    checked = elaborate.elaborate(source, parsed)
    ensure(not solver_ledger.ledger(checked.gallina), "streaming source admitted a proof obligation")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("StreamingChecksum.v", checked.gallina.encode("utf-8"))],
        audit_imports=("StreamingChecksum",),
        theorem_refs=(
            "HoldFast_Sequences_StreamingChecksum.holdfast_d0_AcceptedBytes",
            "HoldFast_Sequences_StreamingChecksum.holdfast_d1_Update",
            "HoldFast_Sequences_StreamingChecksum.holdfast_d2_Summarize",
            "HoldFast_Sequences_StreamingChecksum.holdfast_d2_Summarize_post_weight",
            "HoldFast_Sequences_StreamingChecksum.holdfast_d4_Advance",
            "HoldFast_Sequences_StreamingChecksum.holdfast_d4_Advance_ensures_0",
            "HoldFast_Sequences_StreamingChecksum.holdfast_d6_Compose",
            "HoldFast_Sequences_StreamingChecksum.holdfast_d6_Compose_post_weight",
            "HoldFast_Sequences_StreamingChecksum.holdfast_d6_Compose_ensures_0",
            "HoldFast_Sequences_StreamingChecksum.holdfast_d6_Compose_ensures_1",
        ),
        module_name="HoldFast_Sequences_StreamingChecksum",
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
        }, {
            "name": "Summarize",
            "parameters": [["chunk", "Span"], ["weight", "u8"]],
            "result": "u8",
        }, {
            "name": "Advance",
            "parameters": [["state", "u8"], ["weight", "u8"], ["offset", "u8"]],
            "result": "u8",
        }, {
            "name": "Compose",
            "parameters": [["leftWeight", "u8"], ["leftOffset", "u8"], ["rightWeight", "u8"],
                           ["rightOffset", "u8"], ["weight", "u8"]],
            "result": "u8",
        }],
        "streaming checksum grew a represented history or changed its public signature",
    )
    driver = (TOOLS / "tests" / "fixtures" / "streaming_checksum.c").read_text(encoding="utf-8")
    result = sync_lowering.verify_lowered_c(lowered, driver)
    # Each seed sees 256 partitions with 1,024 nonempty chunks in total.
    # Repeating each partition with empties adds 2,048 + 256 prefixes per seed.
    ensure(result["stdout"] == "65536 partitions, 851968 prefixes\n1280 parallel prefixes\n",
           f"unexpected native partition report: {result}")
    for before, after, code in (
        ("Compose(a.weight, a.offset, b.weight, b.offset", "Compose(b.weight, b.offset, a.weight, a.offset", 2),
        ("chunk = parts[lo];", "chunk = parts[lo]; if (chunk.length) --chunk.length;", 2),
        ("Advance(seed, a.weight, a.offset)", "Advance(seed, a.weight, 0)", 4),
        # Drop the completion result while still joining, so the negative test stays race-free.
        ("thrd_join(worker, &right)", "thrd_join(worker, left == REDUCED ? NULL : &right)", 7),
        ("thrd_join(worker, &right)", "thrd_join(worker, left == SCANNED ? NULL : &right)", 8),
        ("? TAIL : WIDTH", "? TAIL - 1 : WIDTH", 9),
        ("Advance(start, b->tree[2].weight, b->tree[2].offset)", "Advance(start, b->tree[2].weight, 0)", 10),
    ):
        ensure(driver.count(before) == 1, f"lost scan mutation site: {before}")
        with raises(RuntimeError) as failure:
            sync_lowering.verify_lowered_c(lowered, driver.replace(before, after))
        ensure(f"C11 execution exited {code} at -O0:" in str(failure.exception), str(failure.exception))


def cases() -> list[Case]:
    return [
        Case("Rocq checksum partition, history, ordered reduction and prefix scan",
             _check_partition_theorem, lane="toolchain"),
        Case("streaming checksum history erasure and native prefix observations", _check_erasure_and_native_partitions,
             lane="toolchain"),
    ]
