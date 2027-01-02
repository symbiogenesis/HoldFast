# SPDX-License-Identifier: Apache-2.0
"""Check occupied FIFO relocation against the generated record-slot client."""

from dataclasses import replace
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    elaborate,
    graded_core_closure,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import HoldFastError

INDEPENDENT_CASES = True
ROOT = TOOLS.parent
JOBS = ROOT / "examples/memory/FifoJobs.hf"


def _proof() -> None:
    generated = graded_core_closure.fifo_jobs_gallina(ROOT)
    refs = [name for name in solver_ledger.math_exports(generated.decode()) if "_MoveJobs_ensures_" in name]
    ensure(len(refs) == 8, f"incomplete job transfer proof: {refs}")
    laws = (TOOLS / "rocq/owned_fifo.v").read_text(encoding="utf-8")
    join = (TOOLS / "rocq/fifo_job_transfer.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(laws)
    solver_ledger.check_kernel_profile(join)
    audit = ("runs_index", "runs_once", "vacant_queue", "enqueue", "dequeue", "drain_all",
             "live_reads", "staged_copy", "transfer")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("owned_fifo.v", laws.encode()), ("fifo_jobs.v", generated),
         ("fifo_job_transfer.v", join.encode())],
        audit_imports=("owned_fifo", "fifo_jobs", "fifo_job_transfer"),
        theorem_refs=([f"OwnedFifo.{name}" for name in audit] + [f"HoldFast_FifoJobs.{name}" for name in refs]
                      + ["FifoJobTransfer.generated_transfer"]),
        module_name="OwnedFifo",
    )
    ensure(not axioms, f"unexpected FIFO assumptions: {axioms}")


def _controls() -> None:
    source = JOBS.read_bytes()
    with parser.cached_build(ROOT) as compiled:
        for remove, reason in (
            (b" && Slots.Disjoint(wrap, second)", "Slots.Disjoint"),
            (b"LivePrefix(wrap, afterWrap) && ", "CopyRepresentation source has LivePrefix"),
            (b" && VacantRange(second, 0usize, Low)", "CopyRepresentation destination has VacantRange"),
            (b"    CopyRepresentation(wrap, ref second, afterWrap);", "CopyRepresentation from the current source"),
        ):
            ensure(source.count(remove) == 1, f"missing job control: {remove}")
            bad = source.replace(remove, b"")
            syntax = parser.parse_source(compiled, bad, surface=True)
            with raises(HoldFastError) as failed:
                elaborate.elaborate(bad, syntax)
            ensure(failed.exception.kind == "type" and reason in failed.exception.message, str(failed.exception))


def _native() -> None:
    source = JOBS.read_bytes()
    with parser.cached_build(ROOT) as compiled:
        unit = sync_lowering.lower_module(source, parser.parse_source(compiled, source, surface=True))
    receipts = cast("list[dict[str, object]]", unit.receipt["operation_receipts"])
    code = unit.c_source
    lines = code.splitlines()
    operations = (
        ("CopyRepresentation", "copy_representation", "copy_representation_preserves_vacant_and_establishes_rep_eq"),
        ("TransferType", "transfer_type", "transfer_type_moves_ownership_and_vacates_source"),
    )
    runs = (("tail", "first", "beforeWrap"), ("wrap", "second", "afterWrap"))
    expected = [(op, helper, law, *run) for op, helper, law in operations for run in runs]
    for receipt, (op, helper, law, src, dst, n) in zip(receipts, expected, strict=True):
        start, end = cast("list[int]", receipt["span"])
        symbol = f"holdfast_slots_Job_{helper}"
        line = cast("int", receipt["c_start_line"])
        call = f"TransferType<Job>(ref {src}" if op == "TransferType" else f"CopyRepresentation({src}"
        ensure(receipt["declaration"] == "MoveJobs" and receipt["holdfast_op"] == f"Slots.{op}"
               and receipt["c_symbol"] == symbol and receipt["rocq_theorem"] == f"RuntimeOwnership.{law}"
               and source[start:end] == f"{call}, ref {dst}, {n})".encode() and line == receipt["c_end_line"]
               and lines[line - 1].strip() == f"(void){symbol}({src}, {dst}, {n});",
               f"unexpected job transfer receipt: {receipt}")

    # Count both passes and retain the physical source and destination of each record.
    copy = "dst->rep_staging[i] = src->data[i];"
    transfer = "dst->data[dst->live_count + i] = dst->rep_staging[i];"
    prefix, marker, helpers = code.partition("struct holdfast_slots_Job {")
    ensure(bool(marker) and helpers.count(copy) == helpers.count(transfer) == 1, "missing job helpers")
    probes = "static unsigned long staged, committed, source_index[32], destination_index[32];\n"
    helpers = helpers.replace(copy, "{ source_index[staged++ % 32] = src->base + i; " + copy + " }")
    helpers = helpers.replace(transfer, "{ destination_index[committed++ % 32] = dst->base + dst->live_count + i; "
                              + transfer + " }")
    code = prefix + probes + marker + helpers
    driver = (TOOLS / "tests/fixtures/owned_fifo.c").read_text(encoding="utf-8")
    result = sync_lowering.verify_lowered_c(replace(unit, c_source=code), driver)
    ensure(result["stdout"] == "all FIFO job layouts through 32 slots\n", str(result["stdout"]))
    for site, wrong, symptom in (
        (copy, copy + " dst->rep_staging[i].Priority = 0;", "same(scratch[i], job(i))"),
        ("holdfast_slots_Job_transfer_type(wrap, second, afterWrap);",
         "holdfast_slots_Job_transfer_type(wrap, second, 0);", "committed == count"),
    ):
        ensure(helpers.count(site) == 1, f"missing job mutation: {site}")
        with raises(RuntimeError) as fault:
            broken = prefix + probes + marker + helpers.replace(site, wrong)
            sync_lowering.verify_lowered_c(replace(unit, c_source=broken), driver)
        ensure("C11 execution exited 1 at -O0" in str(fault.exception) and symptom in str(fault.exception),
               str(fault.exception))


def cases() -> list[Case]:
    return [
        Case("generic FIFO ownership, vacancy and Job transfer", _proof, lane="toolchain"),
        Case("missing wrap initialization, vacancy, separation and staging evidence", _controls, lane="toolchain"),
        Case("two-run job transfer with vacant gaps, donor reuse and mutations", _native, lane="toolchain"),
    ]
