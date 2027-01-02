# SPDX-License-Identifier: Apache-2.0
"""Replay bounded byte collections against the locked client and independent sequence models."""

import re
import shutil
from dataclasses import replace
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import (
    assurance_presets,
    elaborate,
    graded_core_closure,
    packages,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import HoldFastError

INDEPENDENT_CASES = True
_ROOT = TOOLS.parent
_PROVIDER = Path("bounded-collections/Bytes.hf")
_CLIENT = Path("containers/Client.hf")
_SLOTS = _ROOT / "examples/memory/CollectionSlots.hf"
_OPERATIONS = {"VectorAt", "Append", "Pop", "Enqueue", "Front", "Dequeue", "MoveFifo", "Position",
               "Lookup", "Put", "Remove", "Contains", "Insert", "Erase", "Increment"}


def _client() -> None:
    with temporary_directory() as directory:
        lock = directory / "containers.lock"
        packages.lock_package(_ROOT, _ROOT, "containers", "v1", lock)
        packages.build_package(_ROOT, _ROOT, lock, directory / "containers.json")
        report = assurance_presets.evaluate_package_assurance(
            _ROOT, _ROOT, lock, assurance_presets.parse_policy({"preset": "safe"}), replay=True,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"unaudited collection claims: {report.violations}")
        covered = {(c.module, c.declaration) for c in report.claims if c.establishing_outcome == "kernel-proof"}
        clients = {"Record", "Schedule", "Dispatch", "Register", "ReadSetting", "SaveSetting", "CountRead"}
        for module, names in (("Collections.Bytes", _OPERATIONS - {"Position"}),
                              ("Collections.Deque", {"PushFront", "Back", "PopBack"}),
                              ("Collections.HashMap", {"Clear", "Lookup", "Put", "Remove"}),
                              ("Collections.PriorityQueue", {"Enqueue", "PeekMin", "DequeueMin"}),
                              ("Containers.Client", clients),
                              ("Containers.Jobs", {"RetryFirst", "NextJob"}),
                              ("Containers.Routes", {"ReadRoute"})):
            missing = {name for name in names if (module, name) not in covered}
            ensure(not missing, f"missing {module} claims: {missing}")


def _refusals() -> None:
    with temporary_directory() as directory:
        workspace = directory / "packages"
        lock = directory / "containers.lock"
        shutil.copytree(_ROOT / "stdlib/collections/bounded-collections", workspace / "bounded-collections")
        shutil.copytree(_ROOT / "stdlib/core/uint32-codec", workspace / "uint32-codec")
        shutil.copytree(_ROOT / "examples/library-clients/containers", workspace / "containers")
        provider, client = workspace / _PROVIDER, workspace / _CLIENT
        accepted = provider.read_bytes()
        customer = client.read_bytes()
        packages.lock_package(_ROOT, workspace, "containers", "v1", lock)
        provider.write_bytes(accepted.replace(b"index < count", b"index <= count", 1))
        with raises(ValueError) as stale:
            packages.checked_modules(_ROOT, workspace, lock)
        ensure("stale package lock" in str(stale.exception), str(stale.exception))

        def reject(owner: str) -> None:
            packages.lock_package(_ROOT, workspace, "containers", "v1", lock)
            with raises(HoldFastError) as failed:
                packages.checked_modules(_ROOT, workspace, lock, linked_proofs=True)
            error = failed.exception
            ensure(error.kind == "type" and owner in error.message, f"line {error.line}: {error}")

        reject("Collections.Bytes")
        store = b"items[count] = value;"
        ensure(accepted.count(store) == 1, "missing append store")
        for replacement in (b"", b"items[count] = 0u8;",
                            b"items[count] = value; if (0usize < count) { items[0usize] = value; }"):
            provider.write_bytes(accepted.replace(store, replacement))
            reject("Collections.Bytes")
        frame = (b"    ensures items == (if (old(count) < old(items).Length) old(items).Write(old(count), value)\n"
                 b"else old(items))\n")
        ensure(accepted.count(frame) == 1, "missing append frame")
        provider.write_bytes(accepted.replace(frame, b""))
        reject("Containers.Client")
        for site, bad in ((b"if (current < 255u8)", b"if (current <= 255u8)"),
                          (b"return CountOverflow;", b"return TableFull;")):
            ensure(accepted.count(site) == 1, f"missing counter mutation: {site}")
            provider.write_bytes(accepted.replace(site, bad))
            reject("Collections.Bytes")
        provider.write_bytes(accepted)
        wire = workspace / "uint32-codec/UInt32Codec.hf"
        codec = wire.read_bytes()
        for site, bad in ((b"let lo = u32.From(bytes[0usize])", b"let lo = u32.From(bytes[1usize])"),
                          (b"dst[2usize] = ", b"dst[1usize] = ")):
            ensure(codec.count(site) == 1, f"missing wire mutation: {site}")
            wire.write_bytes(codec.replace(site, bad))
            reject("Core.UInt32Codec")
        wire.write_bytes(codec)
        table = workspace / "bounded-collections/HashMap.hf"
        original = table.read_bytes()
        for span in (b"src", b"dst"):
            site = span + b".Slice(offset, 4usize)"
            ensure(original.count(site) == 1, f"missing word slice: {site}")
            table.write_bytes(original.replace(site, span + b".Slice(offset, 3usize)"))
            reject("Collections.HashMap")
        table.write_bytes(original)
        client.write_bytes(customer.replace(b"keys.Disjoint(counters) && ", b""))
        reject("Containers.Client")
        for declaration, site in ((b"SaveSetting", b"keys.Disjoint(values) && "),
                                  (b"Schedule", b"    requires head <= items.Length\n"),
                                  (b"Dispatch", b" && count <= items.Length")):
            prefix, marker, rest = customer.partition(b"public bool " + declaration)
            ensure(bool(marker) and site in rest.partition(b"{")[0], f"missing precondition: {site}")
            client.write_bytes(prefix + marker + rest.replace(site, b"", 1))
            reject("Containers.Client")
        client.write_bytes(customer)
        jobs = client.with_name("Jobs.hf")
        original = jobs.read_bytes()
        for clause in (b"    requires head <= items.Length\n", b" && priorities.Length == jobs.Length"):
            ensure(original.count(clause) == 1, f"missing job precondition: {clause}")
            jobs.write_bytes(original.replace(clause, b""))
            reject("Containers.Jobs")


def _loan() -> str:
    source = (_ROOT / "stdlib/collections" / _PROVIDER).read_bytes() + b"""
private byte Observe(in byte saved, bool removed) ensures result == saved { return saved; }

public byte SnapshotFifo(ref Span<byte> src, ref usize h, ref usize n,
    ref Span<byte> dst, ref usize head, ref usize count)
    requires src.CanRead && src.CanWrite && dst.CanRead && dst.CanWrite
    requires src.Disjoint(dst)
    requires h < src.Length && 0usize < n && n <= src.Length && n <= dst.Length
    requires count == 0usize
{
    let saved = src[h];
    return Observe(in saved, MoveFifo(ref src, ref h, ref n, ref dst, ref head, ref count));
}

public byte Snapshot(ref Span<byte> keys, ref usize count, byte key)
    requires keys.CanRead && keys.CanWrite && 0usize < count && count <= keys.Length
    ensures result == old(keys)[0usize]
{
    let first = keys[0usize];
    return Observe(in first,
        Erase(ref keys, ref count, key));
}
"""
    conflict = source.replace(b"    let first = keys[0usize];\n", b"").replace(b"in first,", b"in keys[0usize],")
    with parser.cached_build(_ROOT) as compiled:
        checked = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
        borrowed = source.replace(b"    let saved = src[h];\n", b"").replace(b"in saved,", b"in src[h],")
        with raises(HoldFastError) as moved:
            elaborate.elaborate(borrowed, parser.parse_source(compiled, borrowed, surface=True))
        ensure("competing-loans" in moved.exception.message and "live shared loan" in moved.exception.message,
               f"FIFO relocation missed the live source loan: {moved.exception}")
        with raises(HoldFastError) as failed:
            elaborate.elaborate(conflict, parser.parse_source(compiled, conflict, surface=True))
        error = failed.exception
        lines = conflict.splitlines()
        ensure(error.line == len(lines) - 1 and error.column == lines[-2].index(b"ref keys") + 1
               and "competing-loans" in error.message and "live shared loan" in error.message,
               f"conflict {error.line}:{error.column} {error.message}")
    return checked.gallina


def _model() -> None:
    generated = _loan()
    ensure(not solver_ledger.ledger(generated), "collection proof accepted solver trust")
    rocq = TOOLS / "rocq"
    laws = (rocq / "bounded_collections.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(laws)
    fifo = (rocq / "bounded_fifo.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(fifo)
    slots = (rocq / "bounded_collection_slots.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(slots)
    audit = ("append_frame", "enqueue_transfer", "dequeue_transfer", "enqueue_order", "dequeue_order",
             "position_first", "map_replace", "set_reinsert", "insert_binding", "remove_pair",
             "map_set_membership", "full_refusal")
    snapshot, = [name for name in solver_ledger.math_exports(generated) if name.endswith("_Snapshot_ensures_0")]
    fifo_laws = ("contents_length", "contents_index", "slot_position", "live_slot_location", "enqueue_fifo",
                 "dequeue_fifo", "enqueue_slot", "dequeue_slot", "drain_fifo", "enqueue_drain",
                 "move_fifo_byte", "move_fifo", "move_read_order", "move_fifo_reads")
    slot_laws = ("physical_byte", "iteration_step", "walk_prefix", "relocate_backing",
                 "generated_transfer", "prefix_byte", "paired_walk")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("quotient_transfer.v", (rocq / "quotient_transfer.v").read_bytes()),
            ("proof_transfer_trial.v", (rocq / "proof_transfer_trial.v").read_bytes()),
            ("bounded_bytes.v", generated.encode()),
            ("bounded_collections.v", laws.encode()),
            ("bounded_words.v", graded_core_closure.bounded_words_gallina()),
            ("owned_fifo.v", (rocq / "owned_fifo.v").read_bytes()),
            ("bounded_fifo.v", fifo.encode()),
            ("runtime_ownership.v", (rocq / "runtime_ownership.v").read_bytes()),
            ("bounded_collection_slots.v", slots.encode()),
        ],
        audit_imports=("bounded_bytes", "bounded_collections", "bounded_fifo", "bounded_collection_slots"),
        theorem_refs=([f"BoundedCollections.{name}" for name in audit]
                      + [f"BoundedFifo.{name}" for name in fifo_laws]
                      + [f"CollectionSlots.{name}" for name in slot_laws]
                      + [f"HoldFast_Collections_Bytes.{snapshot}"]),
        module_name="BoundedCollections",
    )
    ensure(not axioms, f"assumptions in bounded collection laws: {axioms}")


def _bounds(unit: sync_lowering.LoweredModule) -> None:
    source = unit.c_source
    runtime = source.rsplit("#endif /* HOLDFAST_SYNC_EXTRA_HELPERS_H */", 1)[-1]
    bodies = dict(re.findall(r"^static inline [\w ]+ (\w+)\([^;\n]*\) \{\n(.*?)^\}", runtime, re.MULTILINE | re.DOTALL))
    ensure(set(bodies) == _OPERATIONS | {"CopyFifoRun"}, "unexpected collection operation")
    for name, body in bodies.items():
        if name in {"MoveFifo", "CopyFifoRun"}:
            ensure("[" not in body and "for (" not in body and "while (" not in body
                   and body.count("holdfast_span_copy_prefix(") == 1
                   and body.count("CopyFifoRun(") == (2 if name == "MoveFifo" else 0),
                   f"expected one contiguous and two wrapped copy sites: {body}")
            continue
        locals_block = body.partition("    (void)backing;")[0].splitlines()
        ensure(len(locals_block) <= 4 and all(re.fullmatch(r"    unsigned (long|char) \w+;", local)
                                              for local in locals_block), f"unexpected scratch in {name}")
        calls = set(re.findall(r"\b(\w+)\s*\(", body))
        primitives = {"return", "if", "for", "holdfast_span_read", "holdfast_span_write", "holdfast_wrappingadd_usize"}
        if name in {"Contains", "Insert", "Erase", "Lookup", "Put", "Remove", "Increment"}:
            primitives.add("Position")
            ensure(body.count("Position(") == 1, f"{name} lost the single key scan")
        ensure(calls <= primitives and "[" not in body, f"unbounded storage or unreviewed calls in {name}: {calls}")

    operations = cast("list[dict[str, object]]", unit.receipt["operation_receipts"])
    lines = source.splitlines()
    loop, = [row for row in operations if row["holdfast_op"] == "IBoundedIterable.Step"]
    start, end = cast("int", loop["c_start_line"]), cast("int", loop["c_end_line"])
    ensure(loop["declaration"] == "Position" and loop["c_symbol"] == "for"
           and loop["rocq_theorem"] == "RuntimeOwnership.bounded_iter_step_laws"
           and any("for (i =" in line for line in lines[start - 1:end]), f"wrong scan receipt: {loop}")
    provider = (_ROOT / "stdlib/collections" / _PROVIDER).read_bytes()
    for site in unit.source_map:
        left, right = cast("list[int]", site["source_span"])
        if provider[left:right].strip() == b"return i;":
            ensure(site["c_start_line"] == site["c_end_line"]
                   and lines[cast("int", site["c_start_line"]) - 1].strip() == "return i;",
                   f"range or branch evaluation shifted the nested return: {site}")
            break
    else:
        raise AssertionError("missing successful key lookup")
    first = len(lines) - len(runtime.splitlines()) + 1
    for symbol in ("holdfast_span_read", "holdfast_span_write"):
        entries = [entry for entry in operations if entry["c_symbol"] == symbol]
        actual = {i for i, line in enumerate(runtime.splitlines(), first) if symbol + "(backing," in line}
        covered: set[int] = set()
        for entry in entries:
            start, end = cast("int", entry["c_start_line"]), cast("int", entry["c_end_line"])
            sites = {line for line in actual if start <= line <= end}
            ensure(len(sites) == 1 and sites.isdisjoint(covered) and entry["rocq_theorem"] == "PacketSpanLayout.represented_backing_byte",
                   f"incorrect span operation receipt: {entry}")
            covered.update(sites)
        ensure(bool(covered) and covered == actual, f"unmapped {symbol} call")


def _lower(source: bytes) -> sync_lowering.LoweredModule:
    with parser.cached_build(_ROOT) as compiled:
        return sync_lowering.lower_module(source, parser.parse_source(compiled, source, surface=True))


def _instrumented(unit: sync_lowering.LoweredModule) -> sync_lowering.LoweredModule:
    code = "static unsigned long reads, writes, copied, ranges, copy_from[256], copy_to[256];\n" + unit.c_source
    copy = "backing[dst->cursor + i] = backing[src->cursor + i];"
    ensure(code.count(copy) == 1, "missing copy helper")
    code = code.replace(copy, """if (i == 0) ++ranges;
        backing[copy_to[copied % 256] = dst->cursor + i] = backing[copy_from[copied % 256] = src->cursor + i];
        ++copied;""")
    for site, counter in (("return backing[s->cursor + idx];", "reads"), ("backing[s->cursor + idx] = val;", "writes")):
        ensure(code.count(site) == 1, f"missing span access: {site}")
        code = code.replace(site, f"++{counter}; {site}")
    return replace(unit, c_source=code)


def _backing() -> None:
    source = _SLOTS.read_bytes()
    conflict = source.replace(b"    let saved = src[0usize];\n", b"").replace(b"in saved,", b"in src[0usize],")
    with parser.cached_build(_ROOT) as compiled:
        checked = elaborate.elaborate(source, parser.parse_source(compiled, source, surface=True))
        with raises(HoldFastError) as failed:
            elaborate.elaborate(conflict, parser.parse_source(compiled, conflict, surface=True))
    lines = conflict.splitlines()
    error = failed.exception
    ensure(error.line == len(lines) - 1 and error.column == lines[-2].index(b"ref src") + 1
           and "competing-loans" in error.message and "live shared loan" in error.message,
           f"wrong backing conflict {error.line}:{error.column} {error.message}")
    refs = [name for name in solver_ledger.math_exports(checked.gallina) if "_ensures_" in name]
    ensure(len(refs) == 7 and not solver_ledger.ledger(checked.gallina), f"incomplete relocation proof: {refs}")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("collection_slots.v", checked.gallina.encode())],
        audit_imports=("collection_slots",),
        theorem_refs=[f"HoldFast_CollectionSlots.{name}" for name in refs],
        module_name="CollectionSlots",
    )
    ensure(not axioms, f"assumptions in byte relocation proof: {axioms}")


def _backing_receipts(unit: sync_lowering.LoweredModule) -> None:
    expected = (
        ("MoveBacking", b"CopyRepresentation(", "Slots.CopyRepresentation",
         "copy_representation", "copy_representation_preserves_vacant_and_establishes_rep_eq"),
        ("MoveBacking", b"TransferType<byte>(", "Slots.TransferType",
         "transfer_type", "transfer_type_moves_ownership_and_vacates_source"),
        ("SaveAndMove", b"src[0usize]", "Slots.Read", "read", "slots_read_live_prefix"),
    )
    rows = cast("list[dict[str, object]]", unit.receipt["operation_receipts"])
    lines = unit.c_source.splitlines()
    source = _SLOTS.read_bytes()
    for (owner, authored, op, helper, law), row in zip(expected, rows, strict=True):
        start, end = cast("list[int]", row["span"])
        first, last = cast("int", row["c_start_line"]), cast("int", row["c_end_line"])
        symbol = f"holdfast_slots_u8_{helper}"
        ensure(row["declaration"] == owner and source[start:end].startswith(authored) and row["holdfast_op"] == op
               and row["c_symbol"] == symbol and symbol + "(" in "\n".join(lines[first - 1:last])
               and row["rocq_theorem"] == f"RuntimeOwnership.{law}", f"wrong byte backing receipt: {row}")


def _native() -> None:
    source = (_ROOT / "stdlib/collections" / _PROVIDER).read_bytes()
    lowered = _lower(source)
    _bounds(lowered)
    unit = _instrumented(lowered)
    code = unit.c_source
    slots = _lower(_SLOTS.read_bytes())
    _backing_receipts(slots)
    rows = cast("list[dict[str, object]]", slots.receipt["operation_receipts"])
    for field in ("holdfast_op", "c_symbol", "rocq_theorem", "span"):
        changed = [{**rows[0], field: rows[1][field]}, *rows[1:]]
        with raises(AssertionError, msg=f"mismatched {field} accepted"):
            _backing_receipts(replace(slots, receipt={**slots.receipt, "operation_receipts": changed}))
    driver = slots.c_source + "\n" + (TOOLS / "tests/fixtures/bounded_collections.c").read_text(encoding="utf-8")
    result = sync_lowering.verify_lowered_c(unit, driver)
    ensure(result["stdout"] == "257 capacities, every ring head and every byte key\n", str(result["stdout"]))
    read = "copy_from[copied % 256] = src->cursor + i"
    ensure(code.count(read) == 1, "missing source index probe")
    with raises(RuntimeError) as shifted:
        sync_lowering.verify_lowered_c(replace(unit, c_source=code.replace(read, read + " + 1UL")), driver)
    ensure("copy_from[i] ==" in str(shifted.exception), f"missed displaced range: {shifted.exception}")
    for site, wrong, symptom in (
        ("holdfast_slots_u8_transfer_type(src, dst, extent);",
         "holdfast_slots_u8_transfer_type(src, dst, extent + !!extent);", "src.live_count == 0"),
        ("dst->rep_staging[i] = src->data[i];", "dst->rep_staging[i] = src->data[0];", "memcmp(saved, to, cap)"),
    ):
        prefix, separator, suffix = driver.rpartition(site)
        ensure(bool(separator), f"missing relocation mutation: {site}")
        with raises(RuntimeError) as fault:
            sync_lowering.verify_lowered_c(unit, prefix + wrong + suffix)
        ensure("C11 execution exited 1 at -O0" in str(fault.exception) and symptom in str(fault.exception),
               str(fault.exception))
    for site, wrong in (
        ("return HF_TAG_CountUpdate_CountOverflow;", "return HF_TAG_CountUpdate_TableFull;"),
        ("holdfast_span_write(backing, values, (*count), (unsigned char)(1U));",
         "holdfast_span_write(backing, values, (*count), (unsigned char)(0U));"),
        ("holdfast_span_write(backing, items, start, value);", "holdfast_span_write(backing, items, head, value);"),
        ("holdfast_span_write(backing, values, pos, lastValue);", "holdfast_span_write(backing, values, pos, lastKey); (void)lastValue;"),
        ("holdfast_span_write(backing, values, pos, value);", "holdfast_span_write(backing, values, pos, *prior);"),
    ):
        ensure(code.count(site) == 1, f"missing mutation: {site}")
        with raises(RuntimeError) as fault:
            sync_lowering.verify_lowered_c(replace(unit, c_source=code.replace(site, wrong)), driver)
        ensure("C11 execution exited 1 at -O0" in str(fault.exception), str(fault.exception))

    # This edit preserves the access count and every outcome at capacity four.
    site = b"items[start] = value;"
    ensure(source.count(site) == 1, "missing wrapped tail")
    wrong_source = source.replace(site, b"items[start] = if (count == 4usize) 255u8 else value;")
    wrong_unit = _instrumented(_lower(wrong_source))
    with raises(RuntimeError) as fault:
        sync_lowering.verify_lowered_c(wrong_unit, driver)
    message = str(fault.exception)
    ensure("C11 execution exited 1 at -O0" in message and "v == (byte)i" in message
           and "FIFO capacity 5, start 0" in message, message)


def cases() -> list[Case]:
    return [
        Case("bounded byte collections through a locked importing client", _client, lane="toolchain"),
        Case("stale provider and lost capacity or separation facts", _refusals, lane="toolchain"),
        Case("post-state models, ring transfer and live element conflict", _model, lane="toolchain"),
        Case("byte backing transfer, copied element and live loan refusal", _backing, lane="toolchain"),
        Case("all byte keys and ring heads, relocation, exact access counts and nine mutants", _native, lane="toolchain"),
    ]
