# SPDX-License-Identifier: Apache-2.0
"""Replay bounded byte collections against the locked client and independent sequence models."""

import re
import shutil
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    assurance_presets,
    elaborate,
    elaborate_types,
    packages,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.ast import HoldFastError

INDEPENDENT_CASES = True
_ROOT = TOOLS.parent
_PACKAGES = _ROOT / "examples/math-packages"
_PROVIDER = Path("collections/v1/Bytes.hf")
_CLIENT = Path("containers/v1/Client.hf")
_OPERATIONS = {"VectorAt", "Append", "Pop", "Enqueue", "Front", "Dequeue", "Position",
               "Lookup", "Put", "Remove", "Contains", "Insert", "Erase"}


def _client() -> None:
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "containers.lock"
        packages.lock_package(_ROOT, _PACKAGES, "containers", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(
            _ROOT, _PACKAGES, lock, assurance_presets.parse_policy({"preset": "safe"}), replay=True,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"unaudited collection claims: {report.violations}")
        covered = {c.declaration for c in report.claims if c.establishing_outcome == "kernel-proof"}
        expected = (_OPERATIONS - {"Position"}) | {
            "Record", "Schedule", "Dispatch", "Register", "ReadSetting", "SaveSetting",
        }
        ensure(expected <= covered, f"missing claims: {expected - covered}")


def _refusals() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory) / "packages"
        lock = Path(directory) / "containers.lock"
        for name in ("collections", "containers"):
            shutil.copytree(_PACKAGES / name, workspace / name)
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
            ensure(error.kind == "type" and owner in error.message, str(error))

        reject("Collections.Bytes")
        provider.write_bytes(accepted)
        for declaration, site in ((b"SaveSetting", b"keys.Disjoint(values) && "),
                                  (b"Schedule", b"    requires head <= items.Length\n"),
                                  (b"Dispatch", b" && count <= items.Length")):
            prefix, marker, rest = customer.partition(b"public bool " + declaration)
            ensure(bool(marker) and site in rest.partition(b"{")[0], f"missing precondition: {site}")
            client.write_bytes(prefix + marker + rest.replace(site, b"", 1))
            reject("Containers.Client")


def _loan() -> str:
    source = (_PACKAGES / _PROVIDER).read_bytes() + b"""
private byte Observe(in byte saved, bool removed) ensures result == saved { return saved; }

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
    words = ("Require Import bounded_bytes.\nImport HoldFast_Collections_Bytes.\n"
             + elaborate_types._EXTENT_PRELUDE + elaborate_types._WORD_REPLAY_PRELUDE)
    fifo = (rocq / "bounded_fifo.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(fifo)
    audit = ("append_frame", "enqueue_transfer", "dequeue_transfer", "enqueue_order", "dequeue_order",
             "position_first", "map_replace", "set_reinsert", "insert_binding", "remove_pair",
             "map_set_membership", "full_refusal")
    snapshot, = [name for name in solver_ledger.math_exports(generated) if name.endswith("_Snapshot_ensures_0")]
    fifo_laws = ("contents_length", "contents_index", "slot_position", "live_slot_location", "enqueue_fifo",
                 "dequeue_fifo", "enqueue_slot", "dequeue_slot", "drain_fifo", "enqueue_drain")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("quotient_transfer.v", (rocq / "quotient_transfer.v").read_bytes()),
            ("proof_transfer_trial.v", (rocq / "proof_transfer_trial.v").read_bytes()),
            ("bounded_bytes.v", generated.encode()),
            ("bounded_collections.v", laws.encode()),
            ("bounded_words.v", words.encode()),
            ("bounded_fifo.v", fifo.encode()),
        ],
        audit_imports=("bounded_bytes", "bounded_collections", "bounded_fifo"),
        theorem_refs=([f"BoundedCollections.{name}" for name in audit]
                      + [f"BoundedFifo.{name}" for name in fifo_laws]
                      + [f"HoldFast_Collections_Bytes.{snapshot}"]),
        module_name="BoundedCollections",
    )
    ensure(not axioms, f"assumptions in bounded collection laws: {axioms}")


def _bounds(unit: sync_lowering.LoweredModule) -> None:
    source = unit.c_source
    runtime = source.rsplit("#endif /* HOLDFAST_SYNC_EXTRA_HELPERS_H */", 1)[-1]
    bodies = dict(re.findall(r"^static inline [\w ]+ (\w+)\([^;\n]*\) \{\n(.*?)^\}", runtime, re.MULTILINE | re.DOTALL))
    ensure(set(bodies) == _OPERATIONS, "unexpected collection operation")
    for name, body in bodies.items():
        locals_block = body.partition("    (void)backing;")[0].splitlines()
        ensure(len(locals_block) <= 4 and all(re.fullmatch(r"    unsigned (long|char) \w+;", local)
                                              for local in locals_block), f"unexpected scratch in {name}")
        calls = set(re.findall(r"\b(\w+)\s*\(", body))
        primitives = {"return", "if", "for", "holdfast_span_read", "holdfast_span_write", "holdfast_wrappingadd_usize"}
        if name in {"Contains", "Insert", "Erase", "Lookup", "Put", "Remove"}:
            primitives.add("Position")
            ensure(body.count("Position(") == 1, f"{name} lost the single key scan")
        ensure(calls <= primitives and "[" not in body, f"unbounded storage or unreviewed calls in {name}: {calls}")

    operations = cast("list[dict[str, object]]", unit.receipt["operation_receipts"])
    lines = source.splitlines()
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
    code = "static unsigned long reads, writes;\n" + unit.c_source
    for site, counter in (("return backing[s->cursor + idx];", "reads"), ("backing[s->cursor + idx] = val;", "writes")):
        ensure(code.count(site) == 1, f"missing span access: {site}")
        code = code.replace(site, f"++{counter}; {site}")
    return replace(unit, c_source=code)


def _native() -> None:
    source = (_PACKAGES / _PROVIDER).read_bytes()
    lowered = _lower(source)
    _bounds(lowered)
    unit = _instrumented(lowered)
    code = unit.c_source
    driver = (TOOLS / "tests/fixtures/bounded_collections.c").read_text(encoding="utf-8")
    result = sync_lowering.verify_lowered_c(unit, driver)
    ensure(result["stdout"] == "257 capacities, every ring head and every byte key\n", str(result["stdout"]))
    for site, wrong in (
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
        Case("all byte keys, all ring heads, exact access counts and four mutants", _native, lane="toolchain"),
    ]
