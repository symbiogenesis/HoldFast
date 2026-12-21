# SPDX-License-Identifier: Apache-2.0
"""Check [receiver phases](../../docs/language/loan-analysis.md#two-phase-receiver-trial) across both transfer exits."""

import re
from pathlib import Path
from typing import cast

from toolchain import (
    HoldFastError,
    elaborate,
    loans,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

THEOREMS = (
    "snapshot_matches_direct", "before_activation", "after_activation", "computed_receiver",
    "computed_then_read", "unselected_loan_survives",
)


def _proof(gallina: str) -> str:
    def symbol(name: str) -> str:
        match, = re.finditer(rf"^Definition (holdfast_d\d+_{name}) :", gallina, re.MULTILINE)
        return str(match[1])

    direct, snapshot, deliver, computed, later, disjoint = map(
        symbol, ("Direct", "Snapshot", "Deliver", "Computed", "ComputedAfterWrite", "Disjoint"),
    )
    return rf"""
Import HoldFast_ReceiverTransfer.
Local Definition octet (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition add8 := holdfast_int_wrap_add 0.
Local Definition mk := {symbol("Buffer_ctor")}.
Local Definition count := {symbol("Buffer_Count")}.
Local Definition payload := {symbol("Buffer_Data")}.
Local Definition audit := {symbol("Buffer_Audit")}.
Local Definition pass := @holdfast_Result_Ok (holdfast_int 0) bool.
Local Definition stop := @holdfast_Result_Err (holdfast_int 0) bool.

Theorem snapshot_matches_direct : forall b,
  {direct} b = {snapshot} b /\
  {direct}_post_buf b = {snapshot}_post_buf b /\
  {direct} b = add8 (payload b) (count b) /\
  {direct}_post_buf b = mk (add8 (count b) (octet 1)) (add8 (payload b) (count b)) (audit b).
Proof. intros. repeat split; reflexivity. Qed.

Theorem before_activation : forall b item log fault,
  {deliver} b item log (stop fault) = stop fault /\
  {deliver}_post_buf b item log (stop fault) = b /\
  {deliver}_post_log b item log (stop fault) = add8 log (octet 1).
Proof. intros. repeat split; reflexivity. Qed.

Theorem after_activation : forall b item log step,
  let increment := add8 ({symbol("Ticket_Tag")} item) step in
  let value := add8 (add8 (payload b) (octet 2)) (count b) in
  {deliver} b item log (pass step) = pass value /\
  {deliver}_post_buf b item log (pass step) = mk (add8 (count b) increment) value (audit b) /\
  {deliver}_post_log b item log (pass step) = add8 log (octet 1).
Proof. intros. repeat split; reflexivity. Qed.

Theorem computed_receiver : forall serial b,
  {computed} serial b = add8 (add8 serial (octet 1)) (count b) /\
  {computed}_post_serial serial b = add8 serial (octet 1).
Proof. intros. repeat split; reflexivity. Qed.

Theorem computed_then_read : forall serial,
  let next := add8 serial (octet 1) in
  {later} serial = add8 next next /\ {later}_post_serial serial = next.
Proof. intros. repeat split; reflexivity. Qed.

Theorem unselected_loan_survives : forall b,
  {disjoint} b = audit b /\
  {disjoint}_post_buf b =
    mk (add8 (count b) (audit b)) (add8 (payload b) (audit b)) (audit b).
Proof. intros. repeat split; reflexivity. Qed.
"""


DRIVER = """
int main(void) {
    unsigned int x, y, mode;
    for (x = 0; x < 256; ++x) {
        for (y = 0; y < 256; ++y) {
            unsigned char audit = (unsigned char)(x ^ y), serial = (unsigned char)y;
            struct holdfast_Buffer direct = {x, y, audit}, snap = direct, named = direct;
            unsigned char first = Direct(&direct);
            unsigned char second = Snapshot(&snap);
            if (first != (unsigned char)(x + y) || second != first ||
                direct.Count != (unsigned char)(x + 1) || direct.Data != first ||
                snap.Count != direct.Count || snap.Data != first ||
                snap.Audit != audit || direct.Audit != audit) return 1;
            if (Computed(&serial, &named) != (unsigned char)(y + 1 + x) ||
                serial != (unsigned char)(y + 1)) return 2;
            if (ComputedAfterWrite(&serial) != (unsigned char)(2 * (y + 2)) ||
                serial != (unsigned char)(y + 2)) return 3;
            if (Disjoint(&named) != audit || named.Audit != audit ||
                named.Count != (unsigned char)(x + audit) ||
                named.Data != (unsigned char)(y + audit)) return 4;
            for (mode = 0; mode < 3; ++mode) {
                struct holdfast_Buffer buf = {x, y, audit};
                struct holdfast_Ticket item = {y};
                struct holdfast_result_u8__bool choice = {mode == 2, mode == 1, x}, out = {0};
                unsigned char log = audit;
                unsigned char count = (unsigned char)(mode == 2 ? x + y + x : x);
                unsigned char data = (unsigned char)(mode == 2 ? y + 2 + x : y);
                Deliver(&out, &buf, &item, &log, &choice);
                if (out.is_ok != (mode == 2) || out.err != (mode == 1) ||
                    out.ok != (mode == 2 ? data : 0) || log != (unsigned char)(audit + 1) ||
                    buf.Count != count || buf.Data != data || buf.Audit != audit) return 5;
                if (Direct(&buf) != (unsigned char)(count + data) ||
                    buf.Count != (unsigned char)(count + 1) || buf.Audit != audit) return 6;
            }
        }
    }
    return 0;
}
"""


def _trace(fn: loans.LoweredFunction, path: loans.PathReport) -> list[str]:
    nodes = {node.name: node.event for node in fn.graph.nodes}
    if path.issues or path.retained_loans or path.returned_loans or path.suspended or path.open_invariants:
        raise ValueError(f"unfinished receiver exit: {fn.name}/{path.outcome}")
    if path.moved_owners != (("item",) if fn.name == "Deliver" else ()):
        raise ValueError(f"incorrect ownership after {fn.name}/{path.outcome}")
    trace: list[str] = []
    reservations: dict[str, loans.Place] = {}
    active: set[str] = set()
    for node in path.nodes:
        event = nodes[node]
        if isinstance(event, loans.Reserve):
            reservations[event.loan.name] = event.loan.place
            trace.append("reserve")
        elif isinstance(event, loans.Activate):
            if event.name not in reservations or event.name in active:
                raise ValueError("receiver activation without a fresh reservation")
            active.add(event.name)
            trace.append("activate")
        elif isinstance(event, loans.Borrow) and event.loan.mode == "shared":
            trace.append("share")
        elif isinstance(event, loans.Access) and event.kind in {"write", "move"}:
            if event.via is not None and event.via in reservations:
                if event.kind != "write" or event.via not in active or event.place != reservations[event.via]:
                    raise ValueError("receiver write outside the activated footprint")
                trace.append("update")
            else:
                trace.append(f"{event.kind} {event.place.owner}")
        for restored in path.restorations:
            if restored.node == node and restored.loan in reservations:
                if restored.loan not in active or reservations[restored.loan] != restored.place:
                    raise ValueError("wrong restoration")
                active.remove(restored.loan)
                trace.append("restore")
    if active:
        raise ValueError("missing receiver restoration")
    if fn.name == "Deliver":
        if sum(r.parent == "log" for r in path.restorations) != 1:
            raise ValueError("missing log restoration")
        if path.outcome == "Err":
            trace.append("cancel")
    return trace


def _paths(reports: list[tuple[loans.LoweredFunction, loans.Report]]) -> dict[str, list[str]]:
    update = ["activate", "update", "restore"]
    transfer = ["reserve", "move item", "write log"]
    expected = {
        "Direct/return": ["reserve", "share", *update],
        "Snapshot/return": ["share", "reserve", *update],
        "Deliver/Err": [*transfer, "cancel"],
        "Deliver/Ok": [*transfer, "share", *update],
        "Computed/return": ["write serial", "reserve", "share", *update],
        "ComputedAfterWrite/return": ["write serial", "reserve", *update],
        "Disjoint/return": [
            "share", "reserve", "reserve", "activate", "activate", "update", "restore", "update", "restore",
        ],
    }
    selected = {key.split("/")[0] for key in expected}
    actual: dict[str, list[str]] = {}
    for fn, report in reports:
        if fn.name not in selected:
            continue
        for path in report.paths:
            key = f"{fn.name}/{path.outcome}"
            if key in actual:
                raise ValueError(f"duplicate receiver path: {key}")
            actual[key] = _trace(fn, path)
    if actual != expected:
        raise ValueError(f"unexpected receiver phases: {actual!r}")
    return actual


def check_calls(source: bytes, lowered: sync_lowering.LoweredModule) -> None:
    """Match every call to its own expression, resolved target and ordered C interval."""
    receipt = lowered.receipt
    if (receipt["source_sha256"] != sha256_bytes(source)
            or receipt["lowered_c_sha256"] != sha256_bytes(lowered.c_source.encode())
            or receipt["source_map_sha256"] != sha256_bytes(canonical_bytes(lowered.source_map))):
        raise ValueError("stale receiver lowering")
    expressions = {
        "Direct": ("buf.ReadCount()", "buf.Update(buf.ReadCount())"),
        "Snapshot": ("buf.ReadCount()", "buf.Update(old)"),
        "Deliver": ("buf.ReadCount()", "buf.Deposit(Redeem(move item, ref log, choice)?, 2u8, buf.ReadCount())"),
        "Computed": ("other.ReadCount()", "Create(ref serial).Update(other.ReadCount())"),
        "ComputedAfterWrite": ("Create(ref serial).Update(serial)",),
        "Disjoint": ("buf.Raise(in witness)",),
    }
    calls = cast("list[dict[str, object]]", receipt["two_phase_calls"])
    lines = lowered.c_source.splitlines()
    expected = {
        (name, text): source.index(text.encode(), source.index(f" {name}(".encode()))
        for name, group in expressions.items() for text in group
    }
    for call in calls:
        caller = str(call["caller"])
        left, right = cast("list[int]", call["span"])
        text = source[left:right].decode()
        if expected.pop((caller, text), None) != left:
            raise ValueError("unexpected receiver expression")
        receiver, invocation = text.split(".", 1)
        method = invocation.split("(")[0]
        target = "hf_method_Buffer__Raise" if method == "Raise" else "hf_impl_Buffer__Operations__" + method
        start, end = cast("int", call["c_start_line"]), cast("int", call["c_end_line"])
        mapped = sync_lowering.lookup_source_for_c_line(lowered.source_map, start)
        if (mapped is None or mapped.get("source_span") != call["span"] or mapped["declaration"] != caller
                or mapped["c_start_line"] != start
                or mapped["rule_family"] != "two_phase_receiver" or mapped["c_end_line"] != end
                or call["receiver_expr"] != receiver or call["method"] != method or call["callee"] != target
                or call["mode"] != ("in" if method == "ReadCount" else "ref")
                or call["field_path"] != (["Count", "Data"] if method == "Raise" else [])):
            raise ValueError("misbound receiver call")
        body = "\n".join(lines[start - 1:end])
        if not 1 <= start <= end <= len(lines) or body.count(target + "(") != 1 or target + "(" not in lines[end - 1]:
            raise ValueError("receiver activation mismatch")
        if method == "ReadCount":
            temp = "_hf_recv_0" if caller == "Snapshot" else "_hf_recv_1"
            if body.count(f"{temp} = {receiver};") != 1 or f"{target}({temp})" not in lines[end - 1]:
                raise ValueError(f"invalid shared receiver for {caller}")
            continue
        receiver_temp = "_hf_recv_1" if caller == "Snapshot" else "_hf_recv_0"
        reserve = receiver_temp + " = " + ("&hf_tmp_" if caller.startswith("Computed") else "buf;")
        sequence = [reserve]
        if caller.startswith("Computed"):
            sequence.insert(0, "Create(")
        if caller == "Deliver":
            sequence.extend(("Redeem(", "if (!", "out->is_ok = 0;", "return;", ".ok;"))
        if caller in {"Direct", "Computed", "Deliver"}:
            sequence.append("hf_impl_Buffer__Operations__ReadCount(")
        if caller == "Snapshot":
            sequence.append("= old;")
        if caller == "ComputedAfterWrite":
            sequence.append("= (*serial);")
        sequence.append(target + "(" + receiver_temp + ",")
        offsets = [body.find(token) for token in sequence]
        if offsets != sorted(offsets) or any(body.count(token) != 1 for token in sequence):
            raise ValueError(f"invalid C receiver order for {caller}")
    if expected:
        raise ValueError("missing receiver calls")


def _negative(compiled: parser.Build, source: bytes) -> list[dict[str, object]]:
    declarations = (
        b"private byte Consume(owned Buffer b) { return b.Count; }\n"
        b"private byte Explicit(ref Buffer b, byte x) { return b.Update(x); }\n"
    )
    common = source.replace(b"public byte Direct", declarations + b"public byte Direct")
    original = b"return buf.Update(buf.ReadCount());"
    cases = (
        ("mutation", b"move item, ref log", b"move item, ref buf.Audit", b"ref buf.Audit", "conflicting-receiver-reservation"),
        ("reuse", b"return Ok(buf.Data);", b"return Ok(item.Tag);", b"item.Tag", "use-after-owner-move"),
        ("move", original, b"return buf.Update(Consume(move buf));", b"move buf", "cannot move borrowed"),
        ("reserved-move", original,
         b"var local = Buffer(1u8, 2u8, 3u8); return local.Update(Consume(move local));",
         b"move local", "conflicting-receiver-reservation"),
        ("captured", b"in buf.Audit;", b"in buf.Count;", b"buf.Raise", "competing-loans"),
        ("live", original, b"let in byte hold = in buf.Count; let step = buf.Update(1u8); return hold;",
         b"buf.Update", "competing-loans"),
        ("explicit-read", original, b"return Explicit(ref buf, buf.ReadCount());", b"buf.ReadCount", "competing-loans"),
        ("explicit-field", original, b"return Explicit(ref buf, buf.Count);", b"buf.Count", "suspended-parent"),
    )
    controls: list[dict[str, object]] = []
    for name, old, new, site, expected in cases:
        invalid = common.replace(old, new)
        start = invalid.index(site, invalid.index(new))
        location = (invalid.count(b"\n", 0, start) + 1, start - invalid.rfind(b"\n", 0, start))
        parsed = parser.parse_source(compiled, invalid, surface=True)
        try:
            elaborate.elaborate(invalid, parsed)
        except HoldFastError as error:
            if error.kind != "type" or (error.line, error.column) != location or expected not in error.message:
                raise ValueError(f"wrong receiver refusal at {name}: {error.line}:{error.column} {error}") from error
            controls.append({"case": name, "location": location, "reason": expected})
        else:
            raise ValueError(f"accepted invalid receiver: {name}")
    return controls


def qualify(root: Path, ccomp: Path | None, *, replay_rocq: bool) -> dict[str, object]:
    source = (root / "tools/tests/fixtures/two-phase-transfer.hf").read_bytes()
    reports: list[tuple[loans.LoweredFunction, loans.Report]] = []
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        checked, _ = elaborate._checked_elaboration(source, parsed, loan_reports=reports)
        controls = _negative(compiled, source)
    paths = _paths(reports)
    proof = _proof(checked.gallina)
    unit = checked.gallina + proof
    solver_ledger.check_kernel_profile(unit)
    if solver_ledger.ledger(unit):
        raise ValueError("unexpected receiver solver premise")
    if replay_rocq:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("Transfer.v", unit.encode())], audit_imports=("Transfer",), theorem_refs=THEOREMS,
            module_name="HoldFast_ReceiverTransfer", prefix="holdfast-receiver-transfer-",
        )
        if axioms:
            raise ValueError(f"unexpected receiver assumptions: {axioms!r}")
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    check_calls(source, lowered)
    execution = sync_lowering.verify_lowered_c(lowered, DRIVER, ccomp_path=ccomp, ccomp_driver_c=DRIVER)
    return {
        "paths": paths, "controls": controls, "theorems": THEOREMS, "rocq_verified": replay_rocq,
        "proof_sha256": sha256_bytes(unit.encode()), "driver_sha256": sha256_bytes(DRIVER.encode()),
        "execution": execution, "receipt": lowered.receipt,
    }
