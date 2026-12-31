# SPDX-License-Identifier: Apache-2.0
"""Exercise [indexed branch replay](../../docs/tooling/elaboration-prototype.md#checking-indexed-branches)."""

import json
import tempfile
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import elaborate, parser, rocq_cache, source_typing_replay
from toolchain.ast import HoldFastError
from toolchain.cli import holdfast_parser
from toolchain.elaborate_types import _NAT, CheckedElaboration, _apps, _constant, _term

ROOT = TOOLS.parent
FIXTURE = TOOLS / "tests/fixtures/indexed-union.hf"
POLYMORPHIC = b"""module IndexedGeneric;
union Packet<T, ghost Nat extent> {
    Payload(Nat stored, Vec<T, stored> values) : Packet<T, (Succ(Succ(stored)))>;
}
definition Vec<T, n> Keep<T, ghost Nat n>(Vec<T, n> values) => values;
definition Vec<T, n> Read<T, ghost Nat n>(Packet<T, (Succ(Succ(n)))> input) =>
    match (input) { Payload(stored, values) => Keep(values), };
definition Vec<bool, n> ReadBool<ghost Nat n>(Packet<bool, (Succ(Succ(n)))> input) =>
    match (input) { Payload(stored, values) => Keep<bool, stored>(values), };
"""


def _fixture() -> None:
    out = StringIO()
    with redirect_stdout(out):
        status = holdfast_parser.main(["check-transports", str(FIXTURE)])
    report = json.loads(out.getvalue())
    ensure(status == 0 and report["accepted"] and not report["assumptions"], "branch replay failed")
    refs = report["audited"]
    rows = report["branches"]
    casts = [row for row in rows if row["role"] == "transport"]
    ensure(len(casts) == 16 and len(rows) == 29 and sum(row["length"] for row in casts) == 19,
           "transport or impossible branch coverage changed")
    ensure(all(row["subject"] in refs and any(ref.endswith("." + row["export"]) for ref in refs)
               for row in rows), "missing branch or emitted declaration")
    source = FIXTURE.read_bytes()
    for row in casts:
        start, end = row["span"]
        ensure(source[start:end].decode() == row["source"] and row["execution"] in refs
               and row["extent"] in refs and row["provider"] in refs,
               "missing or misplaced call proof")
    recoveries = [row for row in casts if "recovery" in row]
    ensure(len(recoveries) == 5 and all(row["source"].startswith("Keep(") and row["recovery"] in refs
                                         and row["agreement"] in refs for row in recoveries),
           "generic index recovery changed")
    sibling, = [row for row in casts if row["source"] == "rightValues"]
    ensure(sibling["length"] == 2 and len(set(sibling["evidence"])) == 2
           and "Branch.Flip" in sibling["reification"], str(sibling))
    for name in ("Combine", "CombineEqual"):
        joined, = [row for row in casts if row["export"].endswith("_" + name)]
        ensure(joined["length"] == 2 and len(set(joined["evidence"])) == 2 and "Add" in joined["reification"],
               "missing nested equality")
    with tempfile.TemporaryDirectory() as tmp, parser.cached_build(ROOT) as compiled:
        previous = Path(tmp) / "earlier.json"
        previous.write_text(out.getvalue(), encoding="utf-8")
        with patch.object(rocq_cache, "verify_gallina_units", return_value=(["unexpected"], 0, 0)) as audit:
            with raises(ValueError) as trust:
                source_typing_replay.replay(ROOT, compiled, source, previous)
            ensure("unexpected" in str(trust.exception) and audit.call_count == 1, "prior result bypassed replay")
            rows.pop()
            previous.write_text(json.dumps(report), encoding="utf-8")
            with raises(ValueError) as stale:
                source_typing_replay.replay(ROOT, compiled, source, previous)
            ensure("changed" in str(stale.exception) and audit.call_count == 1, "missing arm survived replay")


def _polymorphic() -> None:
    with parser.cached_build(ROOT) as compiled:
        report = source_typing_replay.replay(ROOT, compiled, POLYMORPHIC)
        rigid, concrete = cast("list[source_typing_replay.Object]", report["branches"])
        for row in (rigid, concrete):
            ensure("Branch.Peel (Branch.Peel" in str(row["reification"]) and "recovery" in row
                   and bool(row["type_arguments"]), "missing polymorphic predecessor path")
        ensure(rigid["type_arguments"] != concrete["type_arguments"]
               and rigid["source"] == "Keep(values)" and concrete["source"] == "Keep<bool, stored>(values)",
               "lost distinction between a rigid and a concrete specialization")
        changed = POLYMORPHIC.replace(b"Keep<bool, stored>", b"Keep<Nat, stored>")
        with raises(HoldFastError) as clash:
            source_typing_replay.replay(ROOT, compiled, changed)
        ensure(clash.exception.kind == "type", "a conflicting element did not reach type checking")


def _rejections() -> None:
    source = FIXTURE.read_bytes()
    with parser.cached_build(ROOT) as compiled:
        syntax = parser.parse_source(compiled, source, surface=True)
        checked, checker = elaborate._checked_elaboration(source, syntax)
        scope = source_typing_replay._Scope({1: _NAT}, checker)
        with raises(ValueError, msg="free index accepted"):
            scope.index(_term("var", value=2))
        with raises(ValueError, msg="ordinary natural accepted as proof"):
            scope.evidence(_term("var", value=1))
        with raises(ValueError, msg="arbitrary function accepted as predecessor"):
            identity = _term("lam", _NAT, _term("var", value=1), value=1)
            scope.evidence(_apps(_constant("Congr"), _NAT, _NAT, _NAT, _NAT, identity, _term("var", value=1)))
        with patch.object(elaborate, "_checked_elaboration", return_value=(checked, checker)):
            with raises(ValueError) as absent:
                source_typing_replay._collect(source, syntax)
            ensure("missing contextual type" in str(absent.exception), "transport replay lost its expected type")
        original = elaborate._checked_elaboration

        def duplicate(data: bytes, tree: object, *, index_transports: list[elaborate.IndexTransport]
                      ) -> tuple[CheckedElaboration, elaborate._Elaborator]:
            result = original(data, tree, index_transports=index_transports)
            index_transports.append(replace(index_transports[0], span=(0, 1)))
            return result

        with patch.object(elaborate, "_checked_elaboration", side_effect=duplicate):
            with raises(ValueError) as ambiguous:
                source_typing_replay._collect(source, syntax)
            ensure("ambiguous" in str(ambiguous.exception), "a duplicate replaced the original source span")

        def altered(data: bytes, tree: object, *, index_transports: list[elaborate.IndexTransport]
                    ) -> tuple[CheckedElaboration, elaborate._Elaborator]:
            fresh, elab = original(data, tree, index_transports=index_transports)
            return replace(fresh, gallina=fresh.gallina.replace("(@holdfast_nat_eq_contra ", "(@false ", 1)), elab

        with patch.object(elaborate, "_checked_elaboration", side_effect=altered):
            with raises(ValueError) as stale:
                source_typing_replay._collect(source, syntax)
            ensure("differs from emitted" in str(stale.exception), "stale export survived")

        entries, emitted, refs, unit = source_typing_replay._collect(source, syntax)
        forged = unit.replace("(Branch.Peel (Branch.Use 0))", "(Branch.Peel (Branch.Use 1))", 1)
        ensure(unit != forged, "no predecessor control")
        with patch.object(source_typing_replay, "_collect", return_value=(entries, emitted, refs, forged)):
            with raises(RuntimeError) as incorrect:
                source_typing_replay.replay(ROOT, compiled, source)
            ensure("Branches.v" in str(incorrect.exception), "forged equality did not reach the kernel")


def cases() -> list[Case]:
    return [
        Case("kernel checks scoped branch calls against exact exports and source spans", _fixture, lane="toolchain"),
        Case("rigid and concrete providers preserve double predecessor indices", _polymorphic, lane="toolchain"),
        Case("missing transports, stale definitions and forged predecessor evidence fail", _rejections, lane="toolchain"),
    ]
