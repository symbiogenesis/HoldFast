# SPDX-License-Identifier: Apache-2.0
"""Controls for the checked-source join and the external Clight assumption boundary."""

import copy
import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import packet_clight, solver_ledger

type Record = dict[str, object]


def _sites() -> None:
    source: list[Record] = []
    emitted: list[Record] = []
    dump = b""
    for i, consumer in enumerate(("holdfast_span_read", "pkt.Length", "dst.Length")):
        role = "payloadLen" if i else "i"
        declaration = "PrepareAndValidatePacket" if i else "ComputePacketChecksum"
        temp = f"$__vos_typed_8_{i}_result"
        start = len(dump)
        dump += f"4LLU + {temp}".encode()
        emitted.append({
            "site_index": i, "temporary": temp, "operand": role, "span": [start, len(dump)],
            "declaration": declaration, "consumer": consumer,
        })
        source.append({
            "site_index": i, "declaration": declaration, "span": [i, i+1], "operand_spans": [[i, i+1]],
            "width": "usize", "c_expression": f"(4UL + {role})", "guard_theorems": [f"guard_{i}"],
        })
    package = {"source_sha256": "a", "syntax_sha256": "b", "elaboration_sha256": "c", "lowered_c_sha256": "d"}
    core: Record = {"source_package": package, "guarded_usize_add_sites": source}
    lowering: Record = {**package, "gallina_sha256": "c", "partial_word_guards": copy.deepcopy(source)}
    joined, proof = packet_clight._bind_sites(core, lowering, emitted, dump)
    ensure([site["theorem"] for site in joined] == ["checksum_addition", "length_additions", "length_additions"],
           "wrong mapping of sites to the checked theorems")
    for site in emitted:
        start, end = cast("list[int]", site["span"])
        ensure(proof.count(f'"{dump[start:end].decode()}"') == 1, "missing site in the kernel statement")
        with raises(ValueError, msg="altered literal at a retained site"):
            packet_clight._bind_sites(core, lowering, emitted, dump[:start] + b"5" + dump[start+1:])
    with raises(ValueError, msg="exchanged extent tests"):
        packet_clight._bind_sites(core, lowering, [emitted[0], emitted[2], emitted[1]], dump)
    with raises(ValueError, msg="missing destination"):
        packet_clight._bind_sites(core, lowering, emitted[:-1], dump)
    with raises(ValueError, msg="different Gallina subject"):
        packet_clight._bind_sites(core, {**lowering, "gallina_sha256": "other"}, emitted, dump)
    for key in ("guard_theorems", "operand_spans", "span"):
        altered = copy.deepcopy(source)
        altered[1][key] = altered[2][key]
        with raises(ValueError, msg=f"changed packet {key}"):
            packet_clight._bind_sites(core, {**lowering, "partial_word_guards": altered}, emitted, dump)


def _assumptions() -> None:
    expected = ("compcert.riscV.Archi.ptr64", "Stdlib.Logic.Classical_Prop.classic")
    audit = "Axioms:\nArchi.ptr64 : bool\nClassical_Prop.classic : forall P : Prop, P \\/ ~ P"
    ensure(solver_ledger.audit_linked([(audit, 1)], expected) == sorted(expected), "nested library audit")
    for bad in (audit.replace("Archi", "Other"), audit + "\nExtra.law : False", audit.splitlines()[0] + "\nArchi.ptr64 : bool"):
        with raises(ValueError, msg="changed compiler assumptions"):
            solver_ledger.audit_linked([(bad, 1)], expected)
    with raises(ValueError, msg="ambiguous module suffix"):
        solver_ledger.audit_linked([(audit, 1)], (*expected, "Other.Archi.ptr64"))


def _changed_compiler() -> None:
    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp)
        (base / "ccomp").write_bytes(b"other")
        with raises(ValueError, msg="different compiler"):
            packet_clight.qualify(base, base / "receipt", base / "ccomp")
        (base / "lib").mkdir()
        (base / "lib/Maps.v").write_bytes(b"changed source")
        with (patch.object(packet_clight, "_UNITS", {"lib": "Maps"}),
              raises(ValueError, msg="unreviewed compiler sources")):
            packet_clight._stage_sources(base, base / "scratch")


def cases() -> list[Case]:
    return [
        Case("Clight additions consume the ordered guard witnesses and exact spans", _sites),
        Case("Clight replay checks the exact assumption inventory", _assumptions),
        Case("Clight replay refuses compiler drift before compiling imported code", _changed_compiler),
    ]
