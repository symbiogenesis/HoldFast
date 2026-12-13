# SPDX-License-Identifier: Apache-2.0
"""Controls for the checked-source join and the external Clight assumption boundary."""

import copy
import tempfile
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from tests.test_holdfast_packet_clight_dump import CLIGHT_DUMP
from toolchain import packet_clight, packet_clight_dump, solver_ledger
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]


def _sites() -> None:
    source: list[Record] = []
    dump = CLIGHT_DUMP
    emitted = packet_clight_dump.addition_sites(dump)
    for i in range(3):
        role = "payloadLen" if i else "i"
        declaration = "PrepareAndValidatePacket" if i else "ComputePacketChecksum"
        source.append({
            "site_index": i, "declaration": declaration, "span": [i, i+1], "operand_spans": [[i, i+1]],
            "width": "usize", "c_expression": f"(4UL + {role})", "guard_theorems": [f"guard_{i}"],
        })
    package = {"source_sha256": "a", "syntax_sha256": "b", "elaboration_sha256": "c", "lowered_c_sha256": "d"}
    core: Record = {"source_package": package, "guarded_usize_add_sites": source}
    lowering: Record = {**package, "gallina_sha256": "c", "partial_word_guards": copy.deepcopy(source)}
    types = {5: "unsigned char *", 6: "struct holdfast_span_byte *", 9: "unsigned char"}
    registers: dict[str, Record] = {
        f"$__vos_typed_1_{i}_result": {"value_id": 100 + i, "type": types.get(i, "unsigned long long")}
        for i in (2, 3, 4, 5, 6, 7, 9, 10, 12, 16, 17, 20, 24, 25, 30, 31)
    }
    joined, proof = packet_clight._bind_sites(core, lowering, emitted, dump, registers)
    ensure("resolve" not in proof and "{declarations}" not in proof, "proof retained a free identifier map")
    for name, row in registers.items():
        ident = row["value_id"]
        ensure(f'("{name}", {ident}%positive)' in proof, "identifier missing from expression")
        ensure(f'({ident}%positive, ("{name}", "{row["type"]}"))' in proof, "missing typed declaration")
        absent = registers.copy()
        del absent[name]
        with raises(ValueError, msg=f"missing typed operand {name}"):
            packet_clight._bind_sites(core, lowering, emitted, dump, absent)
    for change in ({"value_id": 120}, {"value_id": True}, {"value_id": 0}, {"type": "long long"}):
        altered_registers = copy.deepcopy(registers)
        altered_registers["$__vos_typed_1_12_result"].update(change)
        with raises(ValueError, msg="aliased or invalid compiler operand"):
            packet_clight._bind_sites(core, lowering, emitted, dump, altered_registers)
    ensure([site["theorem"] for site in joined] == ["checksum_addition", "length_additions", "length_additions"],
           "wrong mapping of sites to the checked theorems")
    ensure([site["guard_theorem"] for site in joined] == ["checksum_guards", "length_guards", "length_guards"],
           "wrong mapping of tests to the guard theorems")
    ensure([site.get("read_theorem") for site in joined] == ["checksum_read", None, None],
           "only the checksum site supplies the read arguments")
    for site in emitted:
        start, end = cast("list[int]", site["span"])
        ensure(proof.count(f'"{dump[start:end].decode()}"') == (3 if site["site_index"] == 0 else 2),
               "missing site in the kernel statements")
        with raises(ValueError, msg="altered literal at a retained site"):
            packet_clight._bind_sites(core, lowering, emitted, dump[:start] + b"5" + dump[start+1:], registers)
        spans = cast("dict[str, list[int]]", site["expression_spans"])
        for label, (begin, stop) in spans.items():
            ensure(proof.count(f'"{dump[begin:stop].decode()}"') == 1, f"missing {label} in guard statement")
            with raises(ValueError, msg=f"altered {label} expression"):
                packet_clight._bind_sites(core, lowering, emitted, dump[:begin] + b"?" + dump[begin+1:], registers)
    missing = copy.deepcopy(emitted)
    del cast("Record", missing[1]["expression_spans"])["limit"]
    with raises(ValueError, msg="missing payload limit"):
        packet_clight._bind_sites(core, lowering, missing, dump, registers)
    with raises(ValueError, msg="exchanged extent tests"):
        packet_clight._bind_sites(core, lowering, [emitted[0], emitted[2], emitted[1]], dump, registers)
    with raises(ValueError, msg="missing destination"):
        packet_clight._bind_sites(core, lowering, emitted[:-1], dump, registers)
    with raises(ValueError, msg="different Gallina subject"):
        packet_clight._bind_sites(core, {**lowering, "gallina_sha256": "other"}, emitted, dump, registers)
    for key in ("guard_theorems", "operand_spans", "span"):
        altered = copy.deepcopy(source)
        altered[1][key] = altered[2][key]
        with raises(ValueError, msg=f"changed packet {key}"):
            packet_clight._bind_sites(core, {**lowering, "partial_word_guards": altered}, emitted, dump, registers)


def _recompilation() -> None:
    core: Record = {"lowered_c_hex": b"int main(void) {return 0;}".hex()}
    program = {"name": "first_slice", "source_sha256": "c", "preprocessed_sha256": "cpp"}
    target: Record = {"programs": [program], "asm_sha256": "asm", "clight_sha256": sha256_bytes(CLIGHT_DUMP)}
    with (tempfile.TemporaryDirectory() as temp, patch.object(packet_clight.env, "typed_ccomp_flag", return_value="-typed"),
          patch.object(packet_clight.compiler_diff, "compile_c") as compile_c):
        work = Path(temp)
        path = work / "first_slice/first_slice.light.c"
        path.parent.mkdir()
        path.write_bytes(CLIGHT_DUMP)
        result = compile_c.return_value
        result.preprocessed.source_sha256 = "c"
        result.preprocessed.sha256 = "cpp"
        result.stream_sha256 = "asm"
        compiler = work / "ccomp"
        ensure(packet_clight._recompile(work, compiler, core, target, CLIGHT_DUMP) == "cpp", "wrong typed replay input")
        compile_c.assert_called_once_with([str(compiler), "-typed", "-dclight"], work / "first_slice.c", path.parent)
        ensure((work / "first_slice.c").read_bytes().hex() == core["lowered_c_hex"], "wrong compiler input")
        for change in ({"asm_sha256": "other"}, {"programs": [{**program, "source_sha256": "other"}]},
                       {"programs": [{**program, "preprocessed_sha256": "other"}]}):
            with raises(ValueError, msg="recompiled input or output differs"):
                packet_clight._recompile(work, compiler, core, {**target, **change}, CLIGHT_DUMP)
        altered = CLIGHT_DUMP.replace(b"4LLU +", b"5LLU +", 1)
        with raises(ValueError, msg="changed dump and digest disagree with fresh output"):
            packet_clight._recompile(work, compiler, core, {**target, "clight_sha256": sha256_bytes(altered)}, altered)
        oversized = bytes(packet_clight._DUMP_LIMIT + 1)
        path.write_bytes(oversized)
        with raises(ValueError, msg="oversized dump with a matching digest"):
            packet_clight._retained_dump(work, {"clight_sha256": sha256_bytes(oversized)})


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
        Case("Clight replay requires byte agreement with a fresh compilation", _recompilation),
        Case("Clight replay checks the exact assumption inventory", _assumptions),
        Case("Clight replay refuses compiler drift before compiling imported code", _changed_compiler),
    ]
