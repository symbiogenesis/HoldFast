# SPDX-License-Identifier: Apache-2.0
"""Controls for [typed packet compilation](../toolchain/packet_clight_sites.py)."""

import json
import tempfile
from collections.abc import Mapping
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import compiler_diff, packet_clight_sites
from toolchain.hashing import sha256_bytes

type Record = dict[str, object]

_LABEL = "__vos_typed_47_1_site:\n"
_INSTRUCTION = "\tlbu x11, 0(c7)\n"
_DUMP = b'unsigned char read_byte(void)\n{\n  $r = builtin builtin "__vos_typed_47_1"($p);\n}\n'
_OPERATION: Record = {
    "function_id": 47, "operation_id": 1, "token": "__vos_typed_47_1", "label": "__vos_typed_47_1_site",
    "operation": {"name": "load", "payload_kind": "I32", "width": 1, "extension": "unsigned"},
    "parameter_kinds": ["Cap"], "result_kind": ["I32"], "parameter_handle_ids": [[]],
    "result_handle_id": [], "ordered_effects": ["memory_read"],
}
_SITE: Record = {**_OPERATION, "argument_registers": [7], "result_register": [11]}
_EXTERNAL: Record = {"function_id": 102, "defined": 0}
_DEFINITION: Record = {"function_id": 47, "defined": 1, "name": "read_byte"}
_FUNCTIONS = [_EXTERNAL, _EXTERNAL, _DEFINITION]


def _replay(*, source_change: Mapping[str, object] | None = None, symbolic_change: Mapping[str, object] | None = None,
            dump: bytes = _DUMP, assembly: str = _LABEL + _INSTRUCTION, cpp_sha: str = "cpp") -> None:
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        compiler = work / "ccomp"
        command = [str(compiler), "-typed", "-dclight", "-fverifiedos-typed-record", "typed"]
        argv = [*command, "-S", "first_slice.i", "-o", "first_slice.s"]
        context = {"source_profile": "verifiedos-scalar-source-v1", "source_sha256": "cpp", "compiler_sha256": "cc"}
        source = {
            "schema": "verifiedos-typed-source-manifest-v1", "argv": argv, "context": context,
            "functions": _FUNCTIONS, "operations": [_OPERATION], **(source_change or {}),
        }
        raw = json.dumps(source, indent=2).encode()
        symbolic = json.dumps({
            "schema": "verifiedos-typed-symbolic-sites-v1", "context": context,
            "source_manifest_sha256": sha256_bytes(raw), "sites": [_SITE], **(symbolic_change or {}),
        }).encode()

        def compile_c(flags: list[str], path: Path, out: Path) -> compiler_diff.CompilationResult:
            ensure(flags == command and path == work / "first_slice/first_slice.i" and out == work / "recorded",
                   "recording must start from the same preprocessed unit")
            (out / "typed.source.json").write_bytes(raw)
            (out / "typed.sites.json").write_bytes(symbolic)
            (out / "first_slice.light.c").write_bytes(dump)
            prepared = compiler_diff.PreprocessingResult((), str(path.parent), 0, "", out / path.name, cpp_sha, cpp_sha)
            stream = "read_byte:\n" + assembly
            return compiler_diff.CompilationResult(tuple(argv), 0, "", stream, sha256_bytes(stream.encode()), 3, prepared)

        with (patch.object(packet_clight_sites.env, "typed_ccomp_flag", return_value="-typed"),
              patch.object(compiler_diff, "compile_c", side_effect=compile_c)):
            observed, report = packet_clight_sites.replay(
                work, compiler, "cc", "cpp", _DUMP, sha256_bytes(("read_byte:\n" + _INSTRUCTION).encode()),
            )
        ensure(observed == source and report["source_manifest_sha256"] == sha256_bytes(raw)
               and report["symbolic_sites_sha256"] == sha256_bytes(symbolic), "raw producer manifest binding")
        ensure(report["function_count"] == report["operation_count"] == report["matched_instruction_count"] == 1,
               "count definitions and matched operations once")


def _bindings() -> None:
    _replay()
    for change in ({"schema": "other"}, {"context": {}}, {"argv": ["ccomp"]}, {"extra": 1}):
        with raises(ValueError, msg="changed source metadata with a recomputed digest"):
            _replay(source_change=change)
    for change in ({"source_manifest_sha256": "stale"}, {"context": {}}, {"sites": []}, {"sites": [_SITE, _SITE]}):
        with raises(ValueError, msg="changed symbolic site record"):
            _replay(symbolic_change=change)
    with raises(ValueError, msg="wrong preprocessed unit"):
        _replay(cpp_sha="stale")
    with raises(ValueError, msg="changed Clight"):
        _replay(dump=b"changed")
    with raises(ValueError, msg="changed unlabelled instructions"):
        _replay(assembly=_LABEL + _INSTRUCTION + "\tnop\n")


def _bijection() -> None:
    check = packet_clight_sites._strip_labels
    assembly = "read_byte:\n" + _LABEL + _INSTRUCTION
    for key, value in (("argument_registers", [7, 8]), ("result_register", []), ("result_register", [32]),
                       ("result_register", [True]), ("result_register", [9]), ("token", "renamed"),
                       ("operation_id", True), ("ordered_effects", ["pure"])):
        with raises(ValueError, msg=f"altered {key}"):
            check(assembly, _DUMP, _FUNCTIONS, [_OPERATION], [{**_SITE, key: value}])
    with raises(ValueError, msg="zero register even when the instruction matches"):
        check(assembly.replace("x11", "x0"), _DUMP, _FUNCTIONS, [_OPERATION], [{**_SITE, "result_register": [0]}])
    for change in ({"operation_id": 2}, {"label": "renamed"}, {"parameter_kinds": ["I32"]},
                   {"operation": {**cast("Record", _OPERATION["operation"]), "width": True}}):
        with raises(ValueError, msg="coordinated operation and site change"):
            check(assembly, _DUMP, _FUNCTIONS, [{**_OPERATION, **change}], [{**_SITE, **change}])
    for changed in (_INSTRUCTION, _LABEL + assembly, _LABEL, _LABEL + "nop\n" + _INSTRUCTION):
        with raises(ValueError, msg="missing, duplicate or misplaced label"):
            check("read_byte:\n" + changed, _DUMP, _FUNCTIONS, [_OPERATION], [_SITE])
    with raises(ValueError, msg="repeated operation ID with a matching site"):
        check(assembly * 2, _DUMP, _FUNCTIONS, [_OPERATION] * 2, [_SITE] * 2)
    with raises(ValueError, msg="ambiguous function"):
        check(assembly, _DUMP, [*_FUNCTIONS, _DEFINITION], [_OPERATION], [_SITE])
    with raises(ValueError, msg="misplaced function label"):
        check(assembly.replace("read_byte", "another"), _DUMP, _FUNCTIONS, [_OPERATION], [_SITE])
    for dump in (_DUMP + _DUMP, _DUMP + _DUMP.replace(b"47_1", b"47_2"), _DUMP.replace(b"read_byte", b"another")):
        with raises(ValueError, msg="duplicate, unrecorded or misplaced Clight builtin"):
            check(assembly, dump, _FUNCTIONS, [_OPERATION], [_SITE])


def _encoding() -> None:
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "typed.source.json"
        for data in (b'{"k":{"a":1,"a":1}}', b'{"k":' + b"[" * 32 + b"]" * 32 + b"}",
                     b'{"k":0}' + b" " * packet_clight_sites._LIMIT):
            path.write_bytes(data)
            with raises(ValueError, msg="duplicate, nested or oversized typed metadata"):
                packet_clight_sites._manifest(path.parent, path.name, {}, {"k"})


def cases() -> list[Case]:
    return [
        Case("Typed packet compilation binds the input, command, Clight, manifests and assembly", _bindings),
        Case("Typed packet sites match unique labels and the exact instruction registers", _bijection),
        Case("Typed packet records require bounded unique-key JSON", _encoding),
    ]
