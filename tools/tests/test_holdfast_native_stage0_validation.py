# SPDX-License-Identifier: Apache-2.0
"""Stage-specific export, replay, and diagnostic controls for the offline native IR reader."""

import copy
import io
import json
from contextlib import redirect_stdout
from pathlib import Path
from typing import Any

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import native_stage0_ir as ir
from toolchain import native_stage0_opt as opt
from toolchain import native_stage0_reader as reader
from toolchain.cli import holdfast
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest

INDEPENDENT_CASES = True
ROOT = TOOLS.parent
type Row = dict[str, Any]


def _node(op: str, *, tag: str = "", **fields: object) -> Row:
    return {"op": op, "rule_family": ir._OP_FAMILIES[op], "site_id": f"Demo.F@0:1#{tag or op}:1",
            "span": [0, 1], **fields}


def _module(*stmts: Row) -> Row:
    frame = _node("frame", function="F", dynamic_allocation=False, integer_capability_spills=0,
                  loan_disciplined=True, spill_slots=[], body=_node("seq", stmts=list(stmts)))
    return {"module": "Demo", "schema": 2, "scope": "holdfast-native-stage0-ir-v2",
            "source_path": "demo.hf", "source_sha256": sha256_bytes(b"a"), "constants": {},
            "functions": [{"name": "F", "parameters": [], "span": [0, 1], "result_type": "bool", "frame": frame}]}


def _marker() -> Row:
    return {**_node("proof_ghost", ghost_kind="assert"), "site_id": "Demo.F@0:1#ghost_assert:g1"}


def _run(path: Path, stage: str, *, valid: bool, extra: tuple[str, ...] = ()) -> Row:
    buf = io.StringIO()
    with redirect_stdout(buf):
        status = holdfast.main(["validate-ir", "--stage", stage, str(path), *extra])
    result = json.loads(buf.getvalue())
    ensure(status == int(not valid) and result["stage"] == stage and result["valid"] is valid
           and result["rocq_verified"] is False, f"unexpected verdict {result}")
    return result


def _phase_boundaries() -> None:
    ghost = _marker()
    value = _node("scalar_binary", operator="==", left=_node("const_nat", literal="1"),
                  right=_node("const_nat", tag="right", literal="2"))
    doc = _module(ghost, _node("ret", value=value, loans_restored=True))
    with temporary_directory() as tmp:
        file = tmp / "program.json"
        file.write_bytes(canonical_bytes(doc))
        _run(file, "pre-erasure", valid=True)
        for stage in ("erased", "optimized"):
            error = _run(file, stage, valid=False)["diagnostic"]
            ensure(error["site_id"] == ghost["site_id"] and error["span"] == ghost["span"]
                   and error["stage"] == stage and error["control"] == "unerased_proof", f"lost site {error}")
        erased, _ = ir.erase_ir_proofs(doc)
        target = tmp / "output.json"
        target.write_bytes(canonical_bytes(erased))
        _run(target, "erased", valid=True)
        reason = _run(target, "optimized", valid=False)["diagnostic"]
        ensure(reason["control"] == "opt_not_idempotent", f"accepted a reducible output {reason}")
        optimized: Row = opt.optimize_stage0_ir(doc)
        target.write_bytes(canonical_bytes(optimized))
        extra = ("--input", str(file))
        verdict = _run(target, "optimized", valid=True, extra=extra)
        ensure(verdict["optimizer_input_checked"] and verdict["ir_sha256"] == optimized["optimized_ir_sha256"],
               "optimizer input binding is missing")
        _run(target, "erased", valid=False)
        value["operator"] = "!="
        file.write_bytes(canonical_bytes(doc))
        _run(target, "optimized", valid=False, extra=extra)
        optimized["total_rewrites"] = 0
        target.write_bytes(canonical_bytes(optimized))
        _run(target, "optimized", valid=False)


def _refusals() -> None:
    literal = _node("const_bool", literal=True)
    ret = _node("ret", value=literal, loans_restored=True)
    ghost = _marker()
    for label, bad in (
        ("ghost as value", _module({**ret, "value": ghost})),
        ("ghost in args", _module(_node("eval_stmt", expr=_node("construct_value", ctor="Ok", args=[ghost])))),
        ("ghost outside list", _module(_node("branch", cond=literal, then=ghost, loans_balanced=True,
                                             all_exits_restore_loans=True, **{"else": _node("nop")}))),
        ("stale proof kind", _module({**ghost, "ghost_kind": "proof"})),
        ("unbound reference", _module({**ret, "value": _node("var", name="secret")})),
        ("mismatched rule", _module({**ret, "rule_family": "sequence"})),
        ("unknown op", _module({**ret, "op": "forged"})),
        ("hidden field", _module({**ret, "ignored": ghost})),
        ("scalar as statement", _module(literal)),
        ("statement as scalar", _module({**ret, "value": _node("nop")})),
        ("missing field", _module(_node("ret", loans_restored=True))),
        ("duplicate site", _module(ret, ret)),
        ("bool as offset", _module({**ret, "span": [False, 1]})),
        ("inverted span", _module({**ret, "span": [1, 0]})),
        ("invalid callee", _module({**ret, "value": _node("call_static", callee="Other", args=[],
                                                         preserves_caller_frame=True)})),
        ("stale constant", _module({**ret, "value": _node("const_nat", constant="C", type="u8", literal="42")})),
        ("loop exit outside loop", _module(_node("loop_break"))),
        ("wrong stage schema", {**_module(ret), "schema": 2.0}),
        ("untracked fields", {**_module(ret), "metadata": ghost}),
        ("invalid function", {**_module(ret), "functions": [None]}),
    ):
        with raises(ir.Stage0IRRefusalError, msg=f"accepted {label}") as caught:
            ir._validate_stage0_ir(bad, stage="pre-erasure")
        ensure(caught.exception.stage == "pre-erasure", f"missing phase for {label}")

    with temporary_directory() as tmp:
        path = tmp / "module.json"
        source = tmp / "demo.hf"
        source.write_bytes(b"a")
        for malformed in (b"{", b'{"schema":2,"schema":2}', b"[]", b"\xff", b"[" * 65 + b"]" * 65,
                          b'{"f":NaN}', b'{"pre_erasure_ir":42}', b'{"optimized_ir":null}'):
            path.write_bytes(malformed)
            _run(path, "erased", valid=False)
        path.write_bytes(canonical_bytes(_module(ret)))
        extra = ("--source", str(source))
        _run(path, "erased", valid=True, extra=extra)
        source.write_bytes(b"b")
        _run(path, "erased", valid=False, extra=extra)
        path.write_bytes(canonical_bytes(_module({**ret, "loans_restored": False})))
        error = _run(path, "erased", valid=False)["diagnostic"]
        ensure(error["control"] == "missing_error_exit_restoration_refused" and error["span"] == ret["span"],
               f"lost existing safety check or span {error}")


def _client_reports() -> None:
    with temporary_directory() as tmp:
        path, output = tmp / "export.json", tmp / "optimized.json"
        for name in ("first_slice.hf", "copy_service.hf"):
            source = ROOT / "examples" / name
            report: Row = ir.lower_source_to_stage0_ir(ROOT, source, schema=2)
            path.write_bytes(canonical_bytes(report))
            for stage, key in (("pre-erasure", "pre_erasure_ir"), ("erased", "erased_ir")):
                verdict = reader.validate(path, stage, source=source)
                ensure(verdict["valid"] and verdict["ir_sha256"] == json_digest(report[key]), f"{name}: {verdict}")
            optimized = opt.optimize_stage0_ir(report["pre_erasure_ir"])
            output.write_bytes(canonical_bytes(optimized))
            verdict = reader.validate(output, "optimized", source=source, optimizer_input=path)
            ensure(verdict["valid"] and verdict["optimizer_input_checked"], f"{name}: {verdict}")
            for key in ("erased_proof_sites", "functions", "census", "proof_erasure"):
                changed = copy.deepcopy(report)
                changed[key] = None
                path.write_bytes(canonical_bytes(changed))
                ensure(not reader.validate(path, "erased")["valid"], f"ignored stale {key}")
            changed = copy.deepcopy(report)
            changed["pre_erasure_ir"]["functions"][0]["frame"]["body"]["stmts"].clear()
            path.write_bytes(canonical_bytes(changed))
            ensure(not reader.validate(path, "erased")["valid"], "ignored changed erasure input")


def _scalar_literals() -> None:
    for spelling in ("'x'", r"'\n'", r"'\u{E9}'", r"'\u{10FFFF}'"):
        value = _node("const_character", literal=spelling)
        ir._validate_stage0_ir(_module(_node("ret", value=value, loans_restored=True)))
    for spelling in ("'xy'", "'\ud800'", r"'\u{d800}'", r"'\u{110000}'", r"'\u{0000000}'", r"'\u{}'"):
        value = _node("const_character", literal=spelling)
        with raises(ir.Stage0IRRefusalError, msg=f"accepted {spelling!r}"):
            ir._validate_stage0_ir(_module(_node("ret", value=value, loans_restored=True)))


def _intrinsic_forms() -> None:
    with temporary_directory() as tmp:
        source = tmp / "Ops.hf"
        source.write_text("""module Ops;
public u8 Add(u8 x, u8 y) { return u8.WrappingAdd(x, y); }
public u8 AddMethod(u8 x, u8 y) { return x.WrappingAdd(y); }
public u8 Neg(u8 x) { return u8.WrappingNeg(x); }
public u8 NegMethod(u8 x) { return x.WrappingNeg(); }
""", encoding="utf-8")
        report: Row = ir.lower_source_to_stage0_ir(ROOT, source, schema=2)
        module = report["erased_ir"]
        for function in module["functions"]:
            op = function["frame"]["body"]["stmts"][0]["value"]
            ensure(op["op"] == "scalar_intrinsic", "expected a retained integer intrinsic")
            arguments = op["args"]
            op["args"] = arguments[:-1] if arguments else [_node("const_nat", literal="0")]
            with raises(ir.Stage0IRRefusalError) as refused:
                ir._validate_stage0_ir(module)
            ensure(refused.exception.site_id == op["site_id"] and "arguments" in refused.exception.reason,
                   f"missed {function['name']} argument count")
            op["args"] = arguments


def cases() -> list[Case]:
    return [
        Case("offline Stage 0 phases, fixed point and bound optimizer replay", _phase_boundaries),
        Case("offline Stage 0 refuses malformed exports with located diagnostics", _refusals),
        Case("offline Stage 0 character literals represent one Unicode scalar", _scalar_literals),
        Case("Stage 0 static and receiver integer intrinsic arities", _intrinsic_forms, lane="toolchain"),
        Case("offline Stage 0 checks both client reports and inventories", _client_reports, lane="toolchain"),
    ]
