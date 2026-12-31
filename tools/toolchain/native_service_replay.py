# SPDX-License-Identifier: Apache-2.0
"""Run the [copy service](../../examples/copy_service.hf) in the [Stage 0 evaluator](../rocq/native_stage0_ir.v).

Split the ring argument into three scalars. Fold nonescaping slices into
indexed accesses on the parent capability. All offsets are immutable locals
or parameters. Reserve registers 22 and above for results and temporaries.
"""

import re
from pathlib import Path
from typing import Any, cast

from toolchain import native_service_observations as observations
from toolchain import native_slot_replay as slots
from toolchain import native_stage0_frames as frames
from toolchain import native_stage0_ir, rocq_cache, solver_ledger
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Row = dict[str, Any]
_SCALARS = (
    "CanTransitionSlot", "StepSlotTransition", "DecodeSlotState", "RingOccupancy", "LowByte",
    "SlotIndex", "PayloadLimit", "SlotStateCode", "UsizeToU32",
)
_SERVICE = {
    "ReadU32": ("in", "byval"),
    "WriteU32": ("ref", "byval", "byval"),
    "WriteSlotStateBytes": ("ref", "byval", "byval", "byval"),
    "HasLiveRequestId": ("in", "in", "byval"),
    "CanSubmit": ("in", "in", *("byval",) * 5),
    "CanTake": ("in", "in", "byval"),
    "CopyStagedPrefix": ("ref", "in", "byval", "byval"),
    "Submit": ("ref", "ref", "ref", "byval", "byval", "byval", "in", "byval", "byval", "ref"),
    "Take": ("ref", "ref", "in", "ref", "byval", "ref", "ref"),
    "InitGeneration": ("ref", "byval"),
}
_FUNCTIONS = (*_SCALARS, *_SERVICE)
_FIELDS = {"ring.Generation": 0, "ring.Produced": 1, "ring.Consumed": 2}
_PROOFS = {
    "native_service": ("NativeService", (
        "scan_execution", "scan_membership", "scan_wrapped", "service_round_trip", "service_refusals",
        "generation_execution", "generation_exits", "service_counter_wrap",
    )),
    "native_service_guards": ("NativeGuards", (
        "can_take", "can_submit", "submission_law", "retrieval_law", "submit_refused", "take_refused",
    )),
    "native_service_copy": ("ServiceCopy", ("transfer",)),
    "native_service_execution": ("ServiceExecution", ("take_success", "submit_success")),
    "native_service_queue": ("ServiceQueue", ("submit_queue", "take_queue", "staged_round_trip")),
    "native_service_history": ("ServiceHistory", (
        "reconstruct", "submit_preserves", "take_preserves", "empty_ring", "projection_exact",
        "successive_calls", "wrapped_history",
    )),
}
THEOREMS = tuple(name for _, names in _PROOFS.values() for name in names)
_TRACE_THEOREMS = ("StageTrace.forget_events", "StageTrace.trace_memory")


def _require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(f"Stage 0 service projection: {reason}")


def _literal(node: Row) -> int:
    token = node.get("literal")
    _require(node["op"] == "const_nat" and isinstance(token, str)
             and re.fullmatch(r"(?:[0-9]+|0x[0-9a-fA-F]+)", token) is not None, "unsigned literal required")
    value = int(node["literal"], 0)
    _require(value <= 262144, "literal exceeds storage profile")
    return value


def _var(node: Row) -> str:
    _require(node["op"] == "var", "direct argument required")
    return cast("str", node["name"])


class _Frame:
    def __init__(self, ir: Row, name: str) -> None:
        self.name = name
        function, = [fn for fn in ir["functions"] if fn["name"] == name]
        frame = function["frame"]
        params = function["parameters"]
        layout = frame["spill_slots"]
        result = "u32" if name == "ReadU32" else "Unit" if name.startswith(("Copy", "Write")) else "bool"
        _require(frame["op"] == "frame" and frame["function"] == name and frame["body"]["op"] == "seq"
                 and function["result_type"] == result and len(layout) <= 20
                 and all(item["slot"] == i for i, item in enumerate(layout))
                 and len({item["name"] for item in layout}) == len(layout), f"wrong {name} layout")
        _require(params == [{**layout[i], "mode": mode} for i, mode in enumerate(_SERVICE[name])],
                 f"wrong {name} parameters")
        for node in native_stage0_ir._collect_ir_nodes(frame):
            if "constant" in node:
                const = ir["constants"].get(node["constant"])
                _require(node["op"] == "const_nat" and const is not None and node["type"] == const["type"]
                         and node["literal"] == const["literal"], f"stale constant in {name}")
        ring = params[0]["name"] == "ring"
        self.fields = _FIELDS if ring else {}
        self.indices = {item["name"]: item["slot"] for item in layout}
        self.regs = {item["name"]: item["slot"] + (2 if ring else 0) for item in layout if item["name"] != "ring"}
        self.caps = {item["name"] for item in params if item["slot_kind"] == "cap"}
        self.kinds = "; ".join("SlotCap" if item["slot_kind"] == "cap" else "SlotInt" for item in layout)
        self.views: dict[str, tuple[int, str, Row]] = {}
        self.temp = 23
        self.body = frame["body"]["stmts"]
        self.defs: list[str] = []

    def fresh(self) -> int:
        self.temp += 1
        _require(self.temp < 80, "copy scratch registers exhausted")
        return self.temp

    def access(self, node: Row) -> tuple[int, str]:
        parent, offset, width = self.views[_var(node["cap"])]
        index = _literal(node["index"])
        _require(index < _literal(width), "access outside local slice")
        return parent, f"(EBin BAdd {offset} (EConst {index}))"

    def call(self, node: Row, dst: int, code: list[str]) -> None:
        name = node["callee"]
        _require(name in _FUNCTIONS and node["preserves_caller_frame"] is True, "unsupported static call")
        modes = _SERVICE[name] if name in _SERVICE else ("byval",) * len(slots._SIGNATURES[name][1])
        args = []
        for arg, mode in zip(node["args"], modes, strict=True):
            if mode != "byval":
                _require(arg["op"] == "cap_borrow" and arg["mode"] == mode, "wrong borrow mode")
                key = _var(arg["expr"])
                if key == "ring":
                    _require(bool(self.fields), "missing ring")
                    args.extend(self.fields.values())
                else:
                    _require(key in self.caps, "expected parent capability")
                    args.append(self.regs[key])
            elif arg["op"] == "var":
                args.append(self.regs[_var(arg)])
            elif arg["op"] == "read_field" and _var(arg["target"]) == "ring":
                args.append(self.fields[f"ring.{arg['field']}"])
            else:
                temp = self.fresh()
                code.append(f"(IRValAssign {temp} {self.expr(arg, code)})")
                args.append(temp)
        registers = "; ".join(f"{r}%nat" for r in args)
        code.append(f"(IRCall {_FUNCTIONS.index(name)} [{registers}] {dst})")

    def expr(self, node: Row, code: list[str]) -> str:
        match node["op"]:
            case "const_bool":
                _require(type(node["literal"]) is bool, "Boolean required")
                return f"(EConst {int(node['literal'])})"
            case "const_nat":
                return f"(EConst {_literal(node)})"
            case "const_unit":
                return "(EConst 0)"
            case "var" | "construct_union":
                return slots._expr(node, self.regs)
            case "pattern_test":
                return f"(EBin BEq {self.expr(node['value'], code)} (EConst {slots._tag(node)}))"
            case "mem_read":
                parent, idx = self.access(node)
                dst = self.fresh()
                code.append(f"(IRRead {dst} {parent} {idx})")
                return f"(EVar {dst})"
            case "call_static":
                dst = self.fresh()
                self.call(node, dst, code)
                return f"(EVar {dst})"
            case "scalar_unary" if node["operator"] == "!":
                return f"(EUn UNot {self.expr(node['expr'], code)})"
            case "scalar_binary":
                lhs, rhs = self.expr(node["left"], code), self.expr(node["right"], code)
                op = node["operator"]
                if op in (">", ">="):
                    lhs, rhs, op = rhs, lhs, op.replace(">", "<")
                if op == "!=":
                    return f"(EUn UNot (EBin BEq {lhs} {rhs}))"
                ir = {"==": "BEq", "<": "BLt", "<=": "BLe", "&": "BAnd", "|": "BOr", "*": "BMul", "+": "BAdd"}[op]
                return f"(EBin {ir} {lhs} {rhs})"
            case "scalar_intrinsic":
                arg, = node["args"]
                if node["intrinsic"] == "From":
                    _require(_var(node["target"]) in ("usize", "u32"), "unsupported widening")
                    return self.expr(arg, code)
                target = self.expr(node["target"], code)
                if node["intrinsic"] == "WrappingAdd":
                    return f"(EBin BAnd (EBin BAdd {target} {self.expr(arg, code)}) (EConst 4294967295))"
                shift = {"ShiftLeft": "BShiftLeft", "ShiftRight": "BShiftRight"}[node["intrinsic"]]
                _require(_literal(arg) in (8, 16, 24), "unsupported shift")
                return f"(EBin {shift} {target} (EConst {_literal(arg)}))"
            case "read_field":
                key = _var(node["target"])
                if key == "ring":
                    return f"(EVar {self.fields['ring.' + node['field']]})"
                op = {"CanRead": "ECapReadPerm", "CanWrite": "ECapWritePerm", "Length": "ECapLen"}[node["field"]]
                return f"({op} {self.regs[key]})"
            case "cap_disjoint":
                arg, = node["args"]
                a, b = self.regs[_var(node["cap"])], self.regs[_var(arg)]
                return f"(separated {a} {b})"
            case _:
                raise ValueError(f"unsupported service expression at {node['site_id']}")

    def branch(self, cond: Row, yes: str, no: str) -> str:
        if cond["op"] == "short_circuit_branch":
            _require(cond["operator"] == "||", "expected disjunction")
            return self.branch(cond["left"], yes, self.branch(cond["right"], yes, no))
        code = []
        test = self.expr(cond, code)
        return slots._sequence(code, f"(IRBranch {test} {yes} {no})")

    def view(self, move: Row, spill: Row) -> None:
        key, expr = move["dst"], move["expr"]
        _require(expr["op"] == "cap_narrow" and expr["bounds_checked"] is True and expr["widens_bounds"] is False
                 and spill["op"] == "cap_spill" and spill["src"] == key and key not in self.views
                 and move["slot"] == spill["slot"] == self.indices[key]
                 and move["slot_kind"] == spill["slot_kind"] == "cap", "wrong local slice")
        off, count = expr["args"]
        _require(off["op"] in ("var", "const_nat") and count["op"] in ("var", "const_nat")
                 and _var(expr["cap"]) in self.caps, "wrong slice arguments")
        if count["op"] == "const_nat":
            width = 4 if self.name in ("ReadU32", "WriteU32") else 16
            _require(_literal(count) == width, "unexpected slice width")
        else:
            _require(_var(count) in ("count", "length"), "unexpected copy size")
        if off["op"] == "var":
            _require(_var(off) in ("off", "metaOff", "stageOff"), "unexpected slice offset")
        self.views[key] = self.regs[_var(expr["cap"])], self.expr(off, []), count

    def block(self, body: list[Row], tail: str = "IRNop") -> str:
        code: list[str] = []
        rows = iter(body)
        for row in rows:
            match row["op"]:
                case "val_assign":
                    dst, expr = self.regs[row["dst"]], row["expr"]
                    _require(row["slot"] == self.indices[row["dst"]] and row["slot_kind"] == "int", "wrong scalar slot")
                    if expr["op"] == "call_static":
                        self.call(expr, dst, code)
                    else:
                        code.append(f"(IRValAssign {dst} {self.expr(expr, code)})")
                case "cap_move":
                    self.view(row, next(rows))
                case "mem_write":
                    parent, idx = self.access(row)
                    code.append(f"(IRWrite {parent} {idx} {self.expr(row['value'], code)})")
                case "eval_stmt" if row["expr"]["op"] == "mem_copyprefix":
                    expr = row["expr"]
                    arg, count = expr["args"]
                    dst, off, width = self.views[_var(expr["cap"])]
                    src, start, length = self.views[_var(arg)]
                    _require(_var(width) == _var(length) == _var(count), "different copy sizes")
                    code.append(f"(copy_prefix {dst} {off} {src} {start} {self.expr(count, [])})")
                case "eval_stmt" if row["expr"]["op"] == "call_static":
                    self.call(row["expr"], 23, code)
                case "place_write" if row["operator"] == "=":
                    key = row["place"]
                    _require(key in (*self.fields, "found", "signal", "outLength", "outRequestId"), "unexpected mutation")
                    dst = self.fields[key] if key in self.fields else self.regs[key]
                    code.append(f"(IRValAssign {dst} {self.expr(row['value'], code)})")
                case "branch":
                    _require(row["then"]["op"] == "seq" and row["else"]["op"] == "nop", "wrong branch")
                    yes = row["then"]["stmts"]
                    if yes[0]["op"] == "ret":
                        tail = self.branch(row["cond"], self.block(yes), self.block(list(rows), tail))
                        break
                    code.append(self.branch(row["cond"], self.block(yes), "IRNop"))
                case "loop_bounded":
                    _require(self.name == "HasLiveRequestId" and row["bound_kind"] == "finite_range"
                             and row["iter"] == "i" and row["body"]["op"] == "seq"
                             and row["loans_restored_per_iter"] is True, "wrong scan loop")
                    i = self.regs["i"]
                    step = self.block(row["body"]["stmts"], f"(IRValAssign {i} (EBin BAdd (EVar {i}) (EConst 1)))")
                    self.defs.append(f"Definition scan_step := {step}.")
                    end = self.expr(row["end"], code)
                    self.defs.append(f"Definition scan_test := EBin BLt (EVar {i}) {end}.")
                    code.append(f"(IRValAssign {i} {self.expr(row['start'], code)})")
                    code.append("(IRLoop 64 scan_test scan_step)")
                case "ret":
                    _require(not list(rows) and row["loans_restored"] is True, "wrong return")
                    value = self.expr(row["value"], code)
                    tail = f"(IRValAssign 22 {value})"
                case _:
                    raise ValueError(f"unsupported service statement at {row['site_id']}")
        return slots._sequence(code, tail)

    def project(self) -> list[str]:
        term = self.block(self.body)
        return [*self.defs, f"Definition service_{self.name} := IRFrame [{self.kinds}] {term}."]


def project_with_slots(ir: Row) -> tuple[bytes, bytes]:
    """Return the full service and the exact slot unit used to build it."""
    slot_unit = slots.project(ir, full_service=True)
    lines = [
        slot_unit.decode(),
        "Definition separated (a b : nat) := EBin BOr",
        "  (EBin BLe (EBin BAdd (ECapBase a) (ECapLen a)) (ECapBase b))",
        "  (EBin BLe (EBin BAdd (ECapBase b) (ECapLen b)) (ECapBase a)).",
        "Definition copy_prefix (dst : nat) off (src : nat) start n :=",
        "  IRSeq (IRValAssign 80 (EConst 0)) (IRLoop 4096 (EBin BLt (EVar 80) n)",
        "    (IRSeq (IRRead 81 src (EBin BAdd start (EVar 80)))",
        "      (IRSeq (IRWrite dst (EBin BAdd off (EVar 80)) (EVar 81))",
        "        (IRValAssign 80 (EBin BAdd (EVar 80) (EConst 1)))))).",
    ]
    for name in _SERVICE:
        lines.extend(_Frame(ir, name).project())
    lines.append("Local Open Scope nat_scope.")
    lines.append("Definition service_calls : FuncEnv := fun id => match id with")
    for i, name in enumerate(_FUNCTIONS):
        prefix, result = ("emitted", 6) if name in _SCALARS else ("service", 22)
        lines.append(f"| {i} => ([], {prefix}_{name}, {result})")
    lines.extend(["| _ => ([], IRUnknownOp id, 0)", "end."])
    return ("\n".join(lines) + "\n").encode(), slot_unit


def project(ir: Row) -> bytes:
    return project_with_slots(ir)[0]


def _trace_units(projection: bytes) -> list[tuple[str, bytes]]:
    return [
        ("native_stage0_ir.v", native_stage0_ir.NATIVE_STAGE0_IR_V.read_bytes()),
        ("native_stage0_trace.v", native_stage0_ir.NATIVE_STAGE0_IR_V.with_name("native_stage0_trace.v").read_bytes()),
        ("native_stage0_guard.v", native_stage0_ir.NATIVE_STAGE0_IR_V.with_name("native_stage0_guard.v").read_bytes()),
        ("emitted_service.v", projection),
    ]


def projected_entries() -> dict[str, str]:
    entries = {name: f"emitted_{name}" for name in (*_SCALARS, "ViewValid")}
    entries.update({name: f"service_{name}" for name in _SERVICE})
    return entries


def frame_certificate(ir: Row, source: Row | None = None) -> frames.Certificate:
    return frames.certificate(ir, projected_entries(), "service_calls", "emitted_service", _FUNCTIONS, source=source)


def verify_projection(root: Path, projection: bytes, bounds: frames.Certificate | None = None) -> list[str]:
    units = [
        *_trace_units(projection),
        ("copy_service_laws.v", (root / "tools/rocq/copy_service_laws.v").read_bytes()),
        *((f"{unit}.v", (root / f"tools/rocq/{unit}.v").read_bytes()) for unit in _PROOFS),
    ]
    imports, refs = frames.attach(units, bounds)
    for name, data in units:
        if solver_ledger.ledger(data.decode()):
            raise ValueError(f"{name} introduces solver assumptions")
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=("native_stage0_trace", *_PROOFS, *imports),
        theorem_refs=[*refs, *_TRACE_THEOREMS, *(f"{module}.{name}" for module, names in _PROOFS.values() for name in names)],
        module_name="NativeService", prefix="holdfast-native-service-",
    )
    if axioms:
        raise ValueError(f"unexpected service replay assumptions: {axioms!r}")
    return axioms


def qualify_with_frames(root: Path) -> tuple[bytes, dict[str, object]]:
    service = native_stage0_ir.lower_source_to_stage0_ir(root, Path("examples/copy_service.hf"), schema=2)
    digest = sha256_bytes(canonical_bytes(service["erased_ir"]))
    _require(digest == observations.IR_SHA256, "erased module differs from the reviewed service export")
    projection = project(cast("Row", service["erased_ir"]))
    bounds = frame_certificate(cast("Row", service["erased_ir"]), service)
    return bounds.unit, {
        "accepted": True, "scope": "stage0-schema2-service-replay",
        "source_sha256": service["source_sha256"], "erased_ir_sha256": digest,
        "projection_sha256": sha256_bytes(projection), "functions": list(_FUNCTIONS),
        "theorems": list(THEOREMS), "axioms": verify_projection(root, projection, bounds), "production_admission": False,
        "frames": bounds.report(),
        "trace_theorems": list(_TRACE_THEOREMS),
        "ordered_accesses": observations.compare(root, _trace_units(projection)),
    }


def qualify(root: Path) -> dict[str, object]:
    _, report = qualify_with_frames(root)
    return report
