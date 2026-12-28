# SPDX-License-Identifier: Apache-2.0
"""Quote [schema 2](native_stage0_ir.py) for the [independent reader](../rocq/native_stage0_projection.v).

Keep names, nested operands and statement order intact. No register, call,
branch, address or evaluation-order choices belong in this encoder.
"""

import re
from typing import Any

type Row = dict[str, Any]

# Constructor and field order of [term](../rocq/native_stage0_projection.v#term).
_FIELDS = {
    "var": "Var name",
    "const_nat": "Literal literal",
    "const_bool": "Boolean literal",
    "const_unit": "UnitValue",
    "read_field": "Field target field",
    "scalar_unary": "Unary operator expr",
    "scalar_binary": "Binary operator left right",
    "short_circuit_branch": "Short operator left right",
    "scalar_intrinsic": "Intrinsic intrinsic target args",
    "construct_value": "Construct ctor args",
    "construct_union": "Tag ctor",
    "pattern_test": "Test value ctor",
    "cap_borrow": "Borrow mode expr",
    "call_static": "Call callee args",
    "cap_disjoint": "Disjoint cap args",
    "cap_narrow": "Narrow cap args",
    "cap_attenuate": "Attenuate cap keep_read keep_write",
    "mem_read": "ReadAt cap index",
    "mem_write": "WriteAt cap index value",
    "mem_fill": "Clear cap args",
    "mem_copyprefix": "Copy cap args",
    "val_assign": "Assign dst slot expr",
    "cap_move": "Move dst slot expr",
    "cap_spill": "Spill src slot",
    "place_write": "Update place value",
    "eval_stmt": "Evaluate expr",
    "seq": "Block stmts",
    "nop": "Skip",
    "branch": "Branch cond then else",
    "loop_bounded": "Loop iter start end body",
    "ret": "Return value",
    "fail_exit": "Fail value",
    "branch_match": "Cases scrutinee arms",
    "branch_arm": "Arm ctor bindings body",
}
_BALANCED = {"all_exits_restore_loans": True, "loans_balanced": True}
_PATTERN = {"pattern_kind": "constructor_pattern"}
_FIXED: dict[str, Row] = {
    "branch": _BALANCED,
    "branch_match": _BALANCED,
    "short_circuit_branch": _BALANCED,
    "branch_arm": {**_PATTERN, "loans_restored": True},
    "pattern_test": {**_BALANCED, **_PATTERN, "bindings": []},
    "call_static": {"preserves_caller_frame": True},
    "cap_attenuate": {"raises_perms": False},
    "cap_move": {"slot_kind": "cap"},
    "cap_narrow": {"bounds_checked": True, "widens_bounds": False},
    "cap_spill": {"slot_kind": "cap"},
    "const_unit": {"literal": None},
    "fail_exit": {"loans_restored": True, "pending_loans": []},
    "loop_bounded": {"bound_kind": "finite_range", "bounded": True, "loans_restored_per_iter": True},
    "place_write": {"operator": "="},
    "ret": {"loans_restored": True},
    "val_assign": {"slot_kind": "int"},
}


def _quoted(text: str) -> str:
    if re.fullmatch(r"[a-zA-Z0-9_.!<>=+*&|^]+", text) is None:
        raise ValueError("unsupported Stage 0 token")
    return f'"{text}"'


def source(function: Row, constants: Row) -> str:
    frame = function["frame"]
    slots = frame["spill_slots"]
    kinds = {"cap": "SlotCap", "int": "SlotInt"}
    if frame["op"] != "frame" or function["name"] != frame["function"] or any(
        row["slot"] != i or row["slot_kind"] not in kinds for i, row in enumerate(slots)
    ) or len({row["name"] for row in slots}) != len(slots):
        raise ValueError("invalid Stage 0 source frame")
    layout = "; ".join(f"({_quoted(row['name'])}, {kinds[row['slot_kind']]})" for row in slots)
    params = function["parameters"]
    if len(params) > len(slots) or any(p != {**slots[i], "mode": p["mode"]} for i, p in enumerate(params)):
        raise ValueError("invalid Stage 0 parameter layout")
    modes = "; ".join(_quoted(p["mode"]) for p in params)

    def binding(row: Row | None) -> str:
        if row is None:
            return "None"
        if row not in slots or row["slot_kind"] != "int":
            raise ValueError("invalid Stage 0 case binding")
        return f"Some {_quoted(row['name'])}"

    def quote(node: Row) -> str:
        op = node["op"]
        if op not in _FIELDS:
            raise ValueError(f"unsupported Stage 0 operation {op}")
        constructor, *fields = _FIELDS[op].split()
        extra = node.keys() - {"op", "span", "site_id", "rule_family"} - set(fields)
        fixed = _FIXED.get(op, {})
        if op == "const_nat" and "constant" in extra:
            constant = constants[node["constant"]]
            if node["literal"] != constant["literal"]:
                raise ValueError("stale Stage 0 constant")
            fixed = {"constant": node["constant"], "type": constant["type"]}
        if extra != fixed.keys() or any(type(node[k]) is not type(v) or node[k] != v for k, v in fixed.items()):
            raise ValueError(f"unexpected Stage 0 fields on {op}")

        def field(key: str) -> str:
            value = node[key]
            if key == "bindings":
                return "[" + "; ".join(binding(row) for row in value) + "]"
            if key == "literal" and op == "const_nat":
                if not re.fullmatch(r"[0-9]+|0x[0-9a-fA-F]+", value):
                    raise ValueError("invalid Stage 0 literal")
                return f"{int(value, 0)}%N"
            if isinstance(value, list):
                return "[" + "; ".join(quote(item) for item in value) + "]"
            if isinstance(value, dict):
                return quote(value)
            if type(value) is bool:
                return "true" if value else "false"
            if key == "slot" and type(value) is int and 0 <= value < len(slots):
                return str(value)
            return _quoted(value)

        return "(" + " ".join([constructor, *map(field, fields)]) + ")"

    return f"Frame {_quoted(function['name'])} [{modes}] [{layout}]\n  {quote(frame['body'])}"
