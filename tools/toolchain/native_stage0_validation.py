# SPDX-License-Identifier: Apache-2.0
"""Check the closed [Stage 0 export](../../docs/extensions/unified-source-contract.md#stage-0-offline-validation)."""

import re
from collections.abc import Mapping
from typing import Any, NoReturn

from toolchain import native_stage0_ir as ir
from toolchain.elaborate_types import _INT_SPECS

type Row = dict[str, Any]

STAGES = ("pre-erasure", "erased", "optimized")
_HEADER = "op rule_family site_id span"
_SLOT = "name slot slot_kind type"
_BRANCH = "loans_balanced all_exits_restore_loans"
_PATTERN = "pattern_kind ctor bindings"
_MODES = ("ref", "out", "in", "move")
_EXPRESSIONS = {
    "var": "name",
    "const_nat": "literal",
    "const_unit": "",
    "const_character": "literal",
    "const_bool": "literal",
    "read_field": "target field",
    "scalar_binary": "left operator right",
    "scalar_unary": "operator expr",
    "scalar_intrinsic": "target intrinsic args",
    "short_circuit_branch": f"left operator right {_BRANCH}",
    "construct_union": "ctor",
    "construct_value": "ctor args",
    "pattern_test": f"value {_PATTERN} {_BRANCH}",
    "cap_borrow": "mode expr",
    "cap_disjoint": "cap args",
    "cap_narrow": "cap args bounds_checked widens_bounds",
    "cap_attenuate": "cap keep_read keep_write raises_perms",
    "cap_invalidate": "cap raises_perms",
    "mem_read": "cap index",
    "mem_fill": "cap args",
    "mem_copyprefix": "cap args",
    "call_static": "callee args preserves_caller_frame",
}
_STATEMENTS = {
    "seq": "stmts",
    "nop": "",
    "eval_stmt": "expr",
    "ret": "value loans_restored",
    "fail_exit": "value loans_restored pending_loans",
    "val_assign": "dst slot slot_kind expr",
    "cap_move": "dst slot slot_kind expr",
    "cap_spill": "src slot slot_kind",
    "mem_write": "cap index value",
    "place_write": "place operator value",
    "branch": f"cond then else {_BRANCH}",
    "branch_match": f"scrutinee arms {_BRANCH}",
    "loop_bounded": "body bounded bound_kind loans_restored_per_iter",
    "loop_break": "",
    "loop_continue": "",
    "proof_ghost": "ghost_kind",
}
_ROLES = {
    "expression": _EXPRESSIONS,
    "statement": _STATEMENTS,
    "arm": {"branch_arm": f"{_PATTERN} body loans_restored"},
    "frame": {"frame": "function body dynamic_allocation spill_slots integer_capability_spills loan_disciplined"},
}
_OPERATORS = {
    "scalar_unary": ("!", "-", "~", "*", "&"),
    "scalar_binary": ("+", "-", "*", "/", "%", "&", "|", "^", "==", "!=", "<", ">", "<=", ">="),
    "place_write": ("=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="),
    "short_circuit_branch": ("&&", "||"),
}
_ARITIES = {"cap_disjoint": 1, "cap_narrow": 2, "mem_copyprefix": 2, "mem_fill": 3, "mem_write": 2}


def natural(value: object) -> bool:
    return type(value) is int and value >= 0


def valid_span(value: object) -> bool:
    return isinstance(value, list) and len(value) == 2 and all(map(natural, value)) and bool(value[0] <= value[1])


def digest(value: object) -> bool:
    return isinstance(value, str) and re.fullmatch("[a-f0-9]{64}", value) is not None


def _text(value: object) -> bool:
    return isinstance(value, str) and bool(value.strip()) and value.isprintable()


def _character(value: object) -> bool:
    """Recognize one scalar as in [character elaboration](elaborate_strings.py#_decode_char_literal)."""
    if not isinstance(value, str):
        return False
    if match := re.fullmatch(r"'\\u\{([0-9a-fA-F]{1,6})\}'", value):
        scalar = int(match[1], 16)
        return scalar <= 0x10FFFF and not 0xD800 <= scalar <= 0xDFFF
    return re.fullmatch(r"""'(?:[^'\\\r\n\ud800-\udfff]|\\["'\\nrt0])'""", value) is not None


class _Grammar:
    def __init__(self, module: Mapping[str, object], stage: str) -> None:
        self.stage = stage
        self.module = module
        self.site = "<module>"
        self.span: list[int] | None = None
        self.sites: set[str] = set()
        self.constants: dict[str, Row] = {}
        self.signatures: dict[str, list[str]] = {}
        self.slots: dict[str, Row] = {}
        self.function = ""
        self.extent = [0, 0]
        self.ghosts = 0

    def refuse(self, message: str, control: str = "invalid_ir") -> NoReturn:
        raise ir.Stage0IRRefusalError(control, self.site, message, stage=self.stage, span=self.span)

    def fields(self, value: object, fields: str) -> Row:
        if not isinstance(value, dict):
            self.refuse("expected an object")
        expected = set(fields.split())
        if value.keys() != expected:
            self.refuse(f"missing {sorted(expected - value.keys())}, unexpected {sorted(value.keys() - expected)}")
        return value

    def array(self, value: object, name: str) -> list[Any]:
        if not isinstance(value, list):
            self.refuse(f"expected an array for {name}")
        return value

    def literal(self, value: object) -> int:
        if (not isinstance(value, str) or len(value) > 514
                or not re.fullmatch(r"(?:[0-9](?:_?[0-9])*|0[xX][\da-fA-F](?:_?[\da-fA-F])*|0[bB][01](?:_?[01])*)",
                                    value, re.ASCII)):
            self.refuse("invalid unsigned literal")
        return int(value, 0 if value[:2].lower() in ("0x", "0b") else 10)

    def check(self) -> None:
        doc = self.fields(self.module, "schema scope module source_path source_sha256 constants functions")
        if (self.stage not in STAGES or type(doc["schema"]) is not int or doc["schema"] != 2
                or doc["scope"] != "holdfast-native-stage0-ir-v2" or not _text(doc["module"])
                or not _text(doc["source_path"]) or not digest(doc["source_sha256"])):
            self.refuse("expected a Stage 0 schema 2 module with source identity and explicit stage")
        if not isinstance(doc["constants"], dict):
            self.refuse("expected a table of constants")
        for name, entry in doc["constants"].items():
            row = self.fields(entry, "type literal span")
            if (not _text(name) or not valid_span(row["span"]) or not _text(row["type"])
                    or row["type"] not in ir._UNSIGNED or self.literal(row["literal"]) > _INT_SPECS[row["type"]].max_val):
                self.refuse(f"invalid constant {name!r}")
            self.constants[name] = row
        functions = self.array(doc["functions"], "functions")
        for fn in functions:
            self.fields(fn, "name span parameters result_type frame")
            if (not _text(fn["name"]) or fn["name"] in self.signatures or not _text(fn["result_type"])
                    or not valid_span(fn["span"])):
                self.refuse("invalid function declaration or duplicate name")
            modes = []
            for param in self.array(fn["parameters"], "parameters"):
                self.fields(param, f"mode {_SLOT}")
                if param["mode"] not in ("byval", *_MODES):
                    self.refuse("invalid parameter mode")
                modes.append(param["mode"])
            self.signatures[fn["name"]] = modes
        for fn in functions:
            self.function = fn["name"]
            self.ghosts = 0
            self.extent = fn["span"]
            self.site, self.span = self.function, self.extent
            self.node(fn["frame"], "frame", owner=fn)

    def frame(self, node: Row, fn: Row) -> None:
        if (node["function"] != fn["name"] or node["span"] != fn["span"] or node["loan_disciplined"] is not True
                or not natural(node["integer_capability_spills"]) or node["integer_capability_spills"] != 0):
            self.refuse("inconsistent function frame")
        self.slots.clear()
        for index, slot in enumerate(self.array(node["spill_slots"], "spill_slots")):
            self.fields(slot, _SLOT)
            if not natural(slot["slot"]) or slot["slot"] != index:
                self.refuse("frame requires contiguous slots starting at zero", "integer_capability_spill_refused")
            name = slot["name"]
            if (not _text(name) or name in self.slots or name in self.constants or not _text(slot["type"])
                    or slot["slot_kind"] not in ("int", "cap")):
                self.refuse("invalid or duplicate spill slot")
            if ir._is_capability_type(slot["type"], set()) and slot["slot_kind"] != "cap":
                self.refuse("capability in an integer slot", "integer_capability_spill_refused")
            self.slots[name] = slot
        for index, param in enumerate(fn["parameters"]):
            if (not _text(param["name"]) or not natural(param["slot"]) or param["slot"] != index
                    or param != {**self.slots.get(param["name"], {}), "mode": param["mode"]}):
                self.refuse("parameter does not match its frame slot")

    def pattern(self, node: Row, owner: Row) -> None:
        if node["pattern_kind"] != "constructor_pattern":
            self.refuse("expected a constructor pattern")
        bindings = self.array(node["bindings"], "bindings")
        for binding in bindings:
            if binding is None:
                continue
            self.fields(binding, _SLOT)
            operand = owner.get("scrutinee", {})
            if (node["op"] != "branch_arm" or node["ctor"] != "Ok" or len(bindings) != 1
                    or operand.get("op") != "scalar_intrinsic" or operand["intrinsic"] != "TryFrom"
                    or operand["target"]["op"] != "var" or binding["type"] != operand["target"]["name"]
                    or not _text(binding["type"]) or binding["type"] not in ir._UNSIGNED
                    or not _text(binding["name"]) or not natural(binding["slot"])
                    or binding["slot_kind"] != "int" or binding != self.slots.get(binding["name"])):
                self.refuse("constructor binding disagrees with its conversion or frame slot")

    def node(self, value: object, role: str, *, owner: Row, loop: bool = False) -> None:
        if not isinstance(value, dict):
            self.refuse(f"expected a {role} node")
        if _text(value.get("site_id")):
            self.site = value["site_id"]
        self.span = value.get("span") if valid_span(value.get("span")) else None
        if not _text(value.get("site_id")) or self.span is None or self.site in self.sites:
            self.refuse("expected a unique site_id and an ordered nonnegative span")
        self.sites.add(self.site)
        op = value.get("op")
        if not isinstance(op, str) or op not in ir._OP_FAMILIES or value.get("rule_family") != ir._OP_FAMILIES[op]:
            self.refuse(f"unknown constructor or rule family for {op!r}", "unknown_ir_op_refused")
        if op == "proof_ghost" and self.stage != "pre-erasure":
            self.refuse("proof marker survived erasure", "unerased_proof")
        start, stop = self.span
        prefix = f"{self.module['module']}.{self.function}@{start}:{stop}#"
        if (not self.site.startswith(prefix) or self.extent[0] > start or stop > self.extent[1]
                or (op != "proof_ghost" and not re.fullmatch(r"[^:]+:[1-9][0-9]*", self.site[len(prefix):]))):
            self.refuse("site identifier or span does not belong to this function")
        fields = _ROLES[role].get(op)
        if op == "mem_write" and role == "expression":
            fields = "cap args"
        if fields is None:
            self.refuse(f"{op} cannot appear as a {role}", "misplaced_ir_op")
        if op == "const_nat" and "constant" in value:
            fields += " constant type"
        if op == "const_unit" and "literal" in value:
            fields = "literal"
        if op == "loop_bounded":
            fields += " iter start end" if value.get("bound_kind") == "finite_range" else " cond"
        node = self.fields(value, f"{_HEADER} {fields}")
        for key in ("name", "dst", "src", "field", "place", "ctor", "callee", "iter", "constant"):
            if key in node and not _text(node[key]):
                self.refuse(f"invalid {key} in {op}")
        if op in _OPERATORS and node["operator"] not in _OPERATORS[op]:
            self.refuse(f"invalid operator in {op}")
        match op:
            case "frame":
                self.frame(node, owner)
            case "proof_ghost":
                self.ghosts += 1
                kind = node["ghost_kind"]
                expected = f"{prefix}ghost_{kind}:g{self.ghosts}"
                if (owner["op"] != "seq" or kind not in ("assert", "proof", "invariant", "decreases")
                        or self.site != expected):
                    self.refuse("expected an ordered proof marker in a statement list", "invalid_proof_marker")
            case "var":
                if node["name"] not in self.slots and not (
                    node["name"] in _INT_SPECS and owner.get("op") == "scalar_intrinsic" and owner["target"] is node
                ):
                    self.refuse(f"unresolved variable {node['name']}")
            case "const_nat":
                self.literal(node["literal"])
                if "constant" in node:
                    entry = self.constants.get(node["constant"])
                    if entry is None or node["literal"] != entry["literal"] or node["type"] != entry["type"]:
                        self.refuse(f"stale constant {node['constant']}")
            case "const_bool":
                if type(node["literal"]) is not bool:
                    self.refuse("expected a boolean literal")
            case "const_unit":
                if node.get("literal") is not None:
                    self.refuse("expected unit")
            case "const_character":
                if not _character(node["literal"]):
                    self.refuse("invalid character literal")
            case "cap_borrow":
                if node["mode"] not in _MODES:
                    self.refuse("invalid borrow mode")
            case "cap_attenuate" | "cap_invalidate":
                if node["raises_perms"] is not False or (op == "cap_attenuate"
                        and (type(node["keep_read"]) is not bool or type(node["keep_write"]) is not bool)):
                    self.refuse("invalid permission change", "capability_bound_widening_refused")
            case "cap_narrow":
                if node["widens_bounds"] is not False:
                    self.refuse("invalid subrange", "capability_bound_widening_refused")
            case "val_assign" | "cap_move" | "cap_spill":
                slot = self.slots.get(node["src"] if op == "cap_spill" else node["dst"])
                kind = "int" if op == "val_assign" else "cap"
                if (slot is None or not natural(node["slot"]) or slot["slot"] != node["slot"]
                        or node["slot_kind"] != kind or slot["slot_kind"] != kind):
                    self.refuse(f"{op} disagrees with its frame slot")
            case "pattern_test" | "branch_arm":
                self.pattern(node, owner)
            case "branch_match":
                arms = self.array(node["arms"], "arms")
                if (not arms or not all(isinstance(arm, dict) and _text(arm.get("ctor")) for arm in arms)
                        or len({arm["ctor"] for arm in arms}) != len(arms)):
                    self.refuse("expected distinct constructor arms")
            case "loop_bounded":
                if (node["bound_kind"] not in ("finite_range", "decreases_measure")
                        or node["loans_restored_per_iter"] is not True
                        or ("iter" in node and self.slots.get(node["iter"], {}).get("type") != "usize")):
                    self.refuse("invalid loop bound, iterator or loan restoration")
            case "loop_break" | "loop_continue":
                if not loop:
                    self.refuse(f"{op} outside a loop", "misplaced_ir_op")
            case "place_write":
                if node["place"].partition(".")[0] not in self.slots:
                    self.refuse("write to an undeclared place")
            case _:
                pass

        if "args" in node:
            args = self.array(node["args"], "args")
            count = _ARITIES.get(op)
            if op == "scalar_intrinsic":
                fn = node["intrinsic"]
                if not _text(fn) or fn not in ir._NUMERIC_VALUE_INTRINSICS:
                    self.refuse("invalid scalar intrinsic")
                target = node["target"]
                static = (isinstance(target, dict) and target.get("op") == "var" and _text(target.get("name"))
                          and target["name"] in _INT_SPECS and target["name"] not in self.slots)
                if fn in ("From", "TryFrom"):
                    if not static:
                        self.refuse(f"{fn} requires a target integer type")
                    count = 1
                else:
                    count = int(static) + (0 if fn.endswith("Neg") else 1)
            elif op == "call_static":
                signature = self.signatures.get(node["callee"])
                if (node["preserves_caller_frame"] is not True or signature is None
                        or not all(isinstance(arg, dict) for arg in args)
                        or [arg.get("mode", "byval") for arg in args] != signature):
                    self.refuse(f"wrong {node['callee']} parameter modes, arity or caller frame")
            if count is not None and len(args) != count:
                self.refuse(f"{op} requires {count} arguments")
        location = (self.site, self.span)
        for key in ir._CHILD_KEYS:
            if key in node and key != "src":
                child_role = "statement" if key in ("body", "then", "else") else "expression"
                self.node(node[key], child_role, owner=node, loop=loop or op == "loop_bounded")
                self.site, self.span = location
        for key, child_role in (("args", "expression"), ("stmts", "statement"), ("arms", "arm")):
            if key in node:
                for child in self.array(node[key], key):
                    self.node(child, child_role, owner=node, loop=loop)
                    self.site, self.span = location


def check_module(module: Mapping[str, object], stage: str) -> None:
    _Grammar(module, stage).check()
