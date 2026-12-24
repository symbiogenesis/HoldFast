# SPDX-License-Identifier: Apache-2.0
"""Project the checked [live-ID scan](../../examples/copy_service.hf) to its
[Rocq representation law](../rocq/copy_service_laws.v). This translation covers
the reader and its helpers on readable metadata. Slice accesses require literal
indices within the authored extent. Only the loop accumulator can be written.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import cast

from toolchain.elaborate_types import _parse_numeric_magnitude
from toolchain.parser import Json
from toolchain.surface_syntax import nodes, strip_spans

BINDING_THEOREMS = ("authored_live_id_scan_exact", "authored_live_id_scan_membership")

type Node = dict[str, Json]


def _node(value: object) -> Node:
    if not isinstance(value, dict):
        raise TypeError("expected a live-ID syntax node")
    return cast("Node", value)


def _name(node: Node) -> str:
    match node:
        case {"name": {"text": str(name)}}:
            return name
        case _:
            raise ValueError("expected a named operand in the live-ID reader")


def _list(value: object) -> list[Node]:
    if not isinstance(value, list):
        raise TypeError("expected a live-ID syntax list")
    return [_node(v) for v in value]


def _statements(value: object) -> list[Node]:
    block = _node(value)
    if block["kind"] != "block":
        raise ValueError("expected a block in the live-ID reader")
    return _list(block["statements"])


def _type(value: object) -> str:
    match value:
        case {"kind": "modified_type", "modifier": "in", "lifetime": None, "type": inner}:
            return "in " + _type(inner)
        case {"kind": "type", "name": {"text": str(name)}, "arguments": list(args)}:
            return name + ("<" + ",".join(map(_type, args)) + ">" if args else "")
        case _:
            raise ValueError("unsupported type in live-ID reader")


@dataclass(frozen=True, slots=True)
class _Span:
    bytes_name: str
    offset: str = ""
    extent: int = 0


type Value = str | _Span
type Env = dict[str, Value]

# Under the only state observation in the reader, each constructor has this Boolean image.
_STATE_LIVE = {"Free": "false", "Writing": "true", "Submitted": "true",
               "Accepted": "true", "Terminal": "true", "Reclaimed": "true"}
_HELPERS = {"RingOccupancy": "authored_occupancy", "SlotIndex": "authored_slot_index",
            "DecodeSlotState": "authored_state_live", "ReadU32": "authored_read_u32"}
_SIGNATURES = {
    "RingOccupancy": ("u32", ("produced:u32", "consumed:u32")),
    "SlotIndex": ("u32", ("index:u32",)),
    "DecodeSlotState": ("SlotState", ("code:byte",)),
    "ReadU32": ("u32", ("buf:in Span<byte>", "off:usize")),
    "HasLiveRequestId": ("bool", ("ring:in RingHeader", "meta:in Span<byte>", "requestId:u32")),
}


def _scalar(value: Value) -> str:
    if isinstance(value, _Span):
        raise TypeError("expected a scalar in the live-ID reader")
    return value


def _expr(raw: object, env: Env) -> Value:
    node = _node(raw)
    match node:
        case {"kind": "name", "name": {"text": str(name)}} if name in env:
            return env[name]
        case {"kind": "nat", "value": str(number), "suffix": "usize" | "u32" | "u8"}:
            return str(_parse_numeric_magnitude(number))
        case {"kind": "bool", "value": bool(bit)}:
            return "true" if bit else "false"
        case {"kind": "group" | "argument", "value": value}:
            if node.get("label") is not None:
                raise ValueError("live-ID reader requires positional arguments")
            return _expr(value, env)
        case {"kind": "member", "value": {"kind": "name", "name": {"text": "ring"}},
              "name": {"text": "Consumed" | "Produced" as field}}:
            return _scalar(env["ring." + str(field)])
        case {"kind": "binary", "operator": {"text": str(op)}, "left": left, "right": right}:
            a, b = _scalar(_expr(left, env)), _scalar(_expr(right, env))
            if op == ">":
                return f"(N.ltb {b} {a})"
            operators = {"<": "N.ltb", "<=": "N.leb", "==": "N.eqb", "|": "N.lor",
                         "&": "N.land", "*": "N.mul"}
            if op in operators:
                return f"({operators[op]} {a} {b})"
        case {"kind": "unary", "operator": {"text": "in"}, "value": child}:
            return _expr(child, env)
        case {"kind": "unary", "operator": {"text": "!"}, "value": {
                "kind": "group", "value": {"kind": "is", "value": child, "pattern": {
                    "kind": "constructor_pattern", "name": {"text": "Free"}, "arguments": []}}}}:
            return _expr(child, env)
        case {"kind": "index", "value": value, "index": {"kind": "nat"} as index}:
            span, idx = _expr(value, env), int(_scalar(_expr(index, env)))
            if isinstance(span, _Span) and 0 <= idx < span.extent:
                off = f"({span.offset} + {idx})" if idx else span.offset
                return f"(nth (N.to_nat {off}) {span.bytes_name} 0)"
        case {"kind": "call", "callee": callee, "arguments": list(args)}:
            return _call(_node(callee), [_expr(arg, env) for arg in args], env)
        case _:
            pass
    raise ValueError(f"unsupported live-ID reader expression {node!r}")


def _call(callee: Node, args: list[Value], env: Env) -> Value:
    name = _name(callee)
    if callee["kind"] == "name" and name in _HELPERS:
        if name == "ReadU32" and len(args) == 2 and isinstance(args[0], _Span) and not args[0].offset:
            return f"(authored_read_u32 {args[0].bytes_name} {_scalar(args[1])})"
        return f"({_HELPERS[name]} {' '.join(map(_scalar, args))})"
    if callee["kind"] == "member":
        receiver = _node(callee["value"])
        if name == "From" and len(args) == 1 and receiver.get("kind") == "name" and _name(receiver) in {"usize", "u32"}:
            return _scalar(args[0])
        base = _expr(receiver, env)
        if (name == "Slice" and isinstance(base, _Span) and not base.offset and len(args) == 2
                and _scalar(args[1]) == ("4" if base.bytes_name == "buf" else "16")):
            return _Span(base.bytes_name, _scalar(args[0]), int(_scalar(args[1])))
        if len(args) == 1:
            x, y = _scalar(base), _scalar(args[0])
            if name == "WrappingAdd":
                return f"(({x} + {y}) mod 2^32)"
            if name == "WrappingSub":
                return f"(({x} + 2^32 - {y}) mod 2^32)"
            if name == "ShiftLeft" and y in {"8", "16", "24"}:
                return f"(N.shiftl {x} {y})"
    raise ValueError(f"unsupported live-ID reader call {name}")


def _block(stmts: list[Node], env: Env, *, loop: bool = False) -> str:
    if not stmts:
        if loop:
            return _scalar(env["found"])
        raise ValueError("missing live-ID reader return")
    st, *tail = stmts
    match st:
        case {"kind": "let", "value": value, "type": None, "grade": None}:
            return _block(tail, {**env, _name(st): _expr(value, env)}, loop=loop)
        case {"kind": "return", "value": value} if not loop and not tail:
            return _scalar(_expr(value, env))
        case {"kind": "assignment", "operator": {"text": "="}, "target": {
                "kind": "name", "name": {"text": "found"}}, "value": value} if loop:
            return _block(tail, {**env, "found": _expr(value, env)}, loop=True)
        case {"kind": "if", "condition": test, "then": yes, "else": None}:
            branch = _statements(yes)
            if loop and tail:
                raise ValueError("unsupported statements after live-ID loop branch")
            yes_term = _block(branch, env, loop=loop)
            no_term = _block(tail, env, loop=loop)
            return f"(if {_scalar(_expr(test, env))} then {yes_term} else {no_term})"
        case _:
            raise ValueError(f"unsupported live-ID reader statement {st!r}")


def _params(decl: Node) -> tuple[str, ...]:
    params = _list(decl["parameters"])
    if any(p.get("grade") is not None for p in params):
        raise ValueError("unexpected graded parameter in live-ID reader")
    return tuple(_name(p) + ":" + _type(p["type"]) for p in params)


def _condition(node: Json) -> str:
    """Read the exact domain of the two span readers."""
    n = _node(node)
    match n:
        case {"kind": "name"}:
            return _name(n)
        case {"kind": "member", "value": child}:
            return _condition(child) + "." + _name(n)
        case {"kind": "binary", "operator": {"text": str(op)}, "left": a, "right": b}:
            return f"({_condition(a)}{op}{_condition(b)})"
        case {"kind": "nat", "value": str(number), "suffix": "usize"}:
            return str(_parse_numeric_magnitude(number))
        case _:
            raise ValueError("unsupported live-ID reader precondition")


def _strict_operations(stmts: list[Node]) -> list[str]:
    """Keep each evaluation site, including reads whose result might be discarded."""
    sites = []
    for stmt in stmts:
        kind = str(stmt["kind"])
        site = kind + (" " + _name(stmt) if "name" in stmt else "")
        for role in ("value", "condition", "range", "target"):
            for node in nodes(stmt.get(role)):
                if node["kind"] == "index":
                    site += " index:" + _name(_node(node["value"]))
                if node["kind"] == "call":
                    callee = _node(node["callee"])
                    if _name(callee) == "Slice":
                        arg = _list(node["arguments"])[0]
                        site += " slice:" + _name(_node(callee["value"])) + ":" + _name(_node(arg["value"]))
                    if _name(callee) == "ReadU32":
                        args = _list(node["arguments"])
                        buf = _node(args[0]["value"])
                        if buf.get("kind") != "unary" or _node(buf["operator"])["text"] != "in":
                            raise ValueError("live-ID scan requires a borrowed metadata read")
                        site += " read:" + _name(_node(buf["value"])) + ":" + _name(_node(args[1]["value"]))
        sites.append(site)
        for role in ("then", "body", "else"):
            if stmt.get(role) is not None:
                sites.extend("  " + s for s in _strict_operations(_statements(stmt[role])))
    return sites


_STRICT_OPERATIONS = {
    "RingOccupancy": ["let raw", "if", "  return", "return"],
    "SlotIndex": ["let raw", "if", "  return", "return"],
    "DecodeSlotState": ["if", "  return"] * 5 + ["return"],
    "ReadU32": ["let sub slice:buf:off", "let b0 index:sub", "let b1 index:sub",
                "let b2 index:sub", "let b3 index:sub", "return"],
    "HasLiveRequestId": ["let occ", "if", "  return", "var found", "foreach i",
                         "  let wireIdx", "  let slotIdx", "  let metaOff", "  if",
                         "    let metaSlice slice:meta:metaOff", "    let st index:metaSlice", "    if",
                         "      let liveId read:meta:metaOff", "      if", "        assignment", "return"],
}


def _declarations(parsed: Mapping[str, Json]) -> dict[str, Node]:
    decls = _list(_node(strip_spans(parsed["ast"]))["declarations"])
    if any(d["kind"] in {"import", "impl"} for d in decls):
        raise ValueError("live-ID reader requires closed intrinsic and helper resolution")
    named = {_name(d): d for d in decls if "name" in d}
    if len(named) != len(decls):
        raise ValueError("live-ID reader requires uniquely named declarations")
    for name, signature in _SIGNATURES.items():
        decl = named[name]
        if (decl["kind"] != "function" or decl["generics"] != [] or decl["cancel"] is not None
                or decl["modifiers"] not in (["public"], ["private"])
                or (_type(decl["result"]), _params(decl)) != signature):
            raise ValueError(f"changed live-ID reader signature for {name}")
        requires = [_condition(c["value"]) for c in _list(decl["contracts"]) if c.get("role") == "requires"]
        expected = {"ReadU32": ["buf.CanRead", "((off<=1024)&&((off+4)<=buf.Length))"],
                    "HasLiveRequestId": ["(meta.CanRead&&(meta.Length>=META_BYTES))"]}
        if requires != expected.get(name, []):
            raise ValueError(f"changed live-ID reader preconditions for {name}")
        if _strict_operations(_statements(decl["body"])) != _STRICT_OPERATIONS[name]:
            raise ValueError(f"changed live-ID evaluation sites in {name}")
    ring = named["RingHeader"]
    if ring["kind"] != "record" or _params(ring) != ("Generation:u32", "Produced:u32", "Consumed:u32"):
        raise ValueError("changed live-ID ring header")
    states = named["SlotState"]
    if states["kind"] != "union" or {
        _name(c) for c in _list(states["constructors"]) if c["parameters"] == [] and c["contracts"] == []
    } != set(_STATE_LIVE):
        raise ValueError("changed live-ID state constructors")
    return named


def render_binding(parsed: Mapping[str, Json]) -> str:
    """Lower the parsed reader and its private operations from the elaborated module."""
    decls = _declarations(parsed)
    constants: Env = {}
    for name, typ in (("CAPACITY", "u32"), ("META_STRIDE", "usize"), ("META_BYTES", "usize")):
        d = decls[name]
        if d["kind"] != "constant" or _type(d["type"]) != typ:
            raise ValueError(f"expected live-ID reader constant {name}")
        constants[name] = _expr(d["value"], {})
    if constants["META_BYTES"] != "1024":
        raise ValueError("changed live-ID readable metadata extent")
    helpers: list[str] = []
    for name, binders, result, params in (
        ("RingOccupancy", "(produced consumed : N)", "N", {"produced": "produced", "consumed": "consumed"}),
        ("SlotIndex", "(idx : N)", "N", {"index": "idx"}),
        ("DecodeSlotState", "(code : N)", "bool", {"code": "code", **_STATE_LIVE}),
        ("ReadU32", "(buf : list N) (off : N)", "N", {"buf": _Span("buf"), "off": "off"}),
    ):
        term = _block(_statements(decls[name]["body"]), {**constants, **params})
        helpers.append(f"Definition {_HELPERS[name]} {binders} : {result} :=\n  {term}.")
    body = _statements(decls["HasLiveRequestId"]["body"])
    match body:
        case [{"kind": "let", "type": None, "grade": None, "value": occupancy} as occ,
              {"kind": "if", "condition": guard, "then": invalid, "else": None},
              {"kind": "var", "name": {"text": "found"}, "type": t, "grade": None, "value": initial},
              {"kind": "foreach", "name": {"text": "i"}, "contracts": [], "range": {
                  "kind": "range", "start": start, "end": end}, "body": step},
              {"kind": "return", "value": {"kind": "name", "name": {"text": "found"}}}] if _type(t) == "bool":
            env: Env = {**constants, "ring.Produced": "produced", "ring.Consumed": "consumed",
                        "meta": _Span("meta"), "requestId": "request_id"}
            count = _scalar(_expr(occupancy, env))
            env[_name(occ)] = "occ"
            if _expr(start, env) != "0" or _expr(end, env) != "occ":
                raise ValueError("changed live-ID half-open occupancy range")
            step_env: Env = {**env, "i": "i", "found": "found"}
            step_env.pop("ring.Produced")
            step_env.pop(_name(occ))
            update = _block(_statements(step), step_env, loop=True)
            refuse = _block(_statements(invalid), env)
            decision, init = _scalar(_expr(guard, env)), _scalar(_expr(initial, env))
        case _:
            raise ValueError("unsupported live-ID scan control flow")
    return ("From Stdlib Require Import NArith.NArith Lists.List.\n"
            "Require Import copy_service_laws.\nImport CopyServiceLaws.\nOpen Scope N_scope.\n\n"
            + "\n\n".join(helpers) + f"""

Fixpoint authored_steps (remaining : nat) (consumed i : N) (meta : list N)
    (request_id : N) (found : bool) : bool :=
  match remaining with
  | O => found
  | S rest => authored_steps rest consumed (i + 1) meta request_id {update}
  end.

Definition authored_live_id_scan (produced consumed : N) (meta : list N) (request_id : N) :=
  let occ := {count} in
  if {decision} then {refuse} else authored_steps (N.to_nat occ) consumed 0 meta request_id {init}.

Lemma authored_steps_agree remaining consumed i meta request_id found :
  authored_steps remaining consumed i meta request_id found =
  scan_live_id_steps remaining consumed i meta request_id found.
Proof.
  revert i found. induction remaining as [|rest IH]; intros i found; [reflexivity|].
  cbn [authored_steps scan_live_id_steps]. apply IH.
Qed.

Lemma authored_scan_agrees produced consumed meta request_id :
  authored_live_id_scan produced consumed meta request_id =
  represented_live_id_scan produced consumed meta request_id.
Proof. unfold authored_live_id_scan, represented_live_id_scan. rewrite authored_steps_agree. reflexivity. Qed.

Theorem authored_live_id_scan_exact r meta request_id :
  ring_wf r -> live_id_metadata_represents r meta ->
  authored_live_id_scan (rg_prod r) (rg_cons r) meta request_id = has_live_id (rg_queue r) request_id.
Proof. rewrite authored_scan_agrees. apply represented_live_id_scan_exact. Qed.

Theorem authored_live_id_scan_membership r meta request_id :
  ring_wf r -> live_id_metadata_represents r meta ->
  (authored_live_id_scan (rg_prod r) (rg_cons r) meta request_id = true <->
   In request_id (map it_id (rg_queue r))).
Proof. rewrite authored_scan_agrees. apply represented_live_id_scan_membership. Qed.
""")
