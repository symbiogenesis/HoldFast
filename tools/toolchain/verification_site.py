# SPDX-License-Identifier: Apache-2.0
"""Join [source verification](../../docs/tooling/tooling-protocols.md#verification-at-a-source-site)
to the checked copy-service syntax, mask certificate and emitted C.
"""

import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import cast

from filelock import Timeout

from toolchain import elaborate, math_inspection, parser, smt_trial, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.elaborate_types import CheckedElaboration, Node, RuntimeSignature
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.jsonutil import json_digest
from toolchain.source import SourceIndex


class UnsupportedSiteError(ValueError):
    """The current buffer has no recognized copy-service mask and guard."""


@dataclass(frozen=True, slots=True)
class _Site:
    declaration: list[int]
    capacity_declaration: list[int]
    binding: list[int]
    mask_expression: list[int]
    branch: list[int]
    guard: list[int]
    mask: int
    capacity: int

    def observation(self, index: int) -> Node:
        raw = index & self.mask
        holds = raw < self.capacity
        return {"index": index, "raw": raw, "guard": holds, "result": raw if holds else 0}


def _site(parsed: object, checked: CheckedElaboration) -> _Site:
    """Admit exactly the straight-line body whose two paths the view interprets."""
    ast = cast("Node", cast("Node", parsed)["ast"])
    declarations = cast("list[Node]", ast["declarations"])
    names = {cast("Node", node["name"])["text"]: node for node in declarations
             if node["kind"] in {"constant", "function"}}
    match names.get("CAPACITY"):
        case {"kind": "constant", "type": {"name": {"text": "u32"}}, "span": cap_span,
              "value": {"kind": "nat", "suffix": "u32", "value": str(cap)}}:
            capacity = int(cap)
        case _:
            raise UnsupportedSiteError("expected a u32 CAPACITY literal")
    match names.get("SlotIndex"):
        case {"kind": "function", "span": decl, "generics": [],
              "contracts": [{"kind": "effects", "values": [{"name": {"text": "none"}}]},
                            {"role": "ensures", "value": {"kind": "binary", "operator": {"text": "<"},
                             "left": {"kind": "name", "name": {"text": "result"}},
                             "right": {"kind": "name", "name": {"text": "CAPACITY"}}}}],
              "body": {"statements": [
                  {"kind": "let", "name": {"text": "raw"}, "span": binding,
                   "value": {"kind": "binary", "span": expr, "operator": {"text": "&", "span": [op, _]},
                             "left": {"kind": "name", "name": {"text": "index"}},
                             "right": {"kind": "nat", "suffix": "u32", "value": str(mask)}}},
                  {"kind": "if", "span": branch, "else": None,
                   "condition": {"kind": "binary", "span": guard, "operator": {"text": "<", "span": [cmp, _]},
                                 "left": {"kind": "name", "name": {"text": "raw"}},
                                 "right": {"kind": "name", "name": {"text": "CAPACITY"}}},
                   "then": {"statements": [{"kind": "return", "value": {"kind": "name", "name": {"text": "raw"}}}]}},
                  {"kind": "return", "value": {"kind": "nat", "suffix": "u32", "value": "0"}},
              ]}}:
            site = _Site(cast("list[int]", decl), cast("list[int]", cap_span), cast("list[int]", binding),
                         cast("list[int]", expr), cast("list[int]", branch), cast("list[int]", guard),
                         int(mask), capacity)
        case _:
            raise UnsupportedSiteError("expected the SlotIndex mask, capacity guard and zero fallback")
    if (checked.module != "Examples.CopyService" or site.capacity_declaration[1] > site.declaration[0]
            or checked.runtime.signatures.get(site.declaration[0]) != RuntimeSignature("SlotIndex", (("index", "u32"),), "u32")
            or checked.integer_operations.get(cast("int", op)) != ("&", "u32")
            or checked.integer_operations.get(cast("int", cmp)) != ("<", "u32")):
        raise UnsupportedSiteError("missing checked SlotIndex signature, capacity or word operations")
    return site


def _compiler(site: _Site, checked: CheckedElaboration, lowered: sync_lowering.LoweredModule) -> Node:
    """Require both statement mappings, a mask operation receipt and the emitted branch."""
    receipt = lowered.receipt
    missing: Node = {"decision": "unknown", "reason": "missing or inconsistent operation map or C body"}
    if (receipt["source_sha256"] != checked.source_sha256
            or receipt["syntax_sha256"] != sha256_bytes(checked.syntax)
            or receipt["source_map_sha256"] != json_digest(lowered.source_map)
            or receipt["lowered_c_sha256"] != sha256_bytes(lowered.c_source.encode())):
        return missing
    ops = [op for op in cast("list[Node]", receipt["operation_receipts"])
           if op["declaration"] == "SlotIndex" and op["span"] == site.mask_expression and op["holdfast_op"] == "u32"]
    owner = [row for row in lowered.source_map if row["declaration"] == "SlotIndex"]
    bindings = [row for row in owner if row["source_span"] == site.binding]
    branches = [row for row in owner if row["source_span"] == site.branch and row["rule_family"] == "branch"]
    if len(ops) != 1 or len(bindings) != 1 or len(branches) != 1:
        return missing
    line = cast("int", bindings[0]["c_start_line"])
    branch = branches[0]
    expected = [
        "static inline unsigned int SlotIndex(unsigned int index) {",
        "    unsigned int raw;",
        "",
        f"    raw = (unsigned int)((unsigned int)(index) & (unsigned int)((unsigned int)({site.mask}U)));",
        f"    if (((raw) < ((unsigned int)({site.capacity}U)))) {{",
        "        return raw;",
        "    }",
        "    return (unsigned int)(0U);",
        "}",
    ]
    if (not line == bindings[0]["c_end_line"] == ops[0]["c_start_line"] == ops[0]["c_end_line"]
            or branch["c_start_line"] != line + 1 or branch["c_end_line"] != line + 3
            or line < 4 or lowered.c_source.splitlines()[line - 4:line + 5] != expected):
        return missing
    return {"stage": "C11", "pass": "lower-sync", "decision": "retained",
            "reason": "direct lowering of the authored if with both returns",
            "lowered_c_sha256": receipt["lowered_c_sha256"], "source_map_sha256": receipt["source_map_sha256"],
            "mask_operation": ops[0], "guard_mapping": branch, "guard_text": expected[4].strip()}


def _replay(root: Path, site: _Site, *, replay: bool) -> Node:
    if not replay:
        return {"status": "skipped"}
    if site.mask >= site.capacity:
        witness = site.observation(64)
        if witness["guard"]:
            witness = site.observation(site.mask)
        return {"status": "checked refutation", "method": "u32 evaluation", "witness": witness}
    try:
        evidence = smt_trial.replay_slot_index(root, site.mask, site.capacity)
    except (subprocess.TimeoutExpired, Timeout, smt_trial.SearchTimeoutError):
        return {"status": "timeout"}
    except (OSError, RuntimeError, SystemExit, ValueError):
        return {"status": "unavailable or refused"}
    return {"status": "checked", "method": "bit-vector RUP, Rocq and rocqchk", **evidence}


def inspect_site(root: Path, compiled: parser.Build, source: bytes, *,
                 replay: bool = True, offset: int | None = None, stage0_rule: str | None = None,
                 retained: Node | None = None) -> Node:
    """Produce one live record. No verdict is imported from a prior source revision."""
    if (retained is not None and stage0_rule is None) or (stage0_rule is not None and not replay):
        raise ValueError("Stage 0 inspection requires --stage0-rule and enabled proof replay")
    parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    site = _site(parsed, checked)
    spans = (site.mask_expression, site.guard)
    if offset is not None and not any(start <= offset < end for start, end in spans):
        raise UnsupportedSiteError("outside SlotIndex mask and guard")
    if solver_ledger.ledger(checked.gallina):
        raise ValueError("cannot inspect a module relying on solver axioms")
    obligation = smt_trial.slot_index_obligation(site.mask, site.capacity)
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    compiler = _compiler(site, checked, lowered)
    binding = {"source_sha256": checked.source_sha256, "syntax_sha256": sha256_bytes(checked.syntax),
               "producer_sha256": math_inspection.producer_identity(root, compiled)["version"],
               "checker_unit_sha256": file_sha256(root / smt_trial.SMT_REFLECT_V),
               "declaration": "Examples.CopyService.SlotIndex", "declaration_span": site.declaration,
               "instantiation": "u32 -> u32", "coordinate_unit": "utf8-byte",
               "mask_span": site.mask_expression, "guard_span": site.guard,
               "capacity_span": site.capacity_declaration, "mask": site.mask, "capacity": site.capacity,
               "obligation_id": smt_trial.SLOT_INDEX_BOUND, "obligation": obligation}
    proof = _replay(root, site, replay=replay)
    if file_sha256(root / smt_trial.SMT_REFLECT_V) != binding["checker_unit_sha256"]:
        raise ValueError("reflective checker changed during inspection")
    result, fallback = {"checked": ("proved", "unreachable"), "checked refutation": ("refuted", "reachable")}.get(
        str(proof["status"]), ("unresolved", "unknown"))
    status = "Established" if result == "proved" else "Unestablished"
    sample = site.observation(64)
    summary = [
        f"SlotIndex mask bound {result}, fallback {fallback}",
        f"raw = index & {site.mask}u32, CAPACITY = {site.capacity}u32",
        f"Source claim ({status}) for every u32 index, without preconditions or extra assumptions",
        f"Guard redundancy (raw < CAPACITY) {result}",
        f"Obligation {smt_trial.SLOT_INDEX_BOUND} checks raw <= {site.capacity - 1}u32",
        f"Index 64 gives raw {sample['raw']}, guard {str(sample['guard']).lower()}, result {sample['result']}",
        f"Replay {proof['status']} ({proof.get('method', 'no checked result')})",
        f"C11 guard {compiler['decision']} ({compiler['reason']})",
        "Target unknown (missing exact-image correspondence)",
    ]
    if compiler["decision"] == "retained":
        guard = cast("Node", compiler["guard_mapping"])
        summary.append(f"lower-sync emitted the guard at C line {guard['c_start_line']}")
    witness = cast("Node | None", proof.get("witness"))
    if witness is not None and witness != sample:
        summary.append(f"Counterexample at index {witness['index']} gives raw {witness['raw']} and returns zero")
    if "certificate_sha256" in proof:
        summary.append(f"Certificate SHA-256 {proof['certificate_sha256']}")
    summary.append(f"Source SHA-256 {checked.source_sha256}")
    record: Node = {"schema": 1, "binding": binding, "replay": proof, "compiler": compiler,
                    "source": {"endpoint": "source", "range": result, "redundancy": result, "fallback": fallback,
                               "range_status": status, "index_domain": [0, 2**32 - 1], "assumptions": [],
                               "index_64": sample},
                    "target": {"decision": "unknown", "reason": "missing exact-image correspondence"}}
    if stage0_rule is not None:
        from toolchain import native_stage0_rewrite

        stage0 = native_stage0_rewrite.replay(checked, source, binding, stage0_rule, retained)
        certificate = stage0["certificate"]
        record["stage0"] = stage0
        summary.extend((
            f"Stage 0 guard {certificate['decision']} ({certificate['reason']})",
            f"{stage0_rule} checked, {len(certificate['calls'])} calls {certificate['call_decision']}",
        ))
    identity = json_digest(record)
    summary.append(f"Evidence SHA-256 {identity}")
    return {**record, "evidence_sha256": identity, "summary": "\n".join(summary)}


def hover(root: Path, compiled: parser.Build, source: bytes, offset: int) -> Node | None:
    """Select the authored expression and project the same explanation as the batch reader."""
    try:
        record = inspect_site(root, compiled, source, offset=offset)
    except (HoldFastError, UnsupportedSiteError):
        return None
    binding = cast("Node", record["binding"])
    if binding["source_sha256"] != sha256_bytes(source):
        raise ValueError("stale source verification")
    index = SourceIndex(source)
    for key in ("mask_span", "guard_span"):
        start, end = cast("list[int]", binding[key])
        if start <= offset < end:
            first, last = index.byte_to_utf16_position(start), index.byte_to_utf16_position(end)
            return {"contents": {"kind": "plaintext", "value": record["summary"]},
                    "range": {"start": {"line": first[0], "character": first[1]},
                              "end": {"line": last[0], "character": last[1]}}}
    return None
