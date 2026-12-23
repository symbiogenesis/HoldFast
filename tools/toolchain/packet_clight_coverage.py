# SPDX-License-Identifier: Apache-2.0
"""Join [observed builtins](packet_clight_representation.py) to [required laws](PacketClightCoverage.v)."""

from typing import Final, cast

from toolchain import (
    packet_clight_binding,
    packet_clight_dump,
    packet_clight_publish,
    packet_clight_sites,
)
from toolchain.jsonutil import canonical_bytes, json_digest

type Record = dict[str, object]

# Report, incremental operation list, premise of the composed execution, signature theorem.
_GROUPS: Final = (
    ("caller", "operations", "implements_decision", "operation_types"),
    ("loop", "additional_moves", "implements_decision", "loop_operation_types"),
    ("decision", "additional_moves", "implements_decision", "decision_operation_types"),
    ("header", "additional_moves", "implements_header", "header_operation_types"),
    ("guards", "additional_operations", "implements_guards", "guard_operation_types"),
    ("disjoint", "additional_operations", "implements_disjoint", "disjoint_operation_types"),
    ("fill", "additional_operations", "implements_fill", "fill_operation_types"),
    ("rejections", "additional_operations", "implements_rejections", "reject_operation_types"),
    ("writer", "additional_operations", "implements_writer", "writer_operation_types"),
    ("copy", "additional_operations", "implements_copy", "copy_operation_types"),
    ("publication", "additional_operations", "implements_publication", "publication_types"),
)


def _signatures(internal: Record) -> dict[str, str]:
    """Inventory each builtin once. The full loop contains the four moves also seen by the caller."""
    signatures = {}
    for group in ("reader", "loop", "decision", "header", "guards", "disjoint", "fill",
                  "rejections", "writer", "copy", "publication"):
        observation = cast("Record", internal[group])
        for node in cast("list[str]", observation["nodes"]):
            if not node.startswith(("move ", "builtin ")):
                continue
            tag, dest, token, *args = node.split()
            if token in signatures:
                raise ValueError(f"repeated observed packet operation {token}")
            if tag == "move" or group == "guards":
                parameters = [arg.split(":")[1] for arg in args]
                result = dest.split(":")[1] if ":" in dest else parameters[0]
                signature = f"{result}({','.join(parameters)})"
            else:
                signature = args[0]
            signatures[token] = signature
    return signatures


def _sources(manifest: Record) -> dict[str, Record]:
    sources = {}
    for row in packet_clight_dump._records(manifest, "operations"):
        owner = packet_clight_dump._identifier(row, "function_id")
        number = packet_clight_dump._identifier(row, "operation_id")
        token = f"__vos_typed_{owner}_{number}"
        if token in sources or row.get("token") != token or row.get("label") != token + "_site":
            raise ValueError(f"repeated or inconsistent packet operation {token}")
        sources[token] = row
    return sources


def _requirement(row: Record) -> str:
    """Generate a typed row from the observed signature and the exact instruction rule."""
    result, args = packet_clight_binding._signature(cast("str", row["clight_signature"]))
    ef = f'(op "{row["token"]}" {args} {result})'
    if row["primitive"] == "Store8":
        return f"StoreByte {ef}"
    if row["group"] == "publication":
        constructor = "PublishOp"
    elif row["group"] == "rejections" or row["primitive"] == "FieldAddr":
        constructor = "RejectOp"
    else:
        constructor = "Preserve"
    return f"{constructor} {ef} {row['primitive']}"


def observed_coverage(manifest: Record, internal: Record, reports: dict[str, Record]) -> tuple[Record, str]:
    """Check exact coverage of the observed fragment and enumerate the rest of the compiler manifest."""
    signatures = _signatures(internal)
    sources = _sources(manifest)
    rows: list[Record] = []
    for group, field, premise, types in _GROUPS:
        report = reports[group]
        if report.get("external_call_laws_proved") is not False:
            raise ValueError(f"missing conditional status for {group}")
        operations = packet_clight_dump._records(report, field)
        if group == "disjoint":
            # The [proof table](PacketClightDisjoint.v#operations) puts the flag before all field reads.
            operations = sorted(operations, key=lambda op: op["primitive"] != "Move32")
        for op in operations:
            token = cast("str", op.get("token"))
            signature = signatures.pop(token, None)
            source = sources.pop(token, None)
            if source is None or signature is None:
                raise ValueError(f"missing or repeated packet obligation {token}")
            rule = packet_clight_sites.instruction(source)
            owner = premise
            theorem = types
            if group == "publication":
                primitive = packet_clight_publish._operation(manifest, token)["primitive"]
            elif group == "rejections":
                primitive = rule.rejection
            elif group == "copy" and source["function_id"] != 63:
                owner = "implements_payload"
                if rule.rejection == "FieldAddr":
                    primitive = rule.rejection
                    theorem = "local_address_types"
                else:
                    primitive = rule.primitive
                    theorem = "payload_operation_types"
            else:
                primitive = rule.primitive
            if (primitive is None or primitive != op.get("primitive")
                    or canonical_bytes(source["operation"]) != canonical_bytes(op.get("operation"))):
                raise ValueError(f"typed packet operation disagrees with its law for {token}")
            if primitive == "Store8":
                theorem = f"{group}_store_types"
            for key in ("statement_sha256", "theorem_assumptions"):
                if theorem not in cast("Record", report[key]):
                    raise ValueError(f"missing {key} for {theorem}")
            rows.append({
                "token": token, "function_id": source["function_id"], "operation_id": source["operation_id"],
                "operation": source["operation"], "clight_signature": signature, "primitive": primitive,
                "group": group, "type_theorem": theorem, "premise": owner, "trace": "E0",
                "memory": "store" if source["ordered_effects"] == ["memory_write"] else "preserve",
                "implementation_theorem": None, "law_status": "assumed",
            })
    if signatures:
        raise ValueError(f"uncovered packet operations: {sorted(signatures)}")
    stores = sum(row["memory"] == "store" for row in rows)
    if len(rows) != 314 or stores != 31:
        raise ValueError("unexpected packet obligation inventory")
    terms = ";\n    ".join(map(_requirement, rows))
    return {
        "rows": rows, "rows_sha256": json_digest(rows), "assumed": len(rows), "discharged": 0,
        "silent_stores": stores, "silent_preserving": len(rows) - stores,
        "outside_fragment": sorted(sources), "external_call_laws_proved": False,
    }, f"""
Theorem observed_coverage :
  requirements = [{terms}].
Proof. reflexivity. Qed.
"""
