# SPDX-License-Identifier: Apache-2.0
"""Bind the [successful return](PacketClightPublish.v) and both uses of the [slice helper](PacketReject.ml)."""

from pathlib import Path

from toolchain import packet_bundle, packet_clight_binding, packet_clight_dump, packet_clight_fill
from toolchain.hashing import read_bounded, sha256_bytes
from toolchain.jsonutil import canonical_bytes

type Record = dict[str, object]

# The complete preorder includes the symbol, compartment, declarations, typed operands and return.
_NODES = "0aa53cef2edab8d35922fb54221ee3a990601fb98845e1fce8eb1313bb9b4538"
_KINDS = {
    "Ptr": ({"name": "move", "payload_kind": "Cap"}, ["Cap"], ["Cap"], "pure"),
    "Address": ({"name": "address"}, ["Cap"], ["Cap"], "pure"),
    "Offset": ({"name": "advance"}, ["Cap", "I64"], ["Cap"], "pure"),
    "Long": ({"name": "move", "payload_kind": "I64"}, ["I64"], ["I64"], "pure"),
    "LoadFlag": ({"name": "load", "payload_kind": "I32", "extension": "none", "width": 4},
                 ["Cap"], ["I32"], "memory_read"),
    "LoadWord": ({"name": "load", "payload_kind": "I64", "extension": "none", "width": 8},
                 ["Cap"], ["I64"], "memory_read"),
    "StoreFlag": ({"name": "store", "payload_kind": "I32", "width": 4}, ["Cap", "I32"], [], "memory_write"),
    "StoreWord": ({"name": "store", "payload_kind": "I64", "width": 8}, ["Cap", "I64"], [], "memory_write"),
}


def _operation(manifest: Record, token: str) -> Record:
    row, = (op for op in packet_clight_dump._records(manifest, "operations") if op.get("token") == token)
    owner, index = map(int, token.split("_")[-2:])
    if (packet_clight_dump._identifier(row, "function_id") != owner
            or packet_clight_dump._identifier(row, "operation_id") != index):
        raise ValueError(f"wrong publication token owner or index for {token}")
    for kind, (operation, args, results, effect) in _KINDS.items():
        if (canonical_bytes(row.get("operation")) == canonical_bytes(operation)
                and row.get("parameter_kinds") == args and row.get("result_kind") == results
                and row.get("parameter_handle_ids") == [[] for _ in args] and row.get("result_handle_id") == []
                and row.get("ordered_effects") == [effect]):
            return {"token": token, "primitive": kind, "operation": operation}
    raise ValueError(f"unsupported publication operation for {token}")


def observed_equality(raw: bytes, manifest: Record) -> tuple[list[Record], str]:
    if sha256_bytes(raw) != _NODES:
        raise ValueError("internal slice or publication tree changed")
    _, params, temps, *tree = raw.decode("ascii").splitlines()
    ops = [_operation(manifest, row.split()[2]) for row in tree if row.startswith("builtin ")]
    terms = ";\n    ".join(f'("{row["token"]}", {row["primitive"]})' for row in ops)
    rows = iter(tree)
    helper = packet_clight_fill.statement(rows)
    if next(rows) != "publication":
        raise ValueError("missing payload continuation")
    code = packet_clight_fill.statement(rows)
    if list(rows):
        raise ValueError("unexpected trailing statements after publication")
    return ops, f"""
Theorem observed_slice cp :
  slice_fn cp = mkfunction cp Tvoid cc_default
    {packet_clight_binding._declarations(params)} [] {packet_clight_binding._declarations(temps)}
    {helper}.
Proof. reflexivity. Qed.

Theorem observed_publication : publication = {code}.
Proof. reflexivity. Qed.

Theorem observed_publication_ops : pub_ops = [{terms}].
Proof. reflexivity. Qed.
"""


def qualify(work: Path, source: bytes, manifest: Record) -> Record:
    from toolchain import packet_clight
    from toolchain import packet_clight_representation as replay

    with packet_bundle.subject(work / "observed", "packet-publish.txt").open("rb") as stream:
        raw = read_bounded(stream, 32768)
    ops, binding = observed_equality(raw, manifest)
    audit = replay._unit(work, "PacketClightPublish.v", source + binding.encode(), {
        "observed_slice": (), "observed_publication": (), "observed_publication_ops": (),
        "publication_types": packet_clight._USED, "slice_contract": replay._CALL_ASSUMPTIONS,
        "published_result": packet_clight._USED, "success_return": replay._CALL_ASSUMPTIONS,
        "framing_to_success": replay._CALL_ASSUMPTIONS,
    }, ("Econst_long (Int64.repr 4%Z) (Tlong Unsigned", "Econst_long (Int64.repr 5%Z) (Tlong Unsigned",
        "Int64.repr 5"), ("Etempvar 506%positive (Tpointer type_int32s noattr))",
                           "Etempvar 492%positive (Tpointer type_int32s noattr))", "492%positive"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding.encode()),
        "nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw), "additional_operations": ops,
        "shifted_slice_refused": True, "misdirected_freeze_refused": True,
        "slice_execution_proved": True, "publication_from_copy_exit_proved": True,
        "external_call_laws_proved": False,
    }
