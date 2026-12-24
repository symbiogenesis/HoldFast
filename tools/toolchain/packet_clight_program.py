# SPDX-License-Identifier: Apache-2.0
"""Check the [observed functions](PacketProgram.ml) and the [external call model](PacketClightOperations.v)."""

from pathlib import Path
from typing import Final, cast

from toolchain import (
    packet_bundle,
    packet_clight,
    packet_clight_binding,
    packet_clight_dump,
    packet_clight_fill,
)
from toolchain.hashing import read_bounded, sha256_bytes
from toolchain.jsonutil import json_digest

type Record = dict[str, object]

# Pin the entire preorder, including unreachable branches, statement grouping and temporary order.
_PROGRAM: Final = "cbf6a853af224ba70578b018478d986c05704e884c2a5830b0a329d66bbcc09e"
_IDS: Final = (50, 52, 55, 56, 57, 60, 63, 77, 81, 94)
_LAYOUT: Final = "span 1 40 8 #2:u64 #3:u64 #4:u64 #5:i32 #6:i32 #7:i32"


def _instruction(row: Record) -> str:
    """Decode the compiler operation independently of the execution proof's primitive names."""
    operation = cast("Record", row["operation"])
    match operation:
        case {"name": "move", "payload_kind": "Cap"}:
            return "Pointer false"
        case {"name": "address"}:
            return "Pointer true"
        case {"name": "advance"}:
            return "Adjust"
        case {"name": "move", "payload_kind": "I64"}:
            return "Word64"
        case {"name": "move", "payload_kind": "I32"}:
            if row["clight_signature"] == "u8(u8)":
                return "Word32 true"
            if row["clight_signature"] == "i32(i32)":
                return "Word32 false"
        case {"name": ("load" | "store") as name, "width": int(width)} if width in (1, 4, 8):
            chunk = {1: "Mint8unsigned", 4: "Mint32", 8: "Mint64"}[width]
            return f"{'Read' if name == 'load' else 'Write'} {chunk}"
        case _:
            pass
    raise ValueError(f"unmodeled packet operation {row['token']}")


def operations(work: Path, source: bytes, coverage: Record) -> Record:
    """Audit the dispatch table without assuming that the deployed compiler uses this model."""
    from toolchain import packet_clight_representation as replay

    rows = packet_clight_dump._records(coverage, "rows")
    table = {str(row["token"]): _instruction(row) for row in rows}
    if json_digest(rows) != coverage["rows_sha256"] or len(rows) != len(table) or len(table) != 314:
        raise ValueError("packet operations need intact coverage")
    terms = ";\n    ".join(f'("{name}", {code})' for name, code in table.items())
    binding = f"""
Local Open Scope string_scope.
Theorem observed_instructions :
  List.map (fun row => (token row, decode row)) requirements = [{terms}].
Proof. reflexivity. Qed.
""".encode()
    audit = replay._unit(work, "PacketClightOperations.v", source + binding, {
        "typed": packet_clight._USED, "operation_properties": packet_clight._USED,
        "exact_signatures": (), "dispatch_properties": packet_clight._USED, "dispatch_site": packet_clight._USED,
        "dispatch_domain": packet_clight._USED, "dispatch_execution": packet_clight._USED,
        "operation_controls": packet_clight._USED, "observed_instructions": (), "modeled_operations": packet_clight._USED,
        "installed_operations": (*packet_clight._USED, "compcert.common.Events.external_functions_sem"),
    }, ('"__vos_typed_77_1", Pointer true', '"__vos_typed_77_1", Pointer false', "__vos_typed_77_1"),
       ('"__vos_typed_55_11", Write Mint8unsigned', '"__vos_typed_55_11", Write Mint32', "__vos_typed_55_11"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "rows_sha256": coverage["rows_sha256"], "instructions": table, "modeled": len(rows),
        "compcert_properties_proved": True, "evaluator_equivalence_proved": True,
        "external_call_laws_proved": False,
        "local_pointer_move_refused": True, "widened_store_refused": True,
    }


def entry(work: Path, source: bytes) -> Record:
    from toolchain import packet_clight_representation as replay

    audit = replay._unit(work, "PacketClightEntry.v", source, {
        "fresh_arena": packet_clight._USED, "entry_memory": packet_clight._USED,
        "entry_descriptors": packet_clight._USED, "entry_controls": packet_clight._USED,
        "guarded_validator": replay._CALL_ASSUMPTIONS,
    }, ("(280%N, Some 0%N)", "(280%N, Some 1%N)", "Some 1%N"), ("[86; 2; 107", "[87; 2; 107", "Some 87"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "caller_memory_from_history_proved": True,
        "changed_packet_permission_refused": True, "changed_shared_byte_refused": True,
        "installed_caller_proved": False,
    }


def observed_program(raw: bytes, coverage: Record) -> bytes:
    if sha256_bytes(raw) != _PROGRAM:
        raise ValueError("complete packet program differs from the reviewed projection")
    lines = raw.decode("ascii").splitlines()
    builtins = [line.split()[2] for line in lines if line.startswith("builtin ")]
    if sorted(builtins) != sorted(str(row["token"]) for row in packet_clight_dump._records(coverage, "rows")):
        raise ValueError("packet program differs from the operation inventory")
    rows = iter(lines)
    if next(rows) != _LAYOUT:
        raise ValueError("unexpected packet span declaration")
    functions = []
    validator_temps = None
    types = {"void": "Tvoid", **packet_clight_binding._TYPES}
    for ident in _IDS:
        prefix, number, compartment, result = next(rows).split()
        if (prefix, number, compartment) != ("function", str(ident), "48"):
            raise ValueError("unexpected packet function order or compartment")
        params, locals_, temps = (packet_clight_binding._declarations(next(rows)) for _ in range(3))
        if ident == 94:
            validator_temps = temps
        body = packet_clight_fill.statement(rows)
        functions.append(f"({ident}%positive, mkfunction observed_cp {types[result]} cc_default "
                         f"{params} {locals_} {temps} {body})")
    if validator_temps is None or next(rows, None) is not None:
        raise ValueError("unconsumed packet definition")
    definitions = ";\n    ".join(functions)
    return f"""
From Stdlib Require Import Strings.String.
From compcert.cfrontend Require Import Cop.
Require Import PacketClightOperations.
Local Open Scope string_scope.

Definition observed_cp := COMP.pos_to_comp 48%positive.
Definition observed_temps := {validator_temps}.
Definition observed_functions := [{definitions}].

Theorem observed_program :
  validator_functions observed_cp observed_temps = observed_functions.
Proof. reflexivity. Qed.

Theorem observed_disjoint_temps :
  list_disjoint (var_names validator_params) (var_names observed_temps).
Proof.
  destruct (list_disjoint_dec Pos.eq_dec (var_names validator_params) (var_names observed_temps))
    as [good|bad] eqn:checked; [exact good|].
  vm_compute in checked. discriminate.
Qed.

Definition observed_validator (p : Clight.program) args history dst pkt initial k wide
    (link : forall name sg values m v after,
      dispatch name sg (globalenv p) observed_cp values m E0 v after ->
      external_functions_sem name sg (globalenv p) observed_cp values m E0 v after)
    (defs : project (Ctypes.prog_defs p) = List.map internal_def observed_functions)
    (span : In packet_span (Ctypes.prog_types p)) prepared :=
  program_validator p observed_cp observed_temps args history dst pkt initial k wide
    (installed_operations _ _ link) (ltac:(unfold projected_program; now rewrite observed_program))
    (proj1 (span_layout p span)) observed_disjoint_temps prepared.
""".encode()


def program(work: Path, source: bytes, coverage: Record) -> Record:
    from toolchain import packet_clight_representation as replay

    with packet_bundle.subject(work / "observed", "packet-program.txt").open("rb") as stream:
        raw = read_bounded(stream, 32768)
    binding = observed_program(raw, coverage)
    audit = replay._unit(work, "PacketClightProgram.v", source + binding, {
        "program_lookup": replay._POINTER, "span_size": replay._POINTER, "span_layout": packet_clight._USED,
        "projection_controls": replay._POINTER, "program_validator": replay._CALL_ASSUMPTIONS,
        "observed_program": (), "observed_disjoint_temps": (), "observed_validator": replay._CALL_ASSUMPTIONS,
    }, ("(53%positive, other)", "(52%positive, other)", "(52%positive, other)"),
       ("Layout.WritePermissionField => 7%positive", "Layout.WritePermissionField => 6%positive",
        "member_id Layout.WritePermissionField"),
       ("Scall (Some 128%positive) (Evar 81%positive", "Scall (Some 128%positive) (Evar 50%positive",
        "observed_functions"),
       ("(Sset 74%positive (Ecast (Etempvar 409%positive (Tint I8 Unsigned noattr)) (Tlong Unsigned noattr)))",
        "(Ssequence Sskip (Sset 74%positive (Ecast (Etempvar 409%positive (Tint I8 Unsigned noattr)) "
        "(Tlong Unsigned noattr))))", "observed_functions"))
    return {
        **audit, "proof_source_sha256": sha256_bytes(source), "binding_sha256": sha256_bytes(binding),
        "nodes": raw.decode("ascii").splitlines(), "nodes_sha256": sha256_bytes(raw),
        "function_ids": list(_IDS), "compartment": 48, "rows_sha256": coverage["rows_sha256"],
        "complete_function_equality_proved": True, "span_layout_proved": True,
        "shadowed_definition_refused": True, "wrong_permission_member_refused": True,
        "redirected_checksum_refused": True, "inserted_statement_refused": True,
        "qualified_compiler_correspondence_proved": False,
    }
