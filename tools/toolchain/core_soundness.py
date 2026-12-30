# SPDX-License-Identifier: Apache-2.0
"""Synchronous core judgment checker and Gallina compiler (Q25as)."""

from __future__ import annotations

import argparse
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Literal, cast

from toolchain import rocq_cache, solver_ledger

type Phase = Literal["PhaseRuntime", "PhaseSpec", "PhaseProof"]
type AuthKind = Literal[
    "AuthMemoryLoan",
    "AuthCapability",
    "AuthEffect",
    "AuthSecurity",
    "AuthBudget",
]
type InitState = Literal["Uninit", "Init"]
type OwnerMode = Literal["OwnerOwned", "OwnerSuspended", "OwnerShared"]
type ExitKind = Literal[
    "ExitNormal",
    "ExitResultErr",
    "ExitReturnedLoan",
    "ExitBreak",
    "ExitContinue",
]
type StepKind = Literal[
    "write",
    "read",
    "inline_proof",
    "acquire_loan",
    "close_loan",
    "call",
    "snapshot",
    "assert_current_fact",
    "assert_snapshot_fact",
    "exit",
    "branch",
]

_VALID_PHASES: frozenset[str] = frozenset({"PhaseRuntime", "PhaseSpec", "PhaseProof"})
_ERASED_STEPS = frozenset({"inline_proof", "snapshot", "assert_current_fact", "assert_snapshot_fact"})
_VALID_STEPS = _ERASED_STEPS | {"write", "read", "call", "acquire_loan", "close_loan", "exit", "branch"}
_VALID_AUTHS: frozenset[str] = frozenset({
    "AuthMemoryLoan",
    "AuthCapability",
    "AuthEffect",
    "AuthSecurity",
    "AuthBudget",
})
_VALID_EXITS: frozenset[str] = frozenset({
    "ExitNormal",
    "ExitResultErr",
    "ExitReturnedLoan",
    "ExitBreak",
    "ExitContinue",
})


@dataclass(frozen=True)
class CoreStep:
    """One synchronous core operation or logical/proof step."""

    label: str
    kind: StepKind
    loc: int = 0
    value: int = 0
    phase: Phase = "PhaseRuntime"
    proof_id: int = 0
    post_ok: bool = True
    claims_init_loc: int | None = None
    loan_id: int = 0
    parent: int = 0
    shared: bool = False
    local: bool = True
    duty_id: int = 0
    op_id: int = 0
    required_auth: AuthKind = "AuthEffect"
    op_reads: tuple[int, ...] = ()
    op_writes: tuple[int, ...] = ()
    snap_id: int = 0
    expected_value: int = 0
    exit_kind: ExitKind = "ExitNormal"
    exit_code: int = 0
    returned_loan_id: int | None = None
    skip_cleanup: bool = False
    cond: bool = True
    then_steps: tuple[CoreStep, ...] = ()
    else_steps: tuple[CoreStep, ...] = ()


@dataclass(frozen=True)
class CoreProgram:
    """Structured synchronous core program and resource/effect contract."""

    name: str
    initial_store: dict[int, int]
    initial_init: dict[int, InitState]
    held_auths: tuple[AuthKind, ...]
    declared_reads: tuple[int, ...] = ()
    declared_writes: tuple[int, ...] = ()
    declared_calls: tuple[int, ...] = ()
    required_init_locs: tuple[int, ...] = ()
    expected_exit: ExitKind = "ExitNormal"
    initial_owners: dict[int, OwnerMode] | None = None
    steps: tuple[CoreStep, ...] = ()


@dataclass(frozen=True)
class _LoanState:
    loan_id: int
    parent: int
    shared: bool
    local: bool
    active: bool
    duty_id: int


@dataclass(frozen=True)
class CoreVerdict:
    """Result of checking a synchronous core program and compiling its Gallina evidence."""

    name: str
    accepted: bool
    exit_kind: ExitKind
    error_code: int | None
    actual_reads: tuple[int, ...]
    actual_writes: tuple[int, ...]
    actual_calls: tuple[int, ...]
    final_store: dict[int, int]
    final_init: dict[int, InitState]
    final_owners: dict[int, OwnerMode]
    active_loans: tuple[int, ...]
    remaining_duties: tuple[int, ...]
    emitted_gallina: str
    errors: tuple[str, ...]
    result_type: str | None = None

    def as_dict(self) -> dict[str, object]:
        return {
            "name": self.name,
            "accepted": self.accepted,
            "exit_kind": self.exit_kind,
            "error_code": self.error_code,
            "actual_reads": list(self.actual_reads),
            "actual_writes": list(self.actual_writes),
            "actual_calls": list(self.actual_calls),
            "final_store": {str(k): v for k, v in sorted(self.final_store.items())},
            "final_init": {str(k): v for k, v in sorted(self.final_init.items())},
            "final_owners": {str(k): v for k, v in sorted(self.final_owners.items())},
            "active_loans": list(self.active_loans),
            "remaining_duties": list(self.remaining_duties),
            "emitted_gallina": self.emitted_gallina,
            "errors": list(self.errors),
        }


@dataclass(frozen=True)
class _CompiledUnit:
    cmd_expr: str
    eff_expr: str
    step_tactics: tuple[str, ...]


def _render_bool(flag: bool) -> str:
    return "true" if flag else "false"


def _render_nat_list(items: Sequence[int]) -> str:
    if not items:
        return "[]"
    return "[" + "; ".join(str(x) for x in items) + "]"


def _render_store(store: dict[int, int]) -> str:
    if not store:
        return "[]"
    return "[" + "; ".join(f"({k}, {v})" for k, v in sorted(store.items())) + "]"


def _render_init_map(init_map: dict[int, InitState]) -> str:
    if not init_map:
        return "[]"
    return "[" + "; ".join(f"({k}, SyncCore.{v})" for k, v in sorted(init_map.items())) + "]"


def _render_owner_map(owners: dict[int, OwnerMode]) -> str:
    if not owners:
        return "[]"
    return "[" + "; ".join(f"({k}, SyncCore.{v})" for k, v in sorted(owners.items())) + "]"


def _render_loans(loans: Sequence[_LoanState]) -> str:
    if not loans:
        return "[]"
    entries = [
        f"(SyncCore.mkLoan {ln.loan_id} {ln.parent} {_render_bool(ln.shared)} "
        f"{_render_bool(ln.local)} {_render_bool(ln.active)} {ln.duty_id})"
        for ln in loans
    ]
    return "[" + "; ".join(entries) + "]"


def _render_delta(
    init_map: dict[int, InitState],
    owners: dict[int, OwnerMode],
    loans: Sequence[_LoanState],
    duties: Sequence[int],
) -> str:
    return (
        f"(SyncCore.mkDelta {_render_init_map(init_map)} {_render_owner_map(owners)} "
        f"{_render_loans(loans)} {_render_nat_list(duties)})"
    )


def _sanitize_gallina_identifier(raw: str) -> str:
    cleaned = "".join(ch if (ch.isalnum() or ch == "_") else "_" for ch in raw)
    if not cleaned or cleaned[0].isdigit():
        return f"P_{cleaned}"
    return cleaned


def _packet_caller_proof(
    programs: Mapping[str, tuple[str, str]], outcomes: Mapping[str, str], annotated: str,
) -> str:
    """Join each generated exit's result and permissions to the authored caller law."""
    imports = []
    branches = []
    for name, (unit, module) in programs.items():
        if name == annotated:
            continue
        imports.append(unit)
        path = f"{unit}.{module}"
        branches.append(
            f"  | PacketExitModel.{outcomes[name]} => PacketCaller.project "
            f"{path}.prog_sig {path}.prog_st0 {path}.prog_d0 {path}.prog_cmd"
        )
    return "\n".join([
        f"Require Import packet_authored_core packet_caller {' '.join(imports)}.",
        "Import PacketAuthoredCore.",
        "Definition modeled_resources (exit : AuthoredExit) :=",
        "  match PacketCaller.outcome exit with",
        *branches,
        "  end.",
        "Theorem packet_model_resources : forall exit,",
        "  modeled_resources exit = Some (PacketCaller.resources exit).",
        "Proof. intros []; reflexivity. Qed.",
        "Theorem packet_generated_caller : forall m inp before,",
        "  erase_proof_steps (core_steps m) = canonical_runtime_steps ->",
        "  match modeled_resources (classifier_exit inp) with",
        "  | Some result => PacketCaller.caller_actions (eval_authored_core m inp) inp before result",
        "  | None => False",
        "  end.",
        "Proof.",
        "  intros m inp before canonical. rewrite packet_model_resources.",
        "  exact (proj2 (proj2 (PacketCaller.authored_caller_restoration m inp before canonical))).",
        "Qed.",
        "",
    ])


class CoreSoundnessChecker:
    """Validates synchronous core judgments and compiles accepted programs to Rocq Gallina."""

    def verify_program(self, program: CoreProgram) -> CoreVerdict:
        errors: list[str] = []
        if not program.name.strip():
            errors.append("program name must be nonempty")
        errors.extend(
            f"unknown authority kind: {auth}"
            for auth in program.held_auths
            if auth not in _VALID_AUTHS
        )
        if program.expected_exit not in _VALID_EXITS:
            errors.append(f"unknown expected exit kind: {program.expected_exit}")

        store: dict[int, int] = dict(program.initial_store)
        init_map: dict[int, InitState] = dict(program.initial_init)
        owners: dict[int, OwnerMode] = (
            dict(program.initial_owners)
            if program.initial_owners is not None
            else dict.fromkeys(sorted(set(store) | set(init_map)), cast("OwnerMode", "OwnerOwned"))
        )
        loans: list[_LoanState] = []
        duties: list[int] = []
        errors.extend(
            f"initialized location {loc} has no stored value"
            for loc, state in init_map.items() if state == "Init" and loc not in store
        )
        current_facts = {loc: value for loc, value in store.items() if init_map.get(loc) == "Init"}
        snapshots: dict[int, tuple[int, int]] = {}
        actual_reads: list[int] = []
        actual_writes: list[int] = []
        actual_calls: list[int] = []
        sig_ops: dict[int, tuple[AuthKind, tuple[int, ...], tuple[int, ...]]] = {}
        held = set(program.held_auths)
        decl_reads = set(program.declared_reads)
        decl_writes = set(program.declared_writes)
        decl_calls = set(program.declared_calls)

        exit_kind: ExitKind = "ExitNormal"
        error_code: int | None = None
        exited = False
        compiled_units: list[tuple[str, str, str, ExitKind, str, str]] = []
        returnable_ids: set[int] = set()

        def has_only_shared_loans(parent: int) -> bool:
            active = [ln for ln in loans if ln.active and ln.parent == parent]
            return bool(active) and all(ln.shared for ln in active)

        def readable(step: CoreStep) -> bool:
            loc = step.loc
            owner = owners.get(loc)
            if "AuthMemoryLoan" not in held:
                errors.append(f"{step.label}: missing AuthMemoryLoan authority for read of location {loc}")
            elif owner not in ("OwnerOwned", "OwnerShared") and not (
                owner == "OwnerSuspended" and has_only_shared_loans(loc)
            ):
                errors.append(f"{step.label}: owner cannot read location {loc}")
            elif init_map.get(loc) != "Init":
                errors.append(f"{step.label}: cannot read Uninit location {loc}")
            elif loc not in store:
                errors.append(f"{step.label}: cannot read unallocated location {loc}")
            elif loc not in decl_reads:
                errors.append(f"{step.label}: undeclared read effect on location {loc}")
            else:
                return True
            return False

        def close_local_loans_and_duties() -> None:
            nonlocal loans
            for ln in loans:
                if ln.duty_id not in duties:
                    errors.append(f"missing linear restoration duty {ln.duty_id} for local loan {ln.loan_id}")
                else:
                    duties.remove(ln.duty_id)
                owners[ln.parent] = "OwnerOwned"
            loans = []

        def run_steps(steps: tuple[CoreStep, ...]) -> None:
            nonlocal exit_kind, error_code, exited, loans, duties
            for step in steps:
                if exited:
                    continue
                if step.phase not in _VALID_PHASES:
                    errors.append(f"{step.label}: unknown phase {step.phase}")
                    continue
                if step.kind not in _VALID_STEPS:
                    errors.append(f"{step.label}: unknown step kind {step.kind}")
                    continue
                if step.phase != "PhaseRuntime" and step.kind not in _ERASED_STEPS:
                    errors.append(f"{step.label}: {step.phase} block cannot execute runtime {step.kind}")
                    continue

                if step.kind == "branch":
                    chosen = step.then_steps if step.cond else step.else_steps
                    run_steps(chosen)
                    continue

                if step.kind == "inline_proof":
                    d_term = _render_delta(init_map, owners, loans, duties)
                    tac = "apply SyncCore.CJ_InlineProof; cbn; split; reflexivity."
                    compiled_units.append((
                        f"(SyncCore.CInlineProof {step.proof_id} {_render_bool(step.post_ok)})",
                        "SyncCore.eff_empty",
                        d_term,
                        "ExitNormal",
                        tac,
                        "SyncCore.TyUnit",
                    ))
                    continue

                if step.kind == "snapshot":
                    if not readable(step):
                        continue
                    if step.snap_id in snapshots:
                        errors.append(f"{step.label}: duplicate snapshot {step.snap_id}")
                    elif step.loc not in current_facts:
                        errors.append(f"{step.label}: unknown current content at location {step.loc}")
                    else:
                        snapshots[step.snap_id] = (step.loc, current_facts[step.loc])
                    continue

                if step.kind == "assert_current_fact":
                    if not readable(step):
                        continue
                    actual = current_facts.get(step.loc)
                    if actual is None or actual != step.expected_value:
                        errors.append(
                            f"{step.label}: stale or invalid current-content fact for location {step.loc} "
                            f"(expected {step.expected_value}, current is {actual})"
                        )
                    continue

                if step.kind == "assert_snapshot_fact":
                    snap = snapshots.get(step.snap_id)
                    if snap != (step.loc, step.expected_value):
                        errors.append(
                            f"{step.label}: invalid historical snapshot {step.snap_id} for location {step.loc}"
                        )
                    continue

                if step.kind == "write":
                    if "AuthMemoryLoan" not in held:
                        errors.append(
                            f"{step.label}: missing AuthMemoryLoan authority for write to location {step.loc} "
                            f"(held {sorted(held)} cannot discharge AuthMemoryLoan)"
                        )
                        continue
                    if "AuthEffect" not in held:
                        errors.append(
                            f"{step.label}: missing AuthEffect authority for write to location {step.loc}"
                        )
                        continue
                    if owners.get(step.loc) != "OwnerOwned":
                        errors.append(
                            f"{step.label}: cannot write location {step.loc} without exclusive access "
                            f"(parent is {owners.get(step.loc, 'absent').removeprefix('Owner').lower()})"
                        )
                        continue
                    if step.loc not in decl_writes:
                        errors.append(
                            f"{step.label}: undeclared write effect on location {step.loc}"
                        )
                        continue
                    store[step.loc] = step.value
                    init_map[step.loc] = "Init"
                    current_facts[step.loc] = step.value
                    actual_writes.append(step.loc)
                    d_term = _render_delta(init_map, owners, loans, duties)
                    tac = (
                        "apply SyncCore.CJ_Write; "
                        "[(exact (proj1 (SyncCore.can_discharge_reflect SyncCore.AuthMemoryLoan (SyncCore.gam_auths prog_gam)) eq_refl)) "
                        "| (exact (proj1 (SyncCore.can_discharge_reflect SyncCore.AuthEffect (SyncCore.gam_auths prog_gam)) eq_refl)) "
                        "| reflexivity "
                        "| cbn; split; reflexivity]."
                    )
                    compiled_units.append((
                        f"(SyncCore.CWrite {step.loc} (SyncCore.VNat {step.value}))",
                        f"(SyncCore.eff_write {step.loc})",
                        d_term,
                        "ExitNormal",
                        tac,
                        "SyncCore.TyUnit",
                    ))
                    continue

                if step.kind == "read":
                    if not readable(step):
                        continue
                    actual_reads.append(step.loc)
                    d_term = _render_delta(init_map, owners, loans, duties)
                    tac = (
                        "apply SyncCore.CJ_Read; "
                        "[(exact (proj1 (SyncCore.can_discharge_reflect SyncCore.AuthMemoryLoan (SyncCore.gam_auths prog_gam)) eq_refl)) "
                        "| reflexivity "
                        "| reflexivity "
                        "| cbn; split; reflexivity]."
                    )
                    compiled_units.append((
                        f"(SyncCore.CRead {step.loc})",
                        f"(SyncCore.eff_read {step.loc})",
                        d_term,
                        "ExitNormal",
                        tac,
                        "SyncCore.TyNat",
                    ))
                    continue

                if step.kind == "call":
                    if step.required_auth not in _VALID_AUTHS:
                        errors.append(f"{step.label}: unknown required authority {step.required_auth}")
                        continue
                    if step.required_auth not in held:
                        errors.append(
                            f"{step.label}: kinded authority failure — held {sorted(held)} "
                            f"cannot discharge required {step.required_auth}"
                        )
                        continue
                    if "AuthEffect" not in held:
                        errors.append(
                            f"{step.label}: missing AuthEffect authority for call {step.op_id}"
                        )
                        continue
                    if step.op_id not in decl_calls:
                        errors.append(f"{step.label}: undeclared call effect on op {step.op_id}")
                        continue
                    signature = (step.required_auth, step.op_reads, step.op_writes)
                    if sig_ops.setdefault(step.op_id, signature) != signature:
                        errors.append(f"{step.label}: inconsistent signature for call {step.op_id}")
                        continue
                    for r in step.op_reads:
                        if r not in decl_reads:
                            errors.append(f"{step.label}: undeclared read effect {r} from call {step.op_id}")
                        else:
                            actual_reads.append(r)
                    for w in step.op_writes:
                        if w not in decl_writes:
                            errors.append(f"{step.label}: undeclared write effect {w} from call {step.op_id}")
                        else:
                            actual_writes.append(w)
                            current_facts.pop(w, None)
                    actual_calls.append(step.op_id)
                    d_term = _render_delta(init_map, owners, loans, duties)
                    op_eff_expr = (
                        f"(SyncCore.mkEffects {_render_nat_list(step.op_reads)} "
                        f"{_render_nat_list(step.op_writes)} [])"
                    )
                    tac = (
                        f"apply SyncCore.CJ_Call with (op_eff := {op_eff_expr}); "
                        f"[reflexivity "
                        f"| (exact (proj1 (SyncCore.can_discharge_reflect SyncCore.{step.required_auth} (SyncCore.gam_auths prog_gam)) eq_refl)) "
                        f"| (exact (proj1 (SyncCore.can_discharge_reflect SyncCore.AuthEffect (SyncCore.gam_auths prog_gam)) eq_refl)) "
                        f"| cbn; split; reflexivity]."
                    )
                    compiled_units.append((
                        f"(SyncCore.CCall {step.op_id} SyncCore.{step.required_auth})",
                        f"(SyncCore.eff_union (SyncCore.eff_call {step.op_id}) {op_eff_expr})",
                        d_term,
                        "ExitNormal",
                        tac,
                        "SyncCore.TyUnit",
                    ))
                    continue

                if step.kind == "acquire_loan":
                    if any(ln.active and ln.loan_id == step.loan_id for ln in loans):
                        errors.append(f"{step.label}: duplicate active loan id {step.loan_id}")
                        continue
                    if step.duty_id in duties:
                        errors.append(f"{step.label}: duplicate active restoration duty {step.duty_id}")
                        continue
                    if not step.local and not step.shared:
                        errors.append(f"{step.label}: non-local escaping loan {step.loan_id} must be shared")
                        continue
                    if not (owners.get(step.parent) == "OwnerOwned"
                            or (owners.get(step.parent) == "OwnerSuspended"
                                and step.shared and has_only_shared_loans(step.parent))):
                        errors.append(f"{step.label}: unavailable parent owner {step.parent} for loan {step.loan_id}")
                        continue
                    if not step.local:
                        returnable_ids.add(step.loan_id)
                    ln = _LoanState(step.loan_id, step.parent, step.shared, True, True, step.duty_id)
                    loans.insert(0, ln)
                    duties.insert(0, step.duty_id)
                    owners[step.parent] = "OwnerSuspended"
                    ln_term = (
                        f"(SyncCore.mkLoan {ln.loan_id} {ln.parent} {_render_bool(ln.shared)} "
                        f"true true {ln.duty_id})"
                    )
                    d_term = _render_delta(init_map, owners, loans, duties)
                    compiled_units.append((
                        f"(SyncCore.CAcquireLoan {ln_term})",
                        "SyncCore.eff_empty",
                        d_term,
                        "ExitNormal",
                        "apply SyncCore.CJ_AcquireLoan; [reflexivity | cbn; split; reflexivity].",
                        "SyncCore.TyUnit",
                    ))
                    continue

                if step.kind == "close_loan":
                    found_idx = next(
                        (i for i, ln in enumerate(loans) if ln.active and ln.loan_id == step.loan_id),
                        None,
                    )
                    if found_idx is None:
                        errors.append(f"{step.label}: cannot close unknown or inactive loan {step.loan_id}")
                        continue
                    closed = loans.pop(found_idx)
                    returnable_ids.discard(closed.loan_id)
                    if closed.duty_id not in duties:
                        errors.append(
                            f"{step.label}: restoration duty {closed.duty_id} already consumed or missing"
                        )
                        continue
                    duties.remove(closed.duty_id)
                    if owners.get(closed.parent) == "OwnerSuspended" and not any(
                        ln.active and ln.parent == closed.parent for ln in loans
                    ):
                        owners[closed.parent] = "OwnerOwned"
                    d_term = _render_delta(init_map, owners, loans, duties)
                    compiled_units.append((
                        f"(SyncCore.CCloseLoan {step.loan_id})",
                        "SyncCore.eff_empty",
                        d_term,
                        "ExitNormal",
                        "apply SyncCore.CJ_CloseLoan with (d' := " + d_term + "); [reflexivity | cbn; split; reflexivity].",
                        "SyncCore.TyUnit",
                    ))
                    continue

                # step.kind == "exit"
                if step.exit_kind not in _VALID_EXITS:
                    errors.append(f"{step.label}: unknown exit kind {step.exit_kind}")
                    continue
                exit_kind = step.exit_kind
                exited = True
                if step.skip_cleanup:
                    active_local = [ln.loan_id for ln in loans if ln.active and ln.local]
                    if active_local or duties:
                        errors.append(
                            f"{step.label}: leaked local loan(s) {active_local} / duties {duties} on {step.exit_kind}"
                        )
                        continue

                if step.exit_kind == "ExitReturnedLoan":
                    target_ret = next(
                        (
                            ln
                            for ln in loans
                            if ln.active
                            and ln.loan_id in returnable_ids
                            and ln.shared
                            and (step.returned_loan_id is None or ln.loan_id == step.returned_loan_id)
                        ),
                        None,
                    )
                    if target_ret is None:
                        errors.append(f"{step.label}: ExitReturnedLoan requires an active shared escaping loan")
                        continue
                    loans.remove(target_ret)
                    duties.remove(target_ret.duty_id)
                    close_local_loans_and_duties()
                    loans = [replace(target_ret, local=False)]
                    duties.insert(0, target_ret.duty_id)
                    owners[target_ret.parent] = "OwnerSuspended"
                    d_term = _render_delta(init_map, owners, loans, duties)
                    tac = (
                        f"apply SyncCore.CJ_ReturnLoan with (d' := {d_term}); "
                        "[reflexivity | cbn; split; reflexivity]."
                    )
                    compiled_units.append((
                        f"(SyncCore.CReturnLoan {target_ret.loan_id})",
                        "SyncCore.eff_empty",
                        d_term,
                        "ExitReturnedLoan",
                        tac,
                        f"(SyncCore.TyView {target_ret.parent})",
                    ))
                elif step.exit_kind in ("ExitResultErr", "ExitBreak", "ExitContinue"):
                    close_local_loans_and_duties()
                    d_term = _render_delta(init_map, owners, loans, duties)
                    if step.exit_kind == "ExitResultErr":
                        error_code = step.exit_code
                        cmd_s = f"(SyncCore.CErr {step.exit_code})"
                        ctor = "SyncCore.CJ_Err"
                        exit_ty = "SyncCore.TyNat"
                    elif step.exit_kind == "ExitBreak":
                        cmd_s = "SyncCore.CBreak"
                        ctor = "SyncCore.CJ_Break"
                        exit_ty = "SyncCore.TyUnit"
                    else:
                        cmd_s = "SyncCore.CContinue"
                        ctor = "SyncCore.CJ_Continue"
                        exit_ty = "SyncCore.TyUnit"
                    tac = f"apply {ctor} with (d' := {d_term}); [reflexivity | cbn; split; reflexivity]."
                    compiled_units.append((cmd_s, "SyncCore.eff_empty", d_term, step.exit_kind, tac, exit_ty))
                else:
                    # ExitNormal explicit exit
                    active_local = [ln.loan_id for ln in loans if ln.active and ln.local]
                    if active_local or duties:
                        errors.append(
                            f"{step.label}: unclosed local loan(s) {active_local} / duties {duties} at ExitNormal"
                        )
                    d_term = _render_delta(init_map, owners, loans, duties)
                    compiled_units.append((
                        "SyncCore.CNoop",
                        "SyncCore.eff_empty",
                        d_term,
                        "ExitNormal",
                        "apply SyncCore.CJ_Noop; cbn; split; reflexivity.",
                        "SyncCore.TyUnit",
                    ))

        run_steps(program.steps)

        if exit_kind != program.expected_exit:
            errors.append(
                f"{program.name}: expected exit {program.expected_exit}, observed {exit_kind}"
            )

        if exit_kind != "ExitReturnedLoan":
            leaked_local = [ln.loan_id for ln in loans if ln.active and ln.local]
            if leaked_local or duties:
                errors.append(
                    f"{program.name}: leaked active local loans {leaked_local} or duties {duties} at exit {exit_kind}"
                )

        errors.extend(
            f"{program.name}: out parameter location {req_loc} remains Uninit "
            f"(erased PhaseProof blocks cannot establish runtime Init)"
            for req_loc in program.required_init_locs
            if init_map.get(req_loc, "Uninit") != "Init"
        )

        if errors:
            return CoreVerdict(
                name=program.name,
                accepted=False,
                exit_kind=exit_kind,
                error_code=error_code,
                actual_reads=tuple(actual_reads),
                actual_writes=tuple(actual_writes),
                actual_calls=tuple(actual_calls),
                final_store=store,
                final_init=init_map,
                final_owners=owners,
                active_loans=tuple(ln.loan_id for ln in loans if ln.active),
                remaining_duties=tuple(duties),
                emitted_gallina="",
                errors=tuple(errors),
            )

        gallina = self._compile_program_to_rocq(
            program=program,
            sig_ops=sig_ops,
            compiled_units=compiled_units,
            final_exit=exit_kind,
            final_init=init_map,
            final_owners=owners,
            final_loans=loans,
            final_duties=duties,
        )
        return CoreVerdict(
            name=program.name,
            accepted=True,
            exit_kind=exit_kind,
            error_code=error_code,
            actual_reads=tuple(actual_reads),
            actual_writes=tuple(actual_writes),
            actual_calls=tuple(actual_calls),
            final_store=store,
            final_init=init_map,
            final_owners=owners,
            active_loans=tuple(ln.loan_id for ln in loans if ln.active),
            remaining_duties=tuple(duties),
            emitted_gallina=gallina,
            errors=(),
            result_type=compiled_units[-1][5] if compiled_units else "SyncCore.TyUnit",
        )

    def check_proof_erasure_equivalence(
        self, prog_a: CoreProgram, prog_b: CoreProgram
    ) -> tuple[bool, str]:
        """Check that proof erasure preserves the runtime program and its observed state."""
        return self._compare_erasure(prog_a, self.verify_program(prog_a), prog_b, self.verify_program(prog_b))

    @staticmethod
    def _compare_erasure(
        prog_a: CoreProgram, verdict_a: CoreVerdict, prog_b: CoreProgram, verdict_b: CoreVerdict,
    ) -> tuple[bool, str]:
        def runtime_steps(steps: tuple[CoreStep, ...]) -> tuple[CoreStep, ...]:
            return tuple(
                replace(
                    step, label="", then_steps=runtime_steps(step.then_steps), else_steps=runtime_steps(step.else_steps),
                )
                for step in steps
                if step.kind not in _ERASED_STEPS
            )

        if not verdict_a.accepted or not verdict_b.accepted:
            return (False, "both programs must be well-typed before erasure comparison")
        if replace(prog_a, name="", steps=runtime_steps(prog_a.steps)) != replace(
            prog_b, name="", steps=runtime_steps(prog_b.steps),
        ):
            return (False, "erased runtime programs differ")
        same_runtime = (
            verdict_a.exit_kind == verdict_b.exit_kind
            and verdict_a.result_type == verdict_b.result_type
            and verdict_a.error_code == verdict_b.error_code
            and verdict_a.final_store == verdict_b.final_store
            and verdict_a.final_init == verdict_b.final_init
            and verdict_a.final_owners == verdict_b.final_owners
            and verdict_a.active_loans == verdict_b.active_loans
            and verdict_a.remaining_duties == verdict_b.remaining_duties
        )
        if not same_runtime:
            return (False, "swapping proof terms altered runtime outcome")
        return (True, "erased runtime program, exit, store, and Delta match")

    def verify_in_rocq(
        self, verdicts: Sequence[CoreVerdict], *, packet_outcomes: Mapping[str, str] | None = None,
        packet_erasure_pair: tuple[str, str] | None = None,
    ) -> tuple[str, ...]:
        """Compile emitted Gallina modules with sync_core.v and audit via Print Assumptions + rocqchk."""
        accepted_verdicts = [v for v in verdicts if v.accepted]
        if not accepted_verdicts:
            raise ValueError("verify_in_rocq requires at least one accepted CoreVerdict")

        rocq_dir = Path(__file__).resolve().parents[1] / "rocq"
        sync_core_bytes = (rocq_dir / "sync_core.v").read_bytes()
        units: list[tuple[str, bytes]] = [("sync_core.v", sync_core_bytes)]
        unit_names = ["sync_core"]
        program_units: dict[str, tuple[str, str]] = {}
        theorem_refs = [] if packet_outcomes is None else [
            "SyncCore.transferred_loan_caller_write", "SyncCore.transferred_view_caller_read",
            "SyncCore.transferred_view_caller_sequence",
        ]

        for idx, verdict in enumerate(accepted_verdicts, start=1):
            solver_ledger.check_kernel_profile(verdict.emitted_gallina)
            if solver_ledger.ledger(verdict.emitted_gallina):
                raise ValueError(f"emitted Gallina for {verdict.name} declared solver axioms")
            unit_stem = f"sync_core_prog_{idx}"
            unit_names.append(unit_stem)
            mod_name = f"SyncCoreProg_{_sanitize_gallina_identifier(verdict.name)}"
            program_units[verdict.name] = unit_stem, mod_name
            theorem_refs.append(f"{mod_name}.prog_sound")
            gallina = verdict.emitted_gallina
            if packet_outcomes is not None:
                outcome = packet_outcomes[verdict.name]
                gallina += (
                    f"Import {mod_name}.\n"
                    f"Theorem packet_exit_observed : PacketExitModel.observes PacketExitModel.{outcome} "
                    "prog_sig prog_st0 prog_d0 prog_cmd.\n"
                    "Proof. repeat (first [ progress intros | split ]); reflexivity. Qed.\n"
                )
                theorem_refs.append(f"{unit_stem}.packet_exit_observed")
            units.append((f"{unit_stem}.v", gallina.encode("utf-8")))

        if packet_erasure_pair is not None:
            if (len(program_units) != len(accepted_verdicts) or packet_erasure_pair[0] == packet_erasure_pair[1]
                    or any(name not in program_units for name in packet_erasure_pair)):
                raise ValueError("packet erasure requires two distinct, uniquely named accepted programs")
            clean_unit, clean_module = program_units[packet_erasure_pair[0]]
            annotated_unit, annotated_module = program_units[packet_erasure_pair[1]]
            comparison = (
                f"Require Import sync_core {clean_unit} {annotated_unit}.\n"
                f"Module Original := {clean_unit}.{clean_module}.\n"
                f"Module Annotated := {annotated_unit}.{annotated_module}.\n"
                "Theorem packet_runtime_equal : forall sig st d,\n"
                "  SyncCore.eval_cmd sig st d Original.prog_cmd = SyncCore.eval_cmd sig st d Annotated.prog_cmd.\n"
                "Proof. intros. apply SyncCore.phase_separation_proof_erasure. reflexivity. Qed.\n"
            )
            if packet_outcomes is not None:
                for stem in ("packet_span_layout", "packet_authored_core", "packet_caller"):
                    filename = f"{stem}.v"
                    units.append((filename, (rocq_dir / filename).read_bytes()))
                    unit_names.append(stem)
                comparison += _packet_caller_proof(program_units, packet_outcomes, packet_erasure_pair[1])
                theorem_refs.extend((
                    "PacketCaller.authored_caller_restoration", "packet_core_erasure.packet_model_resources",
                    "packet_core_erasure.packet_generated_caller",
                ))
            units.append(("packet_core_erasure.v", comparison.encode("utf-8")))
            unit_names.append("packet_core_erasure")
            theorem_refs.extend(("SyncCore.proof_only_prefix_erasure", "packet_core_erasure.packet_runtime_equal"))

        reported_axioms, _, _ = rocq_cache.verify_gallina_units(
            units,
            audit_imports=unit_names,
            theorem_refs=theorem_refs,
            module_name="SyncCoreProg_Compiled",
            audit_filename="AuditSyncCore.v",
            prefix="holdfast-sync-core-",
        )
        if reported_axioms:
            raise RuntimeError(f"rocqchk reported unexpected axioms: {reported_axioms}")
        return tuple(unit_names)

    def _compile_program_to_rocq(
        self,
        *,
        program: CoreProgram,
        sig_ops: dict[int, tuple[AuthKind, tuple[int, ...], tuple[int, ...]]],
        compiled_units: Sequence[tuple[str, str, str, ExitKind, str, str]],
        final_exit: ExitKind,
        final_init: dict[int, InitState],
        final_owners: dict[int, OwnerMode],
        final_loans: Sequence[_LoanState],
        final_duties: Sequence[int],
    ) -> str:
        mod_name = f"SyncCoreProg_{_sanitize_gallina_identifier(program.name)}"
        init_owners = (
            program.initial_owners
            if program.initial_owners is not None
            else {loc: cast("OwnerMode", "OwnerOwned") for loc in sorted(set(program.initial_store) | set(program.initial_init))}
        )
        sig_entries = [
            f"({op}, (SyncCore.{auth}, SyncCore.mkEffects {_render_nat_list(rds)} {_render_nat_list(wrs)} []))"
            for op, (auth, rds, wrs) in sorted(sig_ops.items())
        ]
        sig_expr = "SyncCore.mkSigma [" + "; ".join(sig_entries) + "]"
        auths_expr = "[" + "; ".join(f"SyncCore.{a}" for a in program.held_auths) + "]"
        gam_expr = f"SyncCore.mkGamma [] {auths_expr}"
        st0_expr = _render_store(program.initial_store)
        d0_expr = _render_delta(program.initial_init, init_owners, (), ())
        decl_eff_expr = (
            f"SyncCore.mkEffects {_render_nat_list(program.declared_reads)} "
            f"{_render_nat_list(program.declared_writes)} {_render_nat_list(program.declared_calls)}"
        )
        d_final_expr = _render_delta(final_init, final_owners, final_loans, final_duties)

        if not compiled_units:
            cmd_expr = "SyncCore.CNoop"
            actual_eff_expr = "SyncCore.eff_empty"
            final_ty = "SyncCore.TyUnit"
            proof_lines = [
                f"  apply SyncCore.CJ_SubEffect with (E1 := {actual_eff_expr}).",
                "  { apply SyncCore.eff_sub_b_sound; reflexivity. }",
                "  apply SyncCore.CJ_Noop. cbn; split; reflexivity.",
            ]
        elif len(compiled_units) == 1:
            cmd_expr, actual_eff_expr, _, _, tac, final_ty = compiled_units[0]
            proof_lines = [
                f"  apply SyncCore.CJ_SubEffect with (E1 := {actual_eff_expr}).",
                "  { apply SyncCore.eff_sub_b_sound; reflexivity. }",
                f"  {tac}",
            ]
        else:
            # Right-nested CSeq chain so each intermediate step's normal exit matches its exact Delta.
            acc_cmd, acc_eff, _, _, _, final_ty = compiled_units[-1]
            for c_i, e_i, _, _, _, _ in reversed(compiled_units[:-1]):
                acc_cmd = f"(SyncCore.CSeq {c_i} {acc_cmd})"
                acc_eff = f"(SyncCore.eff_union {e_i} {acc_eff})"
            cmd_expr = acc_cmd
            actual_eff_expr = acc_eff
            proof_lines = [
                f"  apply SyncCore.CJ_SubEffect with (E1 := {actual_eff_expr}).",
                "  { apply SyncCore.eff_sub_b_sound; reflexivity. }",
            ]
            # Build nested CJ_Seq tactic steps.
            cur_tail_eff = compiled_units[-1][1]
            tail_effs = [cur_tail_eff]
            for _, e_i, _, _, _, _ in reversed(compiled_units[:-1]):
                cur_tail_eff = f"(SyncCore.eff_union {e_i} {cur_tail_eff})"
                tail_effs.append(cur_tail_eff)
            tail_effs.reverse()

            for idx, (c_i, e_i, d_mid, ex_mid, tac_i, ty_i) in enumerate(compiled_units[:-1]):
                q_mid = f"(fun ex d => ex = SyncCore.{ex_mid} /\\ d = {d_mid})"
                c_tail = compiled_units[-1][0]
                if idx + 1 < len(compiled_units) - 1:
                    sub_cmd = compiled_units[-1][0]
                    for c_j, _, _, _, _, _ in reversed(compiled_units[idx + 1 : -1]):
                        sub_cmd = f"(SyncCore.CSeq {c_j} {sub_cmd})"
                    c_tail = sub_cmd
                e_tail = tail_effs[idx + 1]
                proof_lines.extend([
                    f"  apply SyncCore.CJ_Seq with (c1 := {c_i}) (c2 := {c_tail}) (A1 := {ty_i}) "
                    f"(E1 := {e_i}) (E2 := {e_tail}) (Q1 := {q_mid}).",
                    f"  {{ {tac_i} }}",
                    "  2:{ intros ex_esc d_esc Hneq [Heq _]; congruence. }",
                    "  intros d_mid [_ Hd_mid]; subst d_mid.",
                ])
            proof_lines.append(f"  {compiled_units[-1][4]}")

        init_checks = " /\\ ".join(
            f"SyncCore.lookup_init (SyncCore.d_init d_out) {loc} = Some SyncCore.Init"
            for loc in program.required_init_locs
        )
        extra_post = f" /\\ {init_checks}" if init_checks else ""
        if final_exit != "ExitReturnedLoan":
            extra_post += " /\\ SyncCore.NoActiveLocalLoans d_out"

        return "\n".join([
            # REUSE-IgnoreStart
            "(* SPDX-License-Identifier: Apache-2.0 *)",
            # REUSE-IgnoreEnd
            "From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.",
            "Require Import sync_core.",
            "Import ListNotations.",
            f"Module {mod_name}.",
            f"Definition prog_sig : SyncCore.Sigma := {sig_expr}.",
            f"Definition prog_gam : SyncCore.Gamma := {gam_expr}.",
            f"Definition prog_st0 : SyncCore.Store := {st0_expr}.",
            f"Definition prog_d0 : SyncCore.Delta := {d0_expr}.",
            f"Definition prog_cmd : SyncCore.Cmd := {cmd_expr}.",
            f"Definition prog_decl_eff : SyncCore.EffectFootprint := {decl_eff_expr}.",
            f"Definition prog_Q : SyncCore.ExitPred := fun ex d => ex = SyncCore.{final_exit} /\\ d = {d_final_expr}.",
            "Lemma prog_judg :",
            f"  SyncCore.CmdJudg prog_sig prog_gam prog_d0 prog_cmd {final_ty} prog_Q prog_decl_eff.",
            "Proof.",
            *proof_lines,
            "Qed.",
            "Theorem prog_sound :",
            "  exists res st_out d_out act_eff,",
            "    SyncCore.eval_cmd prog_sig prog_st0 prog_d0 prog_cmd = Some (res, SyncCore." + final_exit + ", st_out, d_out, act_eff) /\\",
            "    SyncCore.EffSub act_eff prog_decl_eff" + extra_post + ".",
            "Proof.",
            "  destruct (SyncCore.eval_cmd prog_sig prog_st0 prog_d0 prog_cmd) as [[[[[res ex] st_out] d_out] act_eff] |] eqn:Heval;",
            "    [| cbn in Heval; discriminate].",
            f"  destruct (SyncCore.cmd_judg_sound prog_sig prog_gam prog_d0 prog_cmd {final_ty} prog_Q prog_decl_eff prog_judg prog_st0 res ex st_out d_out act_eff Heval) as [[Hex Hd] Heff].",
            "  subst ex d_out. exists res, st_out, " + d_final_expr + ", act_eff.",
            "  split; [reflexivity |].",
            "  split; [exact Heff |].",
            "  repeat split.",
            "  all: try reflexivity.",
            "  all: try (unfold SyncCore.NoActiveLocalLoans; cbn; intros ln Hin; repeat (destruct Hin as [<- | Hin]; [reflexivity |]); contradiction).",
            "Qed.",
            f"End {mod_name}.",
            "",
        ])


def _objects(raw: object, field: str) -> list[dict[str, object]]:
    if not isinstance(raw, list) or any(not isinstance(entry, dict) for entry in raw):
        raise ValueError(f"{field} must be a list of objects")
    return cast("list[dict[str, object]]", raw)


def _parse_step(raw: dict[str, object]) -> CoreStep:
    kind_raw = str(raw.get("kind", ""))
    if kind_raw not in _VALID_STEPS:
        raise ValueError(f"missing or unknown step kind {kind_raw!r}")
    kind = cast("StepKind", kind_raw)
    phase_raw = str(raw.get("phase", "PhaseRuntime"))
    phase = cast("Phase", phase_raw)
    req_auth_raw = str(raw.get("required_auth", "AuthEffect"))
    req_auth = cast("AuthKind", req_auth_raw)
    exit_raw = str(raw.get("exit_kind", "ExitNormal"))
    exit_kind = cast("ExitKind", exit_raw)
    claims_raw = raw.get("claims_init_loc")
    claims_loc = _as_int(claims_raw) if claims_raw is not None else None
    ret_loan_raw = raw.get("returned_loan_id")
    ret_loan_id = _as_int(ret_loan_raw) if ret_loan_raw is not None else None
    loan_id_val = _as_int(raw.get("loan_id", 0))
    then_steps = tuple(_parse_step(s) for s in _objects(raw.get("then_steps", []), "then_steps"))
    else_steps = tuple(_parse_step(s) for s in _objects(raw.get("else_steps", []), "else_steps"))
    if (then_steps or else_steps) and kind != "branch":
        raise ValueError("only branch steps can contain then_steps or else_steps")
    for flag in ("post_ok", "shared", "local", "skip_cleanup", "cond"):
        if flag in raw and not isinstance(raw[flag], bool):
            raise ValueError(f"{flag} must be a Boolean")
    return CoreStep(
        label=str(raw.get("label", kind_raw)),
        kind=kind,
        loc=_as_int(raw.get("loc", 0)),
        value=_as_int(raw.get("value", 0)),
        phase=phase,
        proof_id=_as_int(raw.get("proof_id", 0)),
        post_ok=bool(raw.get("post_ok", True)),
        claims_init_loc=claims_loc,
        loan_id=loan_id_val,
        parent=_as_int(raw.get("parent", 0)),
        shared=bool(raw.get("shared", False)),
        local=bool(raw.get("local", True)),
        duty_id=_as_int(raw.get("duty_id", 0)),
        op_id=_as_int(raw.get("op_id", 0)),
        required_auth=req_auth,
        op_reads=_as_int_tuple(raw.get("op_reads")),
        op_writes=_as_int_tuple(raw.get("op_writes")),
        snap_id=_as_int(raw.get("snap_id", 0)),
        expected_value=_as_int(raw.get("expected_value", 0)),
        exit_kind=exit_kind,
        exit_code=_as_int(raw.get("exit_code", 0)),
        returned_loan_id=ret_loan_id,
        skip_cleanup=bool(raw.get("skip_cleanup", False)),
        cond=bool(raw.get("cond", True)),
        then_steps=then_steps,
        else_steps=else_steps,
    )


def _as_int(value: object) -> int:
    if isinstance(value, int) and not isinstance(value, bool) and value >= 0:
        return value
    if isinstance(value, str) and value.isdecimal():
        return int(value)
    raise ValueError(f"expected a natural number, got {value!r}")


def _as_int_tuple(raw: object) -> tuple[int, ...]:
    if raw is None:
        return ()
    if not isinstance(raw, list):
        raise TypeError("expected a list of natural numbers")
    return tuple(_as_int(x) for x in raw)


def _parse_program(raw: dict[str, object]) -> CoreProgram:
    raw_store = raw.get("initial_store", {})
    raw_init = raw.get("initial_init", {})
    if not isinstance(raw_store, dict) or not isinstance(raw_init, dict):
        raise TypeError("initial_store and initial_init must be objects")
    store = {_as_int(k): _as_int(v) for k, v in raw_store.items()}
    if any(state not in ("Init", "Uninit") for state in raw_init.values()):
        raise ValueError("unknown initialization state")
    init_map = {_as_int(k): cast("InitState", v) for k, v in raw_init.items()}
    raw_owners = raw.get("initial_owners")
    owners: dict[int, OwnerMode] | None = None
    if raw_owners is not None:
        if not isinstance(raw_owners, dict) or any(
            mode not in ("OwnerOwned", "OwnerShared", "OwnerSuspended") for mode in raw_owners.values()
        ):
            raise ValueError("initial_owners must map locations to owner modes")
        owners = {
            _as_int(k): cast("OwnerMode", str(v))
            for k, v in raw_owners.items()
        }
    raw_auths = raw.get("held_auths", [])
    if not isinstance(raw_auths, list):
        raise TypeError("held_auths must be a list")
    held_auths = tuple(cast("AuthKind", str(a)) for a in raw_auths)
    steps = tuple(_parse_step(s) for s in _objects(raw.get("steps", []), "steps"))
    return CoreProgram(
        name=str(raw.get("name", "SpecProgram")),
        initial_store=store,
        initial_init=init_map,
        held_auths=held_auths,
        declared_reads=_as_int_tuple(raw.get("declared_reads")),
        declared_writes=_as_int_tuple(raw.get("declared_writes")),
        declared_calls=_as_int_tuple(raw.get("declared_calls")),
        required_init_locs=_as_int_tuple(raw.get("required_init_locs")),
        expected_exit=cast("ExitKind", str(raw.get("expected_exit", "ExitNormal"))),
        initial_owners=owners,
        steps=steps,
    )


def default_programs() -> tuple[CoreProgram, ...]:
    """Built-in positive and negative synchronous core qualification programs."""
    real_init = CoreProgram(
        name="RealInitializer",
        initial_store={1: 0},
        initial_init={1: "Uninit"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_writes=(1,),
        required_init_locs=(1,),
        expected_exit="ExitNormal",
        steps=(
            CoreStep(label="store_out", kind="write", loc=1, value=42),
            CoreStep(label="inline_post", kind="inline_proof", proof_id=1, post_ok=True),
        ),
    )
    all_exit_loans = CoreProgram(
        name="AllExitLoanRestore",
        initial_store={2: 7},
        initial_init={2: "Init"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_reads=(2,),
        required_init_locs=(2,),
        expected_exit="ExitResultErr",
        steps=(
            CoreStep(
                label="borrow_local",
                kind="acquire_loan",
                loan_id=10,
                parent=2,
                shared=False,
                local=True,
                duty_id=100,
            ),
            CoreStep(label="err_exit", kind="exit", exit_kind="ExitResultErr", exit_code=1),
        ),
    )
    return (real_init, all_exit_loans)


def packet_validator_core_programs() -> dict[str, CoreProgram]:
    """Validator-specific synchronous core models across framing, error, and returned-view exits."""
    base_init: dict[int, InitState] = {1: "Init", 2: "Init", 3: "Uninit"}
    base_owners: dict[int, OwnerMode] = {1: "OwnerOwned", 2: "OwnerShared", 3: "OwnerOwned"}
    base_auths: tuple[AuthKind, ...] = ("AuthMemoryLoan", "AuthEffect")
    framing_short = CoreProgram(
        name="PacketFramingShort",
        initial_store={1: 99, 2: 0x56, 3: 0},
        initial_init=dict(base_init),
        initial_owners=dict(base_owners),
        held_auths=base_auths,
        declared_reads=(1, 2),
        declared_writes=(3,),
        required_init_locs=(1, 2, 3),
        expected_exit="ExitResultErr",
        steps=(
            CoreStep(label="read_dst_meta", kind="read", loc=1),
            CoreStep(label="read_pkt_meta", kind="read", loc=2),
            CoreStep(label="write_err_result", kind="write", loc=3, value=1),
            CoreStep(label="exit_framing_short", kind="exit", exit_kind="ExitResultErr", exit_code=1),
        ),
    )
    def scrubbed_error(name: str, code: int, *local_loans: CoreStep) -> CoreProgram:
        return replace(
            framing_short,
            name=name,
            declared_writes=(1, 3),
            steps=(
                CoreStep(label="scrub_dst", kind="write", loc=1, value=0),
                CoreStep(label="read_pkt", kind="read", loc=2),
                *local_loans,
                CoreStep(label="write_err_result", kind="write", loc=3, value=code),
                CoreStep(label="exit_err", kind="exit", exit_kind="ExitResultErr", exit_code=code),
            ),
        )
    ok_steps = (
        CoreStep(label="scrub_dst", kind="write", loc=1, value=0),
        CoreStep(label="read_pkt", kind="read", loc=2),
        CoreStep(
            label="acquire_copy_slice",
            kind="acquire_loan",
            loan_id=1,
            parent=1,
            shared=False,
            local=True,
            duty_id=10,
        ),
        CoreStep(label="close_copy_slice", kind="close_loan", loan_id=1),
        CoreStep(label="copy_payload", kind="write", loc=1, value=0x56),
        CoreStep(label="write_ok_result", kind="write", loc=3, value=1),
        CoreStep(
            label="acquire_returned_view",
            kind="acquire_loan",
            loan_id=2,
            parent=1,
            shared=True,
            local=False,
            duty_id=20,
        ),
        CoreStep(
            label="return_payload_view",
            kind="exit",
            exit_kind="ExitReturnedLoan",
            returned_loan_id=2,
        ),
    )
    success_returned_view = CoreProgram(
        name="PacketSuccessReturnedView",
        initial_store={1: 99, 2: 0x56, 3: 0},
        initial_init=dict(base_init),
        initial_owners=dict(base_owners),
        held_auths=base_auths,
        declared_reads=(1, 2),
        declared_writes=(1, 3),
        required_init_locs=(1, 2, 3),
        expected_exit="ExitReturnedLoan",
        steps=ok_steps,
    )
    success_with_inline_proof = CoreProgram(
        name="PacketSuccessWithInlineProof",
        initial_store={1: 99, 2: 0x56, 3: 0},
        initial_init=dict(base_init),
        initial_owners=dict(base_owners),
        held_auths=base_auths,
        declared_reads=(1, 2),
        declared_writes=(1, 3),
        required_init_locs=(1, 2, 3),
        expected_exit="ExitReturnedLoan",
        steps=(
            *ok_steps[:-1],
            CoreStep(label="validator_post_note", kind="inline_proof", proof_id=42, post_ok=True),
            ok_steps[-1],
        ),
    )
    return {
        "framing_short": framing_short,
        "bad_magic_or_flags": scrubbed_error("PacketBadMagicOrFlags", 2),
        "length_out_of_bounds": scrubbed_error("PacketLengthOutOfBounds", 3),
        "protocol_error": scrubbed_error(
            "PacketProtocolError", 4,
            CoreStep(label="borrow_dst_slice", kind="acquire_loan", loan_id=1, parent=1, duty_id=10),
        ),
        "success_returned_view": success_returned_view,
        "success_with_inline_proof": success_with_inline_proof,
    }


def packet_validator_core_negatives() -> dict[str, CoreProgram]:
    """Refusal neighbors for the packet validator's synchronous core obligations."""
    base_init: dict[int, InitState] = {1: "Init", 2: "Init", 3: "Uninit"}
    base_auths: tuple[AuthKind, ...] = ("AuthMemoryLoan", "AuthEffect")
    return {
        "write_shared_pkt": CoreProgram(
            name="PacketWriteSharedPkt",
            initial_store={1: 99, 2: 0x56, 3: 0},
            initial_init=dict(base_init),
            initial_owners={1: "OwnerOwned", 2: "OwnerShared", 3: "OwnerOwned"},
            held_auths=base_auths,
            declared_reads=(1, 2),
            declared_writes=(1, 2, 3),
            required_init_locs=(1, 2, 3),
            expected_exit="ExitResultErr",
            steps=(
                CoreStep(label="illegal_pkt_write", kind="write", loc=2, value=0),
                CoreStep(label="write_err_result", kind="write", loc=3, value=1),
                CoreStep(label="exit_err", kind="exit", exit_kind="ExitResultErr", exit_code=1),
            ),
        ),
        "dropped_error_loan_restore": CoreProgram(
            name="PacketDroppedErrorLoanRestore",
            initial_store={1: 99, 2: 0x56, 3: 0},
            initial_init=dict(base_init),
            held_auths=base_auths,
            declared_reads=(1, 2),
            declared_writes=(1, 3),
            required_init_locs=(1, 2, 3),
            expected_exit="ExitResultErr",
            steps=(
                CoreStep(
                    label="borrow_dst_slice",
                    kind="acquire_loan",
                    loan_id=1,
                    parent=1,
                    shared=False,
                    local=True,
                    duty_id=10,
                ),
                CoreStep(label="write_err_result", kind="write", loc=3, value=4),
                CoreStep(
                    label="skip_restore_exit",
                    kind="exit",
                    exit_kind="ExitResultErr",
                    exit_code=4,
                    skip_cleanup=True,
                ),
            ),
        ),
        "proof_only_result_init": CoreProgram(
            name="PacketProofOnlyResultInit",
            initial_store={1: 99, 2: 0x56, 3: 0},
            initial_init=dict(base_init),
            held_auths=base_auths,
            declared_reads=(1, 2),
            declared_writes=(1,),
            required_init_locs=(1, 2, 3),
            expected_exit="ExitNormal",
            steps=(
                CoreStep(
                    label="proof_only_result",
                    kind="inline_proof",
                    proof_id=7,
                    post_ok=True,
                    claims_init_loc=3,
                ),
            ),
        ),
    }


def qualify_packet_core(*, replay_rocq: bool = True) -> dict[str, object]:
    """Check the abstract validator exit models and optionally replay their Gallina proofs."""
    checker = CoreSoundnessChecker()
    programs = packet_validator_core_programs()
    verdicts = {case: checker.verify_program(program) for case, program in programs.items()}
    success = ("ValidatedPacket", None, 0x56)
    expected = {
        "framing_short": ("FramingShort", 1, 99),
        "bad_magic_or_flags": ("BadMagicOrFlags", 2, 0),
        "length_out_of_bounds": ("LengthOutOfBounds", 3, 0),
        "protocol_error": ("ChecksumRejected", 4, 0),
        "success_returned_view": success,
        "success_with_inline_proof": success,
    }
    if verdicts.keys() != expected.keys():
        raise ValueError("packet core exit case set differs from the expected model")
    outcomes: dict[str, str] = {}
    for case, verdict in verdicts.items():
        if not verdict.accepted:
            raise ValueError(f"packet core case {case} refused: {verdict.errors}")
        outcome, code, dst_byte = expected[case]
        outcomes[verdict.name] = outcome
        owner = "OwnerSuspended" if code is None else "OwnerOwned"
        if (verdict.exit_kind != ("ExitReturnedLoan" if code is None else "ExitResultErr")
                or verdict.error_code != code or verdict.final_store != {1: dst_byte, 2: 0x56, 3: 1 if code is None else code}
                or verdict.final_owners != {1: owner, 2: "OwnerShared", 3: "OwnerOwned"}
                or verdict.active_loans != ((2,) if code is None else ())
                or verdict.final_init.get(3) != "Init" or verdict.remaining_duties != ((20,) if code is None else ())):
            raise ValueError(f"packet core case {case} does not establish the expected exit observations")

    plain, annotated = "success_returned_view", "success_with_inline_proof"
    erasure_ok, message = checker._compare_erasure(
        programs[plain], verdicts[plain], programs[annotated], verdicts[annotated],
    )
    if not erasure_ok:
        raise ValueError(f"packet core proof erasure check failed: {message}")

    controls = packet_validator_core_negatives()
    expected_refusals = {
        "write_shared_pkt": "without exclusive access",
        "dropped_error_loan_restore": "leaked local loan",
        "proof_only_result_init": "Uninit",
    }
    if controls.keys() != expected_refusals.keys():
        raise ValueError("packet core refusal case set differs from the expected model")
    for case, program in controls.items():
        verdict = checker.verify_program(program)
        if verdict.accepted or not any(expected_refusals[case] in error for error in verdict.errors):
            raise ValueError(f"packet core control {case} missed its intended refusal: {verdict.errors}")

    rocq_units = checker.verify_in_rocq(
        tuple(verdicts.values()), packet_outcomes=outcomes,
        packet_erasure_pair=(programs[plain].name, programs[annotated].name),
    ) if replay_rocq else ()
    return {
        "accepted": True,
        "positive_cases": list(verdicts),
        "packet_outcomes": {case: outcomes[verdict.name] for case, verdict in verdicts.items()},
        "negative_controls": expected_refusals,
        "proof_erasure_verified": erasure_ok,
        "rocq_verified": bool(rocq_units),
        "rocq_units": list(rocq_units),
    }


def load_spec(path: Path) -> dict[str, object]:
    """Load a JSON specification object for synchronous core soundness checking."""
    loaded = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(loaded, dict):
        raise TypeError(f"spec {path} must be a JSON object")
    return cast("dict[str, object]", loaded)


def run_spec(spec: dict[str, object] | None = None) -> dict[str, object]:
    """Run synchronous core checking on a JSON spec dict or the built-in default suite."""
    checker = CoreSoundnessChecker()
    if spec is None:
        verdicts = [checker.verify_program(p) for p in default_programs()]
        return {
            "accepted": all(v.accepted for v in verdicts),
            "results": [v.as_dict() for v in verdicts],
        }

    try:
        if "programs" not in spec:
            return checker.verify_program(_parse_program(spec)).as_dict()
        programs = _objects(spec["programs"], "programs")
        if not programs:
            return {"accepted": False, "errors": ["programs must be nonempty"]}
        verdicts = [checker.verify_program(_parse_program(item)) for item in programs]
    except (TypeError, ValueError) as exc:
        return {"accepted": False, "errors": [str(exc)]}
    return {
        "accepted": all(v.accepted for v in verdicts),
        "results": [v.as_dict() for v in verdicts],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="HoldFast synchronous core soundness checker")
    parser.add_argument("--spec", type=Path, help="optional JSON input specification")
    args = parser.parse_args(list(argv) if argv is not None else None)
    spec = load_spec(args.spec) if args.spec is not None else None
    result = run_spec(spec)
    print(json.dumps(result, indent=2))
    return 0 if bool(result.get("accepted")) else 1


if __name__ == "__main__":
    raise SystemExit(main())
