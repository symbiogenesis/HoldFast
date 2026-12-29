# SPDX-License-Identifier: Apache-2.0
"""Dependent linear session types, priority deadlock checking, and global choreographies (Q25er)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal


@dataclass(frozen=True)
class SessionEnd:
    kind: Literal["end"] = "end"


@dataclass(frozen=True)
class SessionSend:
    payload: str
    prio: int
    cont: SessionType
    kind: Literal["send"] = "send"


@dataclass(frozen=True)
class SessionRecv:
    payload: str
    prio: int
    cont: SessionType
    kind: Literal["recv"] = "recv"


@dataclass(frozen=True)
class SessionChoice:
    mode: Literal["offer", "select"]
    prio: int
    branches: dict[str, SessionType]


type SessionType = SessionEnd | SessionSend | SessionRecv | SessionChoice


@dataclass(frozen=True)
class GlobalEnd:
    kind: Literal["end"] = "end"


@dataclass(frozen=True)
class GlobalComm:
    sender: str
    receiver: str
    payload: str
    prio: int
    cont: GlobalChoreography
    kind: Literal["comm"] = "comm"


@dataclass(frozen=True)
class GlobalChoice:
    decider: str
    other: str
    prio: int
    branches: dict[str, GlobalChoreography]


type GlobalChoreography = GlobalEnd | GlobalComm | GlobalChoice


@dataclass(frozen=True)
class SessionDiagnostic:
    code: str
    message: str


@dataclass(frozen=True)
class SessionVerdict:
    accepted: bool
    dual_ok: bool
    deadlock_free: bool
    linear_ok: bool
    diagnostics: tuple[SessionDiagnostic, ...]


def dual(st: SessionType) -> SessionType:
    if isinstance(st, SessionEnd):
        return st
    if isinstance(st, SessionSend):
        return SessionRecv(st.payload, st.prio, dual(st.cont))
    if isinstance(st, SessionRecv):
        return SessionSend(st.payload, st.prio, dual(st.cont))
    flipped: Literal["offer", "select"] = "select" if st.mode == "offer" else "offer"
    return SessionChoice(flipped, st.prio, {k: dual(v) for k, v in st.branches.items()})


def project_endpoint(role: str, choreo: GlobalChoreography) -> SessionType:
    if isinstance(choreo, GlobalEnd):
        return SessionEnd()
    if isinstance(choreo, GlobalComm):
        cont_proj = project_endpoint(role, choreo.cont)
        if role == choreo.sender:
            return SessionSend(choreo.payload, choreo.prio, cont_proj)
        if role == choreo.receiver:
            return SessionRecv(choreo.payload, choreo.prio, cont_proj)
        return cont_proj
    mode: Literal["offer", "select"] = "select" if role == choreo.decider else "offer"
    if role not in (choreo.decider, choreo.other):
        return SessionEnd()
    return SessionChoice(
        mode=mode,
        prio=choreo.prio,
        branches={lbl: project_endpoint(role, sub) for lbl, sub in choreo.branches.items()},
    )


def check_priority_order(st: SessionType, min_prio: int = 0) -> tuple[bool, tuple[SessionDiagnostic, ...]]:
    diags: list[SessionDiagnostic] = []
    if isinstance(st, SessionEnd):
        return (True, ())
    if isinstance(st, (SessionSend, SessionRecv)):
        if st.prio < min_prio:
            diags.append(
                SessionDiagnostic(
                    "session-priority-inversion",
                    f"priority {st.prio} violates monotonic lock order >= {min_prio}",
                )
            )
        _, sub_diags = check_priority_order(st.cont, st.prio + 1)
        diags.extend(sub_diags)
        return (not diags, tuple(diags))
    if st.prio < min_prio:
        diags.append(
            SessionDiagnostic(
                "session-priority-inversion",
                f"choice priority {st.prio} violates monotonic lock order >= {min_prio}",
            )
        )
    for branch in st.branches.values():
        _, sub_diags = check_priority_order(branch, st.prio + 1)
        diags.extend(sub_diags)
    return (not diags, tuple(diags))


def check_linear_actions(
    initial: SessionType,
    actions: tuple[tuple[str, str], ...],
) -> tuple[bool, tuple[SessionDiagnostic, ...]]:
    """Simulate a linear endpoint trace (`('send', payload)`, `('recv', payload)`, `('select', lbl)`, `('offer', lbl)`)."""
    cur = initial
    diags: list[SessionDiagnostic] = []
    for idx, (op, arg) in enumerate(actions):
        if isinstance(cur, SessionEnd):
            diags.append(
                SessionDiagnostic(
                    "session-use-after-close",
                    f"step {idx}: action ({op}, {arg}) on already closed endpoint",
                )
            )
            return (False, tuple(diags))
        if (
            (op == "send" and isinstance(cur, SessionSend) and arg == cur.payload)
            or (op == "recv" and isinstance(cur, SessionRecv) and arg == cur.payload)
        ):
            cur = cur.cont
        elif op in ("select", "offer") and isinstance(cur, SessionChoice) and cur.mode == op and arg in cur.branches:
            cur = cur.branches[arg]
        else:
            diags.append(
                SessionDiagnostic(
                    "session-protocol-mismatch",
                    f"step {idx}: action ({op}, {arg}) invalid at state {cur}",
                )
            )
            return (False, tuple(diags))
    if not isinstance(cur, SessionEnd):
        diags.append(
            SessionDiagnostic(
                "session-unconsumed-endpoint",
                f"endpoint exited without reaching End (remaining={cur})",
            )
        )
        return (False, tuple(diags))
    return (True, ())


def verify_session_pair(
    client_role: SessionType,
    server_role: SessionType,
    client_trace: tuple[tuple[str, str], ...],
) -> SessionVerdict:
    diags: list[SessionDiagnostic] = []
    dual_ok = dual(client_role) == server_role
    if not dual_ok:
        diags.append(SessionDiagnostic("session-non-dual", "endpoint types are not duals"))
    prio_c, d_c = check_priority_order(client_role)
    prio_s, d_s = check_priority_order(server_role)
    diags.extend(d_c)
    diags.extend(d_s)
    lin_ok, d_l = check_linear_actions(client_role, client_trace)
    diags.extend(d_l)
    return SessionVerdict(
        accepted=not diags,
        dual_ok=dual_ok,
        deadlock_free=prio_c and prio_s,
        linear_ok=lin_ok,
        diagnostics=tuple(diags),
    )


def build_copy_ring_choreography() -> GlobalChoreography:
    """CopyRingService R-12-097 choreography: submit cap token -> commit/cancel -> reply -> End."""
    return GlobalComm(
        sender="Client",
        receiver="CopyRingService",
        payload="CapToken",
        prio=1,
        cont=GlobalChoice(
            decider="Client",
            other="CopyRingService",
            prio=2,
            branches={
                "commit": GlobalComm("CopyRingService", "Client", "Verdict", 3, GlobalEnd()),
                "cancel": GlobalComm("CopyRingService", "Client", "CancelAck", 3, GlobalEnd()),
            },
        ),
    )


def check_multichannel_deadlock_free(
    processes: dict[str, tuple[tuple[str, int], ...]],
) -> tuple[bool, tuple[SessionDiagnostic, ...]]:
    """Detect per-process priority inversions and cross-channel priority lock-order cycles."""
    diags: list[SessionDiagnostic] = []
    # Check each process observes strictly increasing priorities across channels
    for proc, actions in sorted(processes.items()):
        for i in range(len(actions) - 1):
            ch_a, prio_a = actions[i]
            ch_b, prio_b = actions[i + 1]
            if prio_a >= prio_b:
                diags.append(
                    SessionDiagnostic(
                        "session-multichannel-priority-inversion",
                        f"process {proc!r} acquires {ch_a}@{prio_a} before {ch_b}@{prio_b}",
                    )
                )
    # Check wait-for dependency cycle across channel ordering among processes
    edges: dict[str, set[str]] = {}
    for actions in processes.values():
        for i in range(len(actions) - 1):
            src = actions[i][0]
            dst = actions[i + 1][0]
            if src != dst:
                edges.setdefault(src, set()).add(dst)

    visiting: set[str] = set()
    visited: set[str] = set()

    def _has_cycle(node: str) -> bool:
        if node in visiting:
            return True
        if node in visited:
            return False
        visiting.add(node)
        for nxt in sorted(edges.get(node, ())):
            if _has_cycle(nxt):
                return True
        visiting.remove(node)
        visited.add(node)
        return False

    for ch in sorted(edges):
        if _has_cycle(ch):
            diags.append(
                SessionDiagnostic(
                    "session-multichannel-cycle",
                    f"cross-channel dependency cycle detected involving {ch!r}",
                )
            )
            break
    return (not diags, tuple(diags))


def _render_payload_type(payload: str) -> str:
    if payload in ("CapToken", "PCapToken"):
        return "SessionChoreography.PCapToken"
    if payload in ("Verdict", "PVerdict"):
        return "SessionChoreography.PVerdict"
    if payload in ("CancelAck", "Bool", "PBool"):
        return "SessionChoreography.PBool"
    return "SessionChoreography.PNat"


def _render_global_protocol(choreo: GlobalChoreography, role_ids: dict[str, int]) -> str:
    if isinstance(choreo, GlobalEnd):
        return "SessionChoreography.GEnd"
    if isinstance(choreo, GlobalComm):
        return (
            f"(SessionChoreography.GComm {role_ids[choreo.sender]} {role_ids[choreo.receiver]} "
            f"{_render_payload_type(choreo.payload)} {choreo.prio} "
            f"{_render_global_protocol(choreo.cont, role_ids)})"
        )
    if len(choreo.branches) != 2:
        raise ValueError("Rocq choreography replay requires exactly two branches per choice")
    left, right = (_render_global_protocol(branch, role_ids) for branch in choreo.branches.values())
    return (
        f"(SessionChoreography.GChoice {role_ids[choreo.decider]} {role_ids[choreo.other]} "
        f"{choreo.prio} {left} {right})"
    )


def _collect_roles(choreo: GlobalChoreography, acc: set[str]) -> None:
    if isinstance(choreo, GlobalEnd):
        return
    if isinstance(choreo, GlobalComm):
        acc.add(choreo.sender)
        acc.add(choreo.receiver)
        _collect_roles(choreo.cont, acc)
        return
    acc.add(choreo.decider)
    acc.add(choreo.other)
    for sub in choreo.branches.values():
        _collect_roles(sub, acc)


def emit_session_gallina(name: str, choreo: GlobalChoreography) -> str:
    """Compile a binary GlobalChoreography into SessionChoreography Rocq proofs."""
    roles: set[str] = set()
    _collect_roles(choreo, roles)
    sorted_roles = sorted(roles)
    if len(sorted_roles) != 2:
        raise ValueError(f"binary choreography requires 2 roles, got {sorted_roles}")
    role_ids = {r: i for i, r in enumerate(sorted_roles)}
    proto_term = _render_global_protocol(choreo, role_ids)
    return (
        # REUSE-IgnoreStart
        "(* SPDX-License-Identifier: Apache-2.0 *)\n"
        # REUSE-IgnoreEnd
        "From Stdlib Require Import Arith.PeanoNat.\n"
        "Require Import session_choreography.\n"
        f"Module Session_{name}.\n"
        f"Definition proto : SessionChoreography.GlobalProto := {proto_term}.\n"
        "Theorem proto_binary_dual :\n"
        "  SessionChoreography.project 0 proto =\n"
        "  SessionChoreography.dual (SessionChoreography.project 1 proto).\n"
        "Proof.\n"
        "  apply SessionChoreography.project_binary_dual.\n"
        "  repeat constructor; discriminate.\n"
        "Qed.\n"
        "Theorem proto_priority_ordered :\n"
        "  SessionChoreography.prio_ordered 0 (SessionChoreography.project 0 proto) /\\\n"
        "  SessionChoreography.prio_ordered 0 (SessionChoreography.project 1 proto).\n"
        "Proof.\n"
        "  cbn. repeat split; apply Nat.leb_le; reflexivity.\n"
        "Qed.\n"
        f"End Session_{name}.\n"
    )
