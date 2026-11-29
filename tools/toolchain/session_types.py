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
