# SPDX-License-Identifier: Apache-2.0
"""Project a forwarding [session](../../docs/extensions/quotients-relational-sessions.md#dependent-linear-session-types-and-choreographies) to executable local instructions."""

from dataclasses import dataclass, field

from toolchain.session_types import (
    GlobalChoice,
    GlobalChoreography,
    GlobalComm,
    SessionEnd,
    SessionRecv,
    SessionSend,
    project_endpoint,
)


@dataclass(frozen=True)
class Hop:
    sender: str
    receiver: str
    payload: str
    priority: int


@dataclass(frozen=True)
class Instruction:
    send: bool
    hop: Hop


type Program = tuple[Instruction, ...]


def compile_relay(protocol: GlobalChoreography) -> dict[str, Program]:
    """A role can respond only after it has received the preceding message."""
    actions: dict[str, list[Instruction]] = {}
    previous: Hop | None = None
    node = protocol
    while isinstance(node, GlobalComm):
        hop = Hop(node.sender, node.receiver, node.payload, node.prio)
        if not hop.sender or not hop.receiver or hop.sender == hop.receiver or not hop.payload:
            raise ValueError("expected distinct roles and a named payload")
        if type(hop.priority) is not int or not 0 <= hop.priority <= 255:
            raise ValueError("priority must fit in one byte")
        if previous and (hop.sender != previous.receiver or hop.priority <= previous.priority):
            raise ValueError("each receiver must forward at a higher priority")
        actions.setdefault(hop.sender, []).append(Instruction(True, hop))
        actions.setdefault(hop.receiver, []).append(Instruction(False, hop))
        previous = hop
        node = node.cont
    if isinstance(node, GlobalChoice) or not actions:
        raise ValueError("expected a nonempty relay without choices")
    for role, program in actions.items():
        expected = project_endpoint(role, protocol)
        for op in program:
            if (not isinstance(expected, (SessionSend, SessionRecv))
                    or isinstance(expected, SessionSend) != op.send
                    or (expected.payload, expected.prio) != (op.hop.payload, op.hop.priority)):
                raise ValueError("relay differs from session projection")
            expected = expected.cont
        if expected != SessionEnd():
            raise ValueError("incomplete relay projection")
    return {role: tuple(program) for role, program in actions.items()}


@dataclass
class Endpoint:
    """Consume one attempt in order. A refusal leaves the cursor unchanged."""

    program: Program
    attempt: int
    cursor: int = field(default=0, init=False)

    def next_op(self) -> Instruction | None:
        return self.program[self.cursor] if self.cursor < len(self.program) else None

    def step(self, attempt: int, op: Instruction) -> None:
        if (self.next_op() is None or type(attempt) is not int or attempt != self.attempt
                or type(op.send) is not bool or type(op.hop.priority) is not int or self.next_op() != op):
            raise ValueError("stale or unexpected session operation")
        self.cursor += 1


def certificate(protocol: GlobalComm, programs: dict[str, Program]) -> str:
    """Check the entire supplied bank against the independently traversed path."""
    roles: dict[str, int] = {}
    payloads: dict[str, int] = {}

    def wire(hop: Hop) -> str:
        src = roles.setdefault(hop.sender, len(roles))
        dst = roles.setdefault(hop.receiver, len(roles))
        ty = payloads.setdefault(hop.payload, len(payloads))
        if type(hop.priority) is not int or not 0 <= hop.priority <= 255:
            raise ValueError("invalid priority")
        return f"(wire {src} {dst} {ty} {hop.priority})"

    path: list[str] = []
    node: GlobalChoreography = protocol
    while isinstance(node, GlobalComm):
        path.append(wire(Hop(node.sender, node.receiver, node.payload, node.prio)))
        node = node.cont
    if isinstance(node, GlobalChoice) or programs.keys() != roles.keys():
        raise ValueError("unexpected choice or participant set")
    branches: list[str] = []
    for role, index in tuple(roles.items()):
        if any(type(op.send) is not bool for op in programs[role]):
            raise ValueError("invalid direction")
        terms = [f"{'Send' if op.send else 'Receive'} {wire(op.hop)}" for op in programs[role]]
        branches.append(f"| {index} => [{'; '.join(terms)}]")
    if programs.keys() != roles.keys():
        raise ValueError("foreign role in local instruction")
    cases = "\n  ".join(branches)
    destruct = "destruct r as [|r]; [reflexivity|]. " * len(roles)
    return f"""From Stdlib Require Import Lists.List.
Require Import session_relay.
Import ListNotations Relay.
Module Projected.
Definition path := [{'; '.join(path)}].
Definition programs (r : nat) : list op :=
  match r with
  {cases}
  | _ => []
  end.
Theorem exact_projection : valid 0 0 path = true /\\ matches programs path.
Proof. split; [reflexivity|]. intro r. {destruct}reflexivity. Qed.
Theorem recovery log d q : run programs None log d q ->
  exists suffix final, schedule path = log ++ suffix /\\
    run d q suffix final None /\\ (forall r, final r = []).
Proof.
  destruct exact_projection as [ok eq]. exact (prefixes _ _ _ _ _ _ _ ok eq).
Qed.
End Projected.
"""
