# SPDX-License-Identifier: Apache-2.0
"""Run each [projected role](append_relay.py) in a separate process under a deterministic transport."""

import multiprocessing
from dataclasses import asdict
from typing import TYPE_CHECKING, Any, cast

from tests.fixtures.append_relay import APPEND
from tests.fixtures.append_stores import (
    Request,
    Response,
    acknowledge,
    advance,
    enqueue,
    execute,
    migrate,
)
from toolchain.jsonutil import canonical_bytes
from toolchain.protocol_json import decode_object
from toolchain.session_relay import Endpoint, Hop, Instruction, compile_relay

if TYPE_CHECKING:
    from multiprocessing.connection import Connection
    from pathlib import Path

    from toolchain.session_relay import Program

type Frame = dict[str, object]
_LIMIT = 4096


def _fields(raw: object) -> dict[str, Any]:
    if not isinstance(raw, dict):
        raise TypeError("expected message fields")
    return cast("dict[str, Any]", raw)


class Role:
    def __init__(self, role: str, generation: int, path: Path, program: Program) -> None:
        self.generation = generation
        self.path = path
        self.name = role
        self.endpoint = Endpoint(program, 0)
        self.request: Request | None = None

    def handle(self, data: Frame) -> Frame:
        attempt = data["attempt"]
        if type(attempt) is not int or not 1 <= attempt <= 2**63 - 1:
            raise ValueError("invalid attempt")
        endpoint = self.endpoint
        if attempt > endpoint.attempt:
            endpoint = Endpoint(endpoint.program, attempt)
        request = Request(**_fields(data["request"]))
        result = Response(**_fields(data["result"])) if "result" in data else None
        if endpoint.cursor and request != self.request:
            raise ValueError("response for a different request")
        if "hop" in data:
            hop = Hop(**_fields(data["hop"]))
            if (hop.payload in ("Receipt", "Reply")) != (result is not None):
                raise ValueError("incorrect message shape")
            endpoint.step(attempt, Instruction(False, hop))
            match hop.payload:
                case "Submit":
                    refusal = enqueue(self.path, request, attempt)
                    if refusal:
                        self.request, self.endpoint = None, endpoint
                        return {"done": asdict(refusal)}
                case "Dispatch":
                    result = execute(self.path, self.generation, request, attempt)
                case "Receipt" if result:
                    acknowledge(self.path, request, result)
                case "Reply" if result:
                    if endpoint.next_op() is not None:
                        raise ValueError("remaining client obligations")
                    return {"done": asdict(result)}
                case _:
                    raise ValueError("unknown relay payload")
        elif self.name != "Client" or result is not None:
            raise ValueError("unexpected initiation")
        instruction = endpoint.next_op()
        if instruction is None or not instruction.send:
            raise ValueError("no outbound instruction")
        endpoint.step(attempt, instruction)
        self.request, self.endpoint = request, endpoint
        outbound: Frame = {"attempt": attempt, "request": asdict(request), "hop": asdict(instruction.hop)}
        if result:
            outbound["result"] = asdict(result)
        return outbound


def _serve(pipe: Connection, role: Role) -> None:
    with pipe:
        while True:
            frame = pipe.recv_bytes(_LIMIT)
            if not frame:
                return
            try:
                data = decode_object(frame, max_bytes=_LIMIT)
                match data:
                    case {"clock": int(tick)} if role.name == "Worker" and len(data) == 1:
                        reply: Frame = {"done": asdict(advance(role.path, tick))}
                    case {"upgrade": str(name), "refuse": bool(refuse)} if role.name == "Worker" and len(data) == 2:
                        reply = {"done": asdict(migrate(role.path, name, refuse=refuse))}
                    case _:
                        reply = role.handle(data)
            except (ValueError, TypeError, KeyError):
                reply = {"done": asdict(Response("rejected"))}
            pipe.send_bytes(canonical_bytes(reply))


class Node:
    def __init__(self, role: Role) -> None:
        ctx = multiprocessing.get_context("spawn")
        self.pipe, remote = ctx.Pipe()
        self.process = ctx.Process(target=_serve, args=(remote, role), daemon=True)
        self.process.start()
        remote.close()

    def send(self, data: Frame) -> Frame:
        raw = canonical_bytes(data)
        if len(raw) > _LIMIT:
            raise ValueError("message too large")
        self.pipe.send_bytes(raw)
        if not self.pipe.poll(15):
            raise TimeoutError("role did not respond")
        return decode_object(self.pipe.recv_bytes(_LIMIT), max_bytes=_LIMIT)

    def close(self) -> None:
        try:
            if self.process.is_alive():
                self.pipe.send_bytes(b"")
            self.process.join(timeout=10)
            if self.process.exitcode != 0:
                raise RuntimeError(f"role exited with {self.process.exitcode}")
        finally:
            if self.process.is_alive():
                self.process.terminate()
                self.process.join(timeout=5)
            self.pipe.close()
            self.process.close()


def outcome(frame: Frame) -> Response:
    return Response(**_fields(frame["done"]))


class Service:
    """The parent routes messages but has no access to role cursors."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self.programs = compile_relay(APPEND)
        self.nodes: dict[str, Node] = {}
        self.attempt = 0
        self.frames: list[Frame] = []

    def node(self, name: str, generation: int = 1) -> Node:
        key = f"{name}{generation}" if name == "Worker" else name
        if key not in self.nodes:
            self.nodes[key] = Node(Role(name, generation, self.root / f"{name}.db", self.programs[name]))
        return self.nodes[key]

    def restart(self, key: str) -> None:
        self.nodes.pop(key).close()

    def close(self) -> None:
        for key in tuple(self.nodes):
            self.restart(key)

    def call(self, request: Request, generation: int = 1, *, drop: str = "") -> Response:
        self.attempt += 1
        self.frames = []
        frame = self.node("Client").send({"attempt": self.attempt, "request": asdict(request)})
        while "hop" in frame:
            self.frames.append(frame)
            hop = Hop(**_fields(frame["hop"]))
            if hop.payload == drop:
                return Response("indeterminate")
            if len(self.frames) > len(self.programs["Coordinator"]):
                raise ValueError("unexpected extra message")
            frame = self.node(hop.receiver, generation).send(frame)
        return outcome(frame)

    def tick(self, value: int) -> Response:
        return outcome(self.node("Worker").send({"clock": value}))

    def upgrade(self, name: str = "rollout", *, refuse: bool = False) -> Response:
        return outcome(self.node("Worker").send({"upgrade": name, "refuse": refuse}))
