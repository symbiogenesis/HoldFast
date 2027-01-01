# SPDX-License-Identifier: Apache-2.0
"""One independent scheduler and [projected roles](append_nodes.py) on bounded loopback connections."""

import multiprocessing
import secrets
import socket
from contextlib import suppress
from dataclasses import asdict, dataclass
from typing import TYPE_CHECKING, Protocol

from tests.fixtures.append_nodes import Frame
from tests.fixtures.append_stores import Response
from toolchain.jsonutil import canonical_bytes
from toolchain.protocol_json import decode_object

if TYPE_CHECKING:
    from io import BufferedReader

_LIMIT = 4096
_HOST = "127.0.0.1"
_TIMEOUT = 10
CRASH = 17


class Handler(Protocol):
    def dispatch(self, data: Frame) -> Frame: ...


def _encode(frame: Frame) -> bytes:
    raw = canonical_bytes(frame)
    if len(raw) > _LIMIT:
        raise ValueError("oversized message")
    return raw + b"\n"


def _read(stream: BufferedReader) -> Frame:
    line = stream.readline(_LIMIT + 1)
    if not line.endswith(b"\n"):
        raise ConnectionError("lost or incomplete message")
    return decode_object(line[:-1], max_bytes=_LIMIT)


@dataclass(frozen=True)
class Address:
    port: int
    ticket: bytes

    def send(self, frame: Frame) -> Frame:
        payload = self.ticket + _encode(frame)
        with socket.create_connection((_HOST, self.port), timeout=_TIMEOUT) as channel:
            channel.sendall(payload)
            with channel.makefile("rb") as stream:
                return _read(stream)


def _listen(listener: socket.socket, ticket: bytes, handler: Handler) -> None:
    isolated = False
    lose = ""
    with listener:
        while True:
            channel, _ = listener.accept()
            with channel, suppress(ConnectionError, TimeoutError):
                channel.settimeout(_TIMEOUT)
                with channel.makefile("rb") as stream:
                    if not secrets.compare_digest(ticket, stream.read(len(ticket))):
                        continue
                    reply: Frame
                    try:
                        data = _read(stream)
                        match data:
                            case {"stop": True}:
                                channel.sendall(_encode({"stopped": True}))
                                return
                            case {"isolate": bool(block)}:
                                isolated = block
                                reply = {"isolated": isolated}
                            case {"lose": str(payload)}:
                                lose = payload
                                reply = {"armed": lose}
                            case {"hop": _} if isolated:
                                continue
                            case _:
                                reply = handler.dispatch(data)
                                if lose and isinstance(hop := data.get("hop"), dict) and hop.get("payload") == lose:
                                    lose = ""
                                    continue
                    except (KeyError, ValueError, TypeError):
                        reply = {"done": asdict(Response("rejected"))}
                    channel.sendall(_encode(reply))


class Peer:
    def __init__(self, handler: Handler) -> None:
        with socket.create_server((_HOST, 0)) as listener:
            self.address = Address(listener.getsockname()[1], secrets.token_bytes(32))
            self.process = multiprocessing.get_context("spawn").Process(
                target=_listen, args=(listener, self.address.ticket, handler), daemon=True)
            self.process.start()

    def close(self, expected: int = 0) -> None:
        try:
            if not expected and self.process.is_alive():
                self.address.send({"stop": True})
            self.process.join(timeout=_TIMEOUT)
            if self.process.exitcode != expected:
                raise RuntimeError(f"peer exited with {self.process.exitcode}, expected {expected}")
        finally:
            if self.process.is_alive():
                self.process.terminate()
                self.process.join(timeout=5)
            self.process.close()
