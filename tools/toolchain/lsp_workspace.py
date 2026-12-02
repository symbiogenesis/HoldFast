# SPDX-License-Identifier: Apache-2.0
"""Bounded LSP definition lookup through the checked mathematical package resolver."""

import sys
from collections.abc import Callable, Mapping, Set
from os.path import normpath
from pathlib import Path
from typing import cast

from toolchain._isolated_worker import IsolatedBatchWorker, write_batch_reply
from toolchain.ast import HoldFastError
from toolchain.hashing import sha256_bytes
from toolchain.lsp_services import InspectionError, Position
from toolchain.package_navigation import Navigation
from toolchain.protocol_json import MAX_BODY_BYTES, decode_message, encode_body
from toolchain.source import SourceSnapshot

type Definition = Callable[
    [SourceSnapshot, Position, Mapping[str, SourceSnapshot], Set[str]], dict[str, object] | None,
]

_WORKER = IsolatedBatchWorker()
_TIMEOUT_SECONDS = 15


def _local_path(uri: str) -> Path | None:
    if not uri.startswith("file://"):
        return None
    try:
        return Path(normpath(Path.from_uri(uri)))
    except ValueError:
        return None


def definition(workspace: Path, lock: Path, snapshot: SourceSnapshot, position: Position,
               documents: Mapping[str, SourceSnapshot], desynchronized: Set[str]) -> dict[str, object] | None:
    path = _local_path(snapshot.uri)
    if path is None or workspace not in path.parents:
        return None
    overlays = {
        uri: None if uri in desynchronized else sha256_bytes(document.source)
        for uri, document in documents.items()
    }
    request = encode_body({"uri": snapshot.uri, "offset": snapshot.position_byte_offset(*position),
                           "overlays": overlays})
    tools = Path(__file__).resolve().parents[1]
    script = (f"import sys; sys.path.insert(0, {str(tools)!r}); "
              "from toolchain.lsp_workspace import serve_batch; serve_batch()")
    args = [sys.executable, "-I", "-c", script, str(workspace), str(lock)]
    try:
        response = _WORKER.run(
            command=args, key=tuple(args), header=request + b"\n", payload=b"",
            timeout_seconds=_TIMEOUT_SECONDS, max_body_bytes=MAX_BODY_BYTES,
            error_message="Locked package definition unavailable",
        )
        return cast("dict[str, object] | None", decode_message(response)["location"])
    except ValueError as error:
        raise InspectionError("Locked package definition unavailable") from error


def _lookup(workspace: Path, lock: Path, request: dict[str, object]) -> dict[str, object] | None:
    from toolchain import packages

    nav = Navigation()
    root = Path(__file__).resolve().parents[2]
    _, closure, _ = packages.checked_modules(root, workspace, lock, navigation=nav)
    paths = {}
    for name, raw in packages._object(closure.lock["packages"], "packages").items():
        package = packages._object(raw, "package")
        for module, filename in packages._object(package["modules"], "modules").items():
            paths[module] = workspace / name / str(package["revision"]) / str(filename)
    modules = {path: module for module, path in paths.items()}
    primary = modules.get(_local_path(cast("str", request["uri"])))
    if primary is None:
        return None

    for uri, digest in packages._object(request["overlays"], "open overlays").items():
        module = modules.get(_local_path(uri))
        if module is not None and digest != sha256_bytes(closure.sources[module]):
            raise InspectionError("Open module differs from the locked package source")

    offset = cast("int", request["offset"])
    targets = {target for use, target in nav.references if use.module == primary and use.start <= offset < use.end}
    targets.update(site for site in nav.declarations if site.module == primary and site.start <= offset < site.end)
    if not targets:
        return None
    if len(targets) != 1:
        raise InspectionError("Ambiguous package definition")
    target, = targets
    source = closure.sources[target.module]
    if source[target.start:target.end] != nav.declarations[target].name.encode("utf-8"):
        raise InspectionError("Package definition differs from its authored source")
    document = SourceSnapshot(paths[target.module].as_uri(), 0, source.decode("utf-8"), 1)
    return {"uri": document.uri, "range": {"start": document.byte_position(target.start),
                                          "end": document.byte_position(target.end)}}


def serve_batch() -> None:
    workspace, lock = map(Path, sys.argv[1:])
    while (body := sys.stdin.buffer.readline(MAX_BODY_BYTES + 2)).endswith(b"\n"):
        try:
            location = _lookup(workspace, lock, decode_message(body[:-1]))
            payload = encode_body({"location": location})
        except (HoldFastError, OSError, RuntimeError, TypeError, ValueError):
            write_batch_reply(sys.stdout.buffer, 1, b"")
        else:
            write_batch_reply(sys.stdout.buffer, 0, payload)
