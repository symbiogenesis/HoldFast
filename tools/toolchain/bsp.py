# SPDX-License-Identifier: Apache-2.0
"""Build Server Protocol projection of the offline mathematical package graph."""

import contextlib
import json
import os
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import BinaryIO, cast

from toolchain import packages, parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import unique_object
from toolchain.protocol_json import MAX_BODY_BYTES, decode_message, encode_message, read_frame

type Object = dict[str, object]
type Send = Callable[[Object], None]
VERSION = "2.1.1"
MAX_CONFIGURATIONS = 8
BUILD_SECONDS = 180
COMPILE_OK = 1
COMPILE_ERROR = 2
COMPILE_CANCELLED = 3
# A JSON string can encode each input byte using a six-byte Unicode escape.
MAX_BUNDLE = 6 * packages.MAX_GENERATED_BYTES + MAX_BODY_BYTES


def _object(value: object) -> Object:
    if not isinstance(value, dict):
        raise TypeError("expected an object")
    return cast("Object", value)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class LockedConfiguration:
    lock_path: Path
    lock_digest: str
    name: str
    revision: str
    lock: Object

    def target_uri(self, name: str) -> str:
        return f"holdfast-build:{self.lock_digest}/{name}"

    def check_current(self, workspace: Path, producer: Object) -> None:
        if sha256_bytes(packages._read(self.lock_path, packages.MAX_INPUT_BYTES)) != self.lock_digest:
            raise ValueError("package lock changed; reopen the workspace")
        packages.resolve(workspace, self.name, self.revision, producer, locked=self.lock)


class BuildGraph:
    def __init__(self, root: Path, workspace: Path, locks: list[Path], store: Path) -> None:
        self.root = root
        self.workspace = workspace.resolve(strict=True)
        self.store = store
        self.configurations: list[LockedConfiguration] = []
        self.generated_digests: dict[str, dict[str, str]] = {}
        if not 1 <= len(locks) <= MAX_CONFIGURATIONS:
            raise ValueError("supply one to eight package locks")
        for path in locks:
            raw, lock, name, revision = packages.read_lock(path)
            config = LockedConfiguration(path.resolve(strict=True), sha256_bytes(raw), name, revision, lock)
            if any(config.lock_digest == prior.lock_digest for prior in self.configurations):
                raise ValueError("duplicate package configuration")
            self.configurations.append(config)

    def check_configurations(self, configurations: list[LockedConfiguration]) -> None:
        with parser.cached_build(self.root) as compiled:
            producer = packages._producer(self.root, compiled)
            for config in configurations:
                config.check_current(self.workspace, producer)

    def targets(self) -> Object:
        self.check_configurations(self.configurations)
        targets: list[Object] = []
        for config in self.configurations:
            for name, value in _object(config.lock["packages"]).items():
                row = _object(value)
                directory = packages.package_directory(self.workspace, config.lock, name)
                targets.append({
                    "id": {"uri": config.target_uri(name)}, "displayName": f"{name}@{row['revision']}",
                    "baseDirectory": directory.as_uri(), "tags": ["library"], "languageIds": ["holdfast"],
                    "dependencies": [{"uri": config.target_uri(dep)} for dep in sorted(_object(row["dependencies"]))],
                    "capabilities": {"canCompile": name == config.name},
                    "dataKind": "holdfast-locked-package",
                    "data": {"lockUri": config.lock_path.as_uri(), "lockSha256": config.lock_digest,
                             "edition": row["edition"], "target": row["target"], "instance": row["instance"],
                             "inputs": row["files"], "producer": config.lock["producer"]},
                })
        return {"targets": targets}

    def select_targets(self, params: Object) -> list[tuple[LockedConfiguration, str]]:
        identifiers = params.get("targets")
        if not isinstance(identifiers, list) or not 1 <= len(identifiers) <= MAX_CONFIGURATIONS * packages.MAX_PACKAGES:
            raise ValueError("expected a bounded, nonempty target selection")
        available = {config.target_uri(name): (config, name) for config in self.configurations
                     for name in _object(config.lock.get("packages"))}
        selected = []
        seen: set[str] = set()
        for target in identifiers:
            uri = _object(target).get("uri")
            if not isinstance(uri, str) or uri not in available or uri in seen:
                raise ValueError("unknown, stale or duplicate build target")
            seen.add(uri)
            selected.append(available[uri])
        return selected

    def sources(self, params: Object) -> Object:
        selected = self.select_targets(params)
        self.check_configurations(list({config.lock_digest: config for config, _ in selected}.values()))
        items: list[Object] = []
        for config, name in selected:
            row = _object(_object(config.lock["packages"])[name])
            base = packages.package_directory(self.workspace, config.lock, name)
            files: list[Object] = []
            generated = self.generated_digests.get(config.lock_digest, {})
            inputs = dict(_object(row["modules"]))
            inputs.update({module: _object(receipt)["input"]
                           for module, receipt in _object(row.get("mappings", {})).items()})
            for module, relative in inputs.items():
                files.append({"uri": (base / str(relative)).as_uri(), "kind": 1, "generated": False})
                if module in generated:
                    path = self.store / config.lock_digest / f"{module}.v"
                    if sha256_bytes(packages._read(path, packages.MAX_GENERATED_BYTES)) != generated[module]:
                        raise ValueError("generated source changed after compilation")
                    files.append({"uri": path.as_uri(), "kind": 1, "generated": True})
            items.append({"target": {"uri": config.target_uri(name)}, "sources": files, "roots": [base.as_uri()]})
        return {"items": items}

    def prepare_outputs(self, config: LockedConfiguration, directory: Path, batch: Object) -> tuple[Object, dict[str, str]]:
        raw = packages._read(directory / "bundle.json", MAX_BUNDLE)
        bundle = _object(json.loads(raw, object_pairs_hook=unique_object))
        if (batch.get("status") != "elaborated" or batch.get("lock_sha256") != config.lock_digest
                or bundle.get("schema") != 1 or bundle.get("lock_sha256") != config.lock_digest):
            raise ValueError("batch verdict does not match the selected lock")
        outputs = _object(bundle.get("modules"))
        receipts = _object(batch.get("modules"))
        modules = {}
        for value in _object(config.lock["packages"]).values():
            row = _object(value)
            for module, rel in _object(row["modules"]).items():
                modules[module] = (row["instance"], _object(row["files"])[str(rel)])
            for module, receipt in _object(row.get("mappings", {})).items():
                modules[module] = (row["instance"], _object(receipt)["source_sha256"])
        if receipts.keys() != modules.keys() or outputs.keys() != modules.keys():
            raise ValueError("incomplete batch module inventory")
        order = batch.get("build_order")
        if (not isinstance(order, list) or len(order) != len(modules)
                or not all(isinstance(name, str) for name in order) or set(order) != modules.keys()):
            raise ValueError("incomplete batch module order")
        digests = {}
        for module, (instance, source_hash) in modules.items():
            gallina = outputs[module]
            if not isinstance(gallina, str):
                raise TypeError("invalid Gallina output")
            data = gallina.encode("utf-8")
            digest = sha256_bytes(data)
            if receipts[module] != {"instance": instance, "source_sha256": source_hash, "gallina_sha256": digest}:
                raise ValueError("batch output does not match the locked module and artifact identities")
            (directory / f"{module}.v").write_bytes(data)
            digests[module] = digest
        destination = self.store / config.lock_digest
        if destination.exists():
            for path in directory.iterdir():
                if path.read_bytes() != packages._read(destination / path.name, MAX_BUNDLE):
                    raise ValueError("previously published build output changed")
        return {"batch": batch, "bundleUri": (destination / "bundle.json").as_uri(),
                "bundleSha256": sha256_bytes(raw)}, digests


def _run_batch(
    graph: BuildGraph, config: LockedConfiguration, directory: Path, cancel: threading.Event,
) -> tuple[int, Object]:
    command = [sys.executable, str(graph.root / "tools/run.py"), "holdfast-parser", "build-package",
               str(graph.workspace), str(config.lock_path), "--output", str(directory / "bundle.json")]
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr, subprocess.Popen(
        command, cwd=graph.root, stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
        start_new_session=True,
    ) as process:
        deadline = time.monotonic() + BUILD_SECONDS
        try:
            while process.poll() is None:
                if cancel.wait(0.05):
                    return COMPILE_CANCELLED, {"message": "build cancelled"}
                if time.monotonic() >= deadline:
                    raise ValueError("batch build exceeded its time budget")
        finally:
            if process.poll() is None:
                if sys.platform == "win32":
                    process.kill()
                else:
                    with contextlib.suppress(ProcessLookupError):
                        os.killpg(process.pid, signal.SIGKILL)
                process.wait(timeout=10)
        if process.returncode:
            stderr.seek(0)
            return COMPILE_ERROR, {"exitCode": process.returncode, "message": stderr.read(4096).decode("utf-8", "replace").strip()}
        stdout.seek(0)
        return COMPILE_OK, decode_message(stdout.read(MAX_BODY_BYTES + 1))


class BuildServer:
    def __init__(self, graph: BuildGraph, send: Send) -> None:
        self.graph, self.send = graph, send
        self.phase = "new"
        self.lock = threading.Lock()
        self.active: tuple[object, threading.Event] | None = None
        self.worker: threading.Thread | None = None

    def stop(self) -> None:
        with self.lock:
            if self.active:
                self.active[1].set()
        if self.worker is not None:
            self.worker.join()

    def compile(self, request: object, params: Object) -> None:
        selected = self.graph.select_targets(params)
        if len(selected) != 1 or selected[0][0].name != selected[0][1] or params.get("arguments"):
            raise ValueError("compile one configured root with its exact locked arguments")
        origin = params.get("originId")
        if origin is not None and (not isinstance(origin, str) or len(origin) > 1024):
            raise ValueError("invalid build origin")
        config = selected[0][0]
        cancelled = threading.Event()

        def work() -> None:
            result: Object = {"dataKind": "holdfast-batch-build"}
            if origin is not None:
                result["originId"] = origin
            try:
                with tempfile.TemporaryDirectory(dir=self.graph.store) as temporary:
                    staging = Path(temporary)
                    status, data = _run_batch(self.graph, config, staging, cancelled)
                    digests: dict[str, str] = {}
                    if status == COMPILE_OK and not cancelled.is_set():
                        data, digests = self.graph.prepare_outputs(config, staging, data)
                        self.graph.check_configurations([config])
                    with self.lock:
                        if cancelled.is_set():
                            status, data = COMPILE_CANCELLED, {"message": "build cancelled"}
                        elif status == COMPILE_OK:
                            destination = self.graph.store / config.lock_digest
                            if not destination.exists():
                                staging.rename(destination)
                            self.graph.generated_digests[config.lock_digest] = digests
                        result.update(statusCode=status, data=data)
                        self.send({"jsonrpc": "2.0", "id": request, "result": result})
                        self.active = None
            except (OSError, RuntimeError, TypeError, ValueError, subprocess.SubprocessError) as error:
                with self.lock:
                    result.update(statusCode=COMPILE_CANCELLED if cancelled.is_set() else COMPILE_ERROR,
                                      data={"message": str(error)[:4096]})
                    self.send({"jsonrpc": "2.0", "id": request, "result": result})
                    self.active = None

        with self.lock:
            if self.active:
                raise ValueError("another build is active")
            self.active = (request, cancelled)
            self.worker = threading.Thread(target=work)
            self.worker.start()

    def handle(self, message: Object) -> int | None:
        method, request = message.get("method"), message.get("id")
        call = "id" in message
        if message.get("jsonrpc") != "2.0" or not isinstance(method, str) or (call and type(request) not in (int, str)):
            self.error(None, -32600, "invalid request")
            return None
        try:
            params = _object(message.get("params", {}))
            if method == "build/exit" and not call:
                return 0 if self.phase == "shutdown" else 1
            if method == "$/cancelRequest" and not call:
                with self.lock:
                    if self.active and type(params.get("id")) is type(self.active[0]) and params.get("id") == self.active[0]:
                        self.active[1].set()
                return None
            result = None
            if method == "build/initialize" and call and self.phase == "new":
                _require(params.get("bspVersion") == VERSION and params.get("rootUri") == self.graph.workspace.as_uri(),
                         "unsupported BSP version or mismatched workspace root")
                result = {"displayName": "HoldFast locked packages", "version": "1", "bspVersion": VERSION,
                          "capabilities": {"compileProvider": {"languageIds": ["holdfast"]}}}
                self.phase = "initializing"
            elif method == "build/initialized" and not call and self.phase == "initializing":
                self.phase = "ready"
            elif self.phase != "ready":
                if call:
                    self.error(request, -32002, "build server is not ready")
                return None
            elif method == "build/shutdown" and call:
                self.stop()
                self.phase = "shutdown"
            elif method == "buildTarget/compile" and call:
                self.compile(request, params)
                return None
            elif method in {"workspace/buildTargets", "buildTarget/sources"} and call:
                with self.lock:
                    _require(self.active is None, "build in progress; retry the graph query after completion")
                result = self.graph.targets() if method == "workspace/buildTargets" else self.graph.sources(params)
            else:
                if call:
                    self.error(request, -32601, "method not supported")
                return None
            if call:
                self.send({"jsonrpc": "2.0", "id": request, "result": result})
        except (OSError, RuntimeError, ValueError, TypeError, subprocess.SubprocessError) as error:
            if call:
                self.error(request, -32602, str(error)[:4096])
        return None

    def error(self, request: object, code: int, message: str) -> None:
        self.send({"jsonrpc": "2.0", "id": request, "error": {"code": code, "message": message}})


def serve(root: Path, workspace: Path, locks: list[Path], source: BinaryIO, output: BinaryIO) -> int:
    write_lock = threading.Lock()

    def send(message: Object) -> None:
        frame = encode_message(message)
        with write_lock:
            output.write(frame)
            output.flush()

    with tempfile.TemporaryDirectory(prefix="holdfast-bsp-") as tmp:
        server = BuildServer(BuildGraph(root, workspace, locks, Path(tmp)), send)
        try:
            while (frame := read_frame(source)) is not None:
                code = server.handle(decode_message(frame))
                if code is not None:
                    return code
        finally:
            server.stop()
    return 1
