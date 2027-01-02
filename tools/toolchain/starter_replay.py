# SPDX-License-Identifier: Apache-2.0
"""Rehearse the [installed lookup lesson](../../examples/lookup/README.md) against a cold bundle."""

import io
import json
import os
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from time import perf_counter_ns
from typing import cast

import starter
from toolchain import lookup_lesson as lesson
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.protocol_json import decode_message, encode_message, read_frame

type Object = dict[str, object]
_TOOLS = "tools/starter.py"
_WORKSPACE = "lesson"
_LOCK = f"lesson/{lesson.LOCK}"
_EDIT = "lesson/edited.lock.json"


@dataclass
class _Run:
    directory: Path
    steps: list[Object] = field(default_factory=list)

    def invoke(self, *args: str, wire: bytes = b"", refusal: tuple[str, ...] | None = None) -> bytes:
        command = [sys.executable, "-I", "-B", _TOOLS, *args]
        start = perf_counter_ns()
        process = subprocess.run(command, input=wire, capture_output=True, cwd=self.directory, check=False,
                                 env={k: v for k, v in os.environ.items() if k not in {
                                     "PYTHONPATH", "VIRTUAL_ENV", "_VOS_TOOL_ENV", "UV_PROJECT_ENVIRONMENT",
                                 }}, timeout=240)
        stderr = process.stderr.decode("utf-8", errors="replace")
        self.steps.append({"args": list(args), "elapsed_ns": perf_counter_ns() - start,
                           "exit": process.returncode, "stdout_sha256": sha256_bytes(process.stdout),
                           "stderr_sha256": sha256_bytes(process.stderr)})
        if process.returncode != int(refusal is not None) or any(note not in stderr for note in refusal or ()):
            detail = stderr or process.stdout.decode("utf-8", errors="replace")
            raise ValueError(f"installed command {args} exited {process.returncode}: {detail[-2048:]}")
        return process.stdout

    def suite(self, command: str, *filters: str, workspace: str = _WORKSPACE, stale: bool = False) -> list[Object]:
        report = json.loads(self.invoke("holdfast", command, workspace, *filters, "--format", "json",
                                        refusal=() if stale else None))
        rows = lesson.cases(report)
        if (report["schema"] != "holdfast-tests/1" or report["listed"]
                or report["target_sha256"] != file_sha256(self.directory / starter.TEMPLATE)):
            raise ValueError("expected execution of the installed lookup suite")
        if stale:
            row, = rows
            if (row["name"] != lesson.PROOF or row["status"] != "failed"
                    or "stale package lock" not in str(row.get("detail"))):
                raise ValueError(f"wrong refusal for the changed provider: {row}")
        elif any(row["status"] != "passed" for row in rows):
            raise ValueError(f"incomplete installed lookup run: {rows}")
        return rows

    def explain(self, *notes: str) -> None:
        self.invoke("lock-package", _WORKSPACE, "settings", "v1", "--output", _EDIT)
        self.invoke("build-package", _WORKSPACE, _EDIT, "--explain", refusal=notes)

    def packets(self) -> Object:
        from toolchain import release_closure

        source = (self.directory / "examples/first_slice.hf").read_text(encoding="utf-8")
        traces, refusals = [], []
        for packet, expected in release_closure._WALKTHROUGH_TRACES:
            observed = self.invoke("packet-example", packet)
            if expected not in observed.decode("ascii"):
                raise ValueError(f"installed packet trace mismatch for {packet}")
            traces.append(sha256_bytes(observed))
        for name, before, after, diagnostic in release_closure._WALKTHROUGH_EDITS:
            if source.count(before) != 1:
                raise ValueError(f"ambiguous installed packet edit: {name}")
            (self.directory / "edited.hf").write_bytes(source.replace(before, after).encode())
            self.invoke("packet-example", "56 02 6B", "--source", "edited.hf", refusal=("type:", diagnostic))
            refusals.append(name)
        return {"trace_sha256": traces, "refusals": refusals}

    def editor(self, caller: Path, provider: Path, edit: bytes) -> Object:
        uri = caller.as_uri()
        original = caller.read_bytes()
        messages: list[Object] = [
            {"id": 1, "method": "initialize", "params": {"capabilities": {}}},
            {"method": "initialized", "params": {}},
            {"method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": uri, "languageId": "holdfast", "version": 1, "text": original.decode(),
            }}},
        ]
        for version, text in ((2, edit), (3, original)):
            messages.append({"method": "textDocument/didChange", "params": {
                "textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": text.decode()}],
            }})
        messages.extend([{"id": 2, "method": "shutdown"}, {"method": "exit"}])
        wire = b"".join(encode_message({"jsonrpc": "2.0", **item}) for item in messages)
        reply = io.BytesIO(self.invoke("lsp", _WORKSPACE, _LOCK, wire=wire))
        notifications = []
        while (frame := read_frame(reply)) is not None:
            message = decode_message(frame)
            if message.get("method") == "textDocument/publishDiagnostics":
                notifications.append(cast("Object", message["params"]))
        if ([(item["uri"], item["version"]) for item in notifications] != [(uri, 1), (uri, 2), (uri, 3)]
                or notifications[0]["diagnostics"] or notifications[-1]["diagnostics"]
                or caller.read_bytes() != original):
            raise ValueError(f"unexpected installed editor lifecycle: {notifications}")
        failure, = cast("list[Object]", notifications[1]["diagnostics"])
        data = cast("Object", failure["data"])
        related, = cast("list[Object]", failure["relatedInformation"])
        location = cast("Object", related["location"])
        if (data["source_sha256"] != sha256_bytes(edit) or data["provider_sha256"] != file_sha256(provider)
                or data["lock_sha256"] != file_sha256(self.directory / _LOCK) or data["role"] != "precondition"
                or cast("Object", failure["range"])["start"] != {"line": 70, "character": 11}
                or location["uri"] != provider.as_uri()
                or cast("Object", location["range"])["start"] != {"line": 8, "character": 4}):
            raise ValueError(f"wrong installed editor locations: {failure}")
        return {"call": failure["range"], "requirement": location["range"], "cleared_on_repair": True}


def rehearse(bundle: Path, manifest_digest: str) -> Object:
    """Run the shipped entry points in a new installation with no Git checkout."""
    with tempfile.TemporaryDirectory(prefix="holdfast-install-") as tmp:
        install = Path(tmp) / "installed tools"
        run = _Run(bundle / "artifacts")
        run.invoke("install", str(install), manifest_digest)
        run.directory = install
        run.invoke("verify")
        run.invoke("new", "lesson")
        build = json.loads(run.invoke("build-package", _WORKSPACE, _LOCK))
        baseline = run.suite("test")
        native, proof = baseline
        observations = cast("Object", native["observations"])
        if (native["name"] != lesson.NATIVE or native["kind"] != "integration"
                or native["endpoint"] != "native-c11-observation" or observations["stdout"] != lesson.EXPECTED_STDOUT
                or set(cast("Object", observations["optimizations"])) != {"-O0", "-O2"}
                or proof["name"] != lesson.PROOF or proof["kind"] != "proof" or proof["endpoint"] != "source-verified"
                or proof["kernel_assumptions"] != [] or cast("int", proof["checked_claims"]) <= 0
                or proof["lock_sha256"] != build["lock_sha256"] or build["status"] != "elaborated"
                or proof["lock_sha256"] != file_sha256(install / _LOCK)):
            raise ValueError("installed lookup cases did not establish the expected results")
        workspace = install / _WORKSPACE
        caller, provider = workspace / lesson.CALLER, workspace / lesson.SEARCH
        original, search = caller.read_bytes(), provider.read_bytes()
        edits = lesson.edits(workspace)
        editor = run.editor(caller, provider, edits[lesson.CALLER])
        caller.write_bytes(edits[lesson.CALLER])
        run.explain("Settings.Lookup:71:12", "Unproved precondition", "Sequences.Search:9:5")
        caller.write_bytes(original)
        if run.suite("verify") != [proof]:
            raise ValueError("repaired proof differs from the installed baseline")
        provider.write_bytes(edits[lesson.SEARCH])
        edited, = run.suite("test", "--integration")
        if (edited["name"] != lesson.NATIVE or edited["source_sha256"] != file_sha256(provider)
                or edited["harness_sha256"] != native["harness_sha256"] or edited["observations"] != observations):
            raise ValueError("the native search changed after removing the guarantee")
        run.explain("Settings.Lookup:29:5", "Unproved postcondition")
        provider.write_bytes(search.replace(b"LowerBound", b"NewCut"))
        run.suite("verify", stale=True)
        run.explain("Settings.Lookup", "Search.LowerBound")
        run.invoke("new", "recovered")
        recovered = json.loads(run.invoke("build-package", "recovered", f"recovered/{lesson.LOCK}"))
        if recovered != build or run.suite("test", workspace="recovered") != baseline:
            raise ValueError("offline recovery changed the installed build, native test or proof")
        packets = run.packets()
        run.invoke("verify")
        return {"scope": "automated-installed-lookup", "manifest_sha256": manifest_digest,
                "steps": run.steps, "editor": editor, "checked_claims": proof["checked_claims"],
                "kernel_assumptions": proof["kernel_assumptions"], "recovered": True,
                "native": observations, "lock_sha256": proof["lock_sha256"],
                "packets": packets, "participant_trial": "pending"}
