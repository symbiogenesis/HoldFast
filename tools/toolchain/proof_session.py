# SPDX-License-Identifier: Apache-2.0
"""One bounded interactive Rocq session per [proof harness](proof_harness.py) stream."""

import contextlib
import json
import subprocess
import tempfile
from collections.abc import Generator, Mapping
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import cast

from toolchain import rocq_cache
from toolchain.hashing import file_sha256
from toolchain.jsonutil import unique_object

_MAX_RESPONSE_BYTES = 1_048_576
_MAX_ATTEMPTS = 32


class RocqCommandError(ValueError):
    """A rejected command with a well-formed response from the prover."""

    def __init__(self, code: int, message: str) -> None:
        super().__init__(message)
        self.code = code


class ProofSession:
    """Retain one immutable theorem start state across independent tactic scripts.

    The [pyrocq protocol](https://github.com/LLM4Rocq/pyrocq/blob/d894975d1a1165e6f2301904ad8889d12cf84f02/protocol.atd)
    gives each successful run its own state. Only the start state survives an attempt.
    """

    def __init__(self) -> None:
        self._resources = contextlib.ExitStack()
        self._process: subprocess.Popen[bytes] | None = None
        self._key: object = None
        self._attempts = 0
        self._request_id = 0
        self._states: list[int] = []
        self.server: Mapping[str, object] = {}
        self.initial: Mapping[str, object] = {}
        self.reused = False

    def close(self) -> None:
        self._key = None
        self._process = None
        self._states.clear()
        self.server = {}
        self.initial = {}
        self._resources.close()

    def _launch(self, executable: Path, env: dict[str, str], library: Path | None, source: str) -> Path:
        workspace = Path(self._resources.enter_context(tempfile.TemporaryDirectory(prefix="holdfast-pyrocq-step-")))
        unit = workspace / "InteractiveStep.v"
        unit.write_text(source, encoding="utf-8", newline="\n")
        if library is not None:
            (workspace / "_RocqProject").write_text(f"-Q {library} HoldFast\n", encoding="utf-8")
        self._io = self._resources.enter_context(ThreadPoolExecutor(max_workers=1))
        proc = self._resources.enter_context(subprocess.Popen(
            [str(executable), "--workspace", str(workspace)], cwd=workspace, env=env,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        ))
        # Unblock even a stuck pipe before joining the reader and removing the workspace.
        self._resources.callback(proc.kill)
        self._process = proc
        self._attempts = 0
        self._request_id = 0
        return unit

    @staticmethod
    def _exchange(proc: subprocess.Popen[bytes], payload: bytes) -> bytes:
        if proc.stdin is None or proc.stdout is None:
            raise ValueError("pyrocq-server stdio streams unavailable")
        proc.stdin.write(payload)
        proc.stdin.flush()
        return proc.stdout.readline(_MAX_RESPONSE_BYTES + 1)

    def _rpc(self, method: str, **params: object) -> Mapping[str, object]:
        proc = self._process
        if proc is None:
            raise ValueError("pyrocq-server session closed")
        self._request_id += 1
        request = {"jsonrpc": "2.0", "id": self._request_id, "method": method, "params": params}
        payload = (json.dumps(request, allow_nan=False) + "\n").encode("utf-8")
        try:
            line = self._io.submit(self._exchange, proc, payload).result(timeout=self._timeout + 1)
        except TimeoutError as error:
            raise ValueError(f"pyrocq-server timed out during {method}") from error
        if not line.endswith(b"\n") or len(line) > _MAX_RESPONSE_BYTES:
            raise ValueError(f"pyrocq-server closed or exceeded response limit during {method}")
        response = json.loads(line, object_pairs_hook=unique_object)
        if (not isinstance(response, dict) or response.get("jsonrpc") != "2.0"
                or type(response.get("id")) is not int or response["id"] != self._request_id):
            raise ValueError(f"invalid pyrocq-server response during {method}")
        if "error" in response:
            err = response["error"]
            if (not isinstance(err, dict) or type(err.get("code")) is not int
                    or not isinstance(err.get("message"), str) or "result" in response):
                raise ValueError(f"invalid pyrocq-server error during {method}")
            raise RocqCommandError(err["code"], err["message"])
        result = response.get("result")
        if method == "goals" and "result" in response and result is None:
            return {"goals": []}
        if not isinstance(result, dict):
            raise TypeError(f"invalid pyrocq-server result during {method}")
        return cast("dict[str, object]", result)

    @staticmethod
    def _state_id(state: Mapping[str, object]) -> int:
        number = state.get("st")
        if type(number) is not int or not isinstance(state.get("proof_finished"), bool):
            raise ValueError("invalid pyrocq-server state")
        return number

    def goals(self, state: Mapping[str, object]) -> Mapping[str, object]:
        result = self._rpc("goals", st=self._state_id(state))
        if not isinstance(result.get("goals"), list):
            raise TypeError("invalid pyrocq-server goals")
        return result

    def run(self, state: Mapping[str, object], tactic: str) -> Mapping[str, object]:
        next_state = self._rpc("run", st=self._state_id(state), tac=tactic, timeout=self._timeout)
        self._states.append(self._state_id(next_state))
        if len(self._states) >= 32:
            self._rpc("release", states=self._states[:-1])
            self._states = self._states[-1:]
        return next_state

    @contextlib.contextmanager
    def attempt(
        self, executable: Path, source: str, theorem: str, root: Path | None, timeout: float,
        *, reusable: bool, expected_digest: str,
    ) -> Generator[None]:
        """Discard the server on identity change, timeout, failed start or protocol error."""
        keep = False
        try:
            executable = executable.resolve(strict=True)
            library = root.resolve() / "tools" / "rocq" if root is not None else None
            if library is not None and not library.is_dir():
                library = None
            env = rocq_cache.scrubbed_checker_env()
            reusable = reusable and file_sha256(executable) == expected_digest
            key = (executable, env, library, source, theorem)
            self._timeout = timeout
            self.reused = (reusable and self._key == key and self._attempts < _MAX_ATTEMPTS
                           and self._process is not None and self._process.poll() is None)
            if not self.reused:
                self.close()
                unit = self._launch(executable, env, library, source)
                self.server = self._rpc("initialize", workspace=str(unit.parent))
                self.initial = self._rpc("start", file=str(unit), thm=theorem, timeout=timeout)
                if self.initial.get("diagnostics"):
                    raise ValueError(f"pyrocq-server reported source errors: {self.initial['diagnostics']}")
                self._key = key
            self._attempts += 1
            yield
            if reusable and self._states:
                self._rpc("release", states=self._states)
                self._states.clear()
            keep = reusable
        finally:
            if not keep:
                self.close()
