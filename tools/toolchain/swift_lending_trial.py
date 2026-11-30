# SPDX-License-Identifier: Apache-2.0
"""Compare Swift borrowing iteration with a view into the original input."""

import re
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from toolchain.hashing import sha256_bytes


VERSION = "6.4.2"
FIXTURE = "swift_lending_trial.swift"
FLAGS = ("-swift-version", "6", "-enable-experimental-feature", "Lifetimes")
EXCLUSIVITY = r"exclusive access|overlapping access|access conflict"
LIFETIME_ESCAPE = r"lifetime.*(?:escape|outlive)|(?:escape|outlive).*lifetime"
OBSERVATIONS = {"hit_count": 1, "hit_byte": 8, "exhaustion_count": 0, "empty_count": 0, "two_step_sum": 11}


def _invoke(command: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, capture_output=True, text=True, encoding="utf-8", timeout=120, check=False)


def _check_refusal(
    command: list[str], define: str, marker: str, diagnostic: str, source_lines: list[str],
) -> dict[str, object]:
    result = _invoke([*command, "-D", define])
    errors = [(int(line), message) for line, message in
              re.findall(rf"{re.escape(FIXTURE)}:(\d+):\d+: error: ([^\n]+)", result.stderr)]
    if result.returncode != 1 or not errors or any(
        not 0 < line <= len(source_lines)
        or not source_lines[line - 1].endswith(f"// {marker}")
        or not re.search(diagnostic, message, re.IGNORECASE)
        for line, message in errors
    ):
        raise ValueError(f"{define}: expected the marked borrowing refusal\n{result.stderr}")
    return {"cfg": define, "decision": "rejected",
            "diagnostics": [{"line": line, "message": message} for line, message in errors]}


def compare_swift(root: Path, compiler: str) -> dict[str, object]:
    """Replay the exact Swift fixture and report its decisions and runtime observations."""
    source = (root / "tools" / "tests" / "fixtures" / FIXTURE).read_bytes()
    report: dict[str, object] = {
        "endpoint": "swift-lending-comparison",
        "swiftc": {"pinned_version": VERSION, "flags": FLAGS},
        "sources_sha256": {FIXTURE: sha256_bytes(source)},
    }
    swiftc = shutil.which(compiler)
    if swiftc is None:
        return report | {"decision": "unsupported", "reason": f"Swift {VERSION} compiler is unavailable"}
    version = _invoke([swiftc, "--version"])
    report["swiftc"] = {"pinned_version": VERSION, "version": (version.stdout or version.stderr).strip(), "flags": FLAGS}
    if version.returncode or not re.search(rf"\bSwift version {re.escape(VERSION)}(?=\s|$)", version.stdout):
        return report | {"decision": "unsupported", "reason": f"expected a working Swift {VERSION} compiler"}

    source_lines = source.decode("utf-8").splitlines()
    with TemporaryDirectory(prefix="holdfast-swift-lending-") as temp:
        directory = Path(temp)
        fixture = directory / FIXTURE
        fixture.write_bytes(source)
        binary = directory / "trial.exe"
        command = [swiftc, *FLAGS, "-module-cache-path", str(directory / "module-cache"),
                   str(fixture), "-o", str(binary)]
        accepted = _invoke(command)
        if accepted.returncode:
            raise ValueError(f"positive Swift borrowing trial did not compile\n{accepted.stderr}")
        replay = _invoke([str(binary)])
        if replay.returncode or replay.stdout.split() != [str(value) for value in OBSERVATIONS.values()]:
            raise ValueError(f"positive Swift borrowing trial did not match its observations\n"
                             f"{replay.stdout}{replay.stderr}")
        report["results"] = [
            {"cfg": None, "decision": "accepted", "observations": OBSERVATIONS},
            _check_refusal(command, "TRIAL_OVERLAP", "overlap diagnostic", EXCLUSIVITY, source_lines),
            _check_refusal(command, "TRIAL_SAME_SCOPE", "same-scope diagnostic", EXCLUSIVITY, source_lines),
            _check_refusal(command, "TRIAL_ESCAPE", "escape diagnostic", LIFETIME_ESCAPE, source_lines),
        ]
    return report
