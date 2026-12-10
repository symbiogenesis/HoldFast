# SPDX-License-Identifier: Apache-2.0
"""Fail-closed OS containment helper for untrusted proof replay and red-team probes."""

from __future__ import annotations

import shutil
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import Literal

SandboxMode = Literal["auto", "require", "off"]


class SandboxUnavailableError(RuntimeError):
    """Raised when fail-closed OS containment is required but unavailable."""


def probe_sandbox() -> dict[str, object]:
    """Probe whether Linux bubblewrap OS containment is available and functional."""
    if sys.platform == "win32":
        return {
            "backend": "none",
            "available": False,
            "reason": "bubblewrap containment requires Linux/WSL",
        }
    bwrap = shutil.which("bwrap")
    if bwrap is None:
        return {
            "backend": "none",
            "available": False,
            "reason": "bwrap executable not found on PATH",
        }
    try:
        probe = subprocess.run(
            [bwrap, "--unshare-all", "--ro-bind", "/", "/", "/bin/true"],
            capture_output=True,
            text=True,
            check=False,
            timeout=10,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return {
            "backend": "none",
            "available": False,
            "reason": f"bwrap probe failed: {exc}",
        }
    if probe.returncode != 0:
        detail = (probe.stderr or probe.stdout).strip() or f"exit {probe.returncode}"
        return {
            "backend": "none",
            "available": False,
            "reason": f"bwrap unshare unavailable: {detail}",
        }
    return {
        "backend": "linux_bwrap",
        "executable": bwrap,
        "available": True,
        "reason": "ok",
    }


def wrap_command(
    argv: Sequence[str],
    *,
    work_dir: Path,
    ro_binds: Sequence[Path] = (),
    mode: SandboxMode = "auto",
) -> tuple[list[str], dict[str, object]]:
    """Wrap an untrusted subprocess under bubblewrap or emit explicit taint metadata."""
    base_argv = list(argv)
    if mode == "off":
        return base_argv, {
            "elaboration_sandbox": "disabled",
            "tainted": True,
            "taint_reasons": ["unsandboxed_elaboration"],
        }

    probe = probe_sandbox()
    if probe.get("available") is True:
        bwrap = str(probe.get("executable") or "bwrap")
        wrapped: list[str] = [
            bwrap,
            "--unshare-all",
            "--die-with-parent",
            "--new-session",
            "--tmpfs",
            "/tmp",  # noqa: S108
            "--dev",
            "/dev",
            "--proc",
            "/proc",
        ]
        for system_dir in ("/usr", "/bin", "/lib", "/lib64", "/etc"):
            if Path(system_dir).exists():
                wrapped.extend(["--ro-bind", system_dir, system_dir])
        for bind in ro_binds:
            resolved = bind.resolve()
            wrapped.extend(["--ro-bind", str(resolved), str(resolved)])
        resolved_work = work_dir.resolve()
        wrapped.extend(["--bind", str(resolved_work), str(resolved_work), "--chdir", str(resolved_work), "--", *base_argv])
        return wrapped, {
            "elaboration_sandbox": "linux_bwrap",
            "tainted": False,
            "taint_reasons": [],
        }

    reason = str(probe.get("reason", "OS sandbox unavailable"))
    if mode == "require":
        raise SandboxUnavailableError(f"fail-closed OS containment unavailable: {reason}")
    return base_argv, {
        "elaboration_sandbox": "unsandboxed",
        "tainted": True,
        "taint_reasons": ["unsandboxed_elaboration"],
        "sandbox_unavailable_reason": reason,
    }
