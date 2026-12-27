# SPDX-License-Identifier: Apache-2.0
"""Identify the Node.js executable used by independent qualification tools."""

from pathlib import Path

from toolchain.hashing import file_sha256

VERSION = "v22.24.0"
LINUX_ARM64_SHA256 = "1c6d564647e74cc38562d7d7b163a7bd81261a67a2adbe2b535129f0b560a7a4"


def require(executable: Path) -> Path:
    resolved = executable.resolve()
    if not resolved.is_file() or file_sha256(resolved) != LINUX_ARM64_SHA256:
        raise ValueError(f"qualification requires the pinned Node.js {VERSION} Linux ARM64 executable")
    return resolved
