# SPDX-License-Identifier: Apache-2.0
"""Identify the Node.js executable used by independent qualification tools."""

from pathlib import Path

from toolchain.hashing import file_sha256

VERSION = "v22.23.5"
LINUX_ARM64_SHA256 = "bb71f797d1b3d156d012c59b152c413cf7d4940156cafcde28f1731201ceaf1c"


def require(executable: Path) -> Path:
    resolved = executable.resolve()
    if not resolved.is_file() or file_sha256(resolved) != LINUX_ARM64_SHA256:
        raise ValueError(f"qualification requires the pinned Node.js {VERSION} Linux ARM64 executable")
    return resolved
