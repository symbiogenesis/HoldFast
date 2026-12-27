# SPDX-License-Identifier: Apache-2.0
"""Identify the Node.js executable used by independent qualification tools."""

from pathlib import Path

from toolchain.hashing import file_sha256

VERSION = "v22.24.0"
LINUX_ARM64_SHA256 = "1c6d564647e74cc38562d7d7b163a7bd81261a67a2adbe2b535129f0b560a7a4"
HEADERS = {
    "node_api.h": "2d4560831e525b47b060ec8a0864ab73993df9e20215ce9f0fe7b24cd31af32a",
    "node_api_types.h": "088766b3cf1f0cd9b292c361ad30f7a04e7cc6db35a20ca52c572c1adf9635e7",
    "js_native_api.h": "624b39a85f0fe332f7cc1eb537e98f0e119be8503c742265fef6bdd53893adc8",
    "js_native_api_types.h": "c63d227f42878411e2a291ce81e0adf83ce57b81c0ea806740108b979b741156",
}


def require(executable: Path) -> Path:
    resolved = executable.resolve()
    if not resolved.is_file() or file_sha256(resolved) != LINUX_ARM64_SHA256:
        raise ValueError(f"qualification requires the pinned Node.js {VERSION} Linux ARM64 executable")
    return resolved
