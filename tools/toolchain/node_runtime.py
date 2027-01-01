# SPDX-License-Identifier: Apache-2.0
"""Identify the Node.js executable used by independent qualification tools."""

from pathlib import Path

from toolchain.hashing import file_sha256

VERSION = "v26.15.1"
LINUX_ARM64_SHA256 = "62ef2e996f2243b00e542354359321a1fad6325906847ae49f6df1db3c2b5f5b"
HEADERS = {
    "node_api.h": "2d4560831e525b47b060ec8a0864ab73993df9e20215ce9f0fe7b24cd31af32a",
    "node_api_types.h": "a25356630d3058f0a0c8937d9f297e9471e037fda58c2696d8a505c2bd99cb00",
    "js_native_api.h": "82d3708ce120f8000ec34d72e1aa70b0d7d8a43027986293681374a71b2cb840",
    "js_native_api_types.h": "c12406a8c0036aefdb66b98065fc88e2e7a053c1f274deef33af6c26c099b933",
}


def require(executable: Path) -> Path:
    resolved = executable.resolve()
    if not resolved.is_file() or file_sha256(resolved) != LINUX_ARM64_SHA256:
        raise ValueError(f"qualification requires the pinned Node.js {VERSION} Linux ARM64 executable")
    return resolved
