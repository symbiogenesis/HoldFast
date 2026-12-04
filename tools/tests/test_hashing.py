# SPDX-License-Identifier: Apache-2.0
"""SHA-256 byte, stream, and Git-object hashing parity across CNG and hashlib paths."""

import hashlib
import io
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from tests.harness import Case, ensure
from toolchain import hashing

INDEPENDENT_CASES = True


def _digest_bytes_and_streams() -> None:
    samples = (
        b"",
        b"x",
        b"\x00abc\x00def\x00",
        b"holdfast" * 17,
        bytes(range(256)) * 300,
        bytes(range(256)) * 9000,
    )
    for sample in samples:
        expected = hashlib.sha256(sample).hexdigest()
        ensure(
            hashing.sha256_bytes(sample) == expected,
            "sha256_bytes must match hashlib.sha256",
        )
        ensure(
            hashing.sha256_bytes(bytearray(sample)) == expected,
            "sha256_bytes must support bytearray inputs",
        )
        ensure(
            hashing.sha256_bytes(memoryview(sample)) == expected,
            "sha256_bytes must support memoryview inputs",
        )
        ensure(
            hashing.digest_stream(io.BytesIO(sample), chunk_size=1024) == (expected, len(sample)),
            "digest_stream must match hashlib.sha256 and byte count across chunk boundaries",
        )
    large = bytes(range(256)) * 5000
    expected_large = hashlib.sha256(large).hexdigest()
    with ThreadPoolExecutor(max_workers=8) as pool:
        results = list(pool.map(hashing.sha256_bytes, [large] * 16))
    ensure(
        all(item == expected_large for item in results),
        "concurrent sha256_bytes calls must produce identical SHA-256 digests",
    )


def _file_and_git_digests() -> None:
    small = b"holdfast-small-payload\n\x00"
    large = bytes(range(256)) * 6000  # > 1 MiB multi-chunk path
    with tempfile.TemporaryDirectory(prefix="holdfast-hashing-") as td:
        root = Path(td).resolve()
        for name, payload in (("small.bin", small), ("large.bin", large)):
            target = root / name
            target.write_bytes(payload)
            expected_sha256 = hashlib.sha256(payload).hexdigest()
            expected_git = hashlib.sha1(
                f"blob {len(payload)}\0".encode("ascii") + payload,
                usedforsecurity=False,
            ).hexdigest()
            ensure(
                hashing.file_sha256(target) == expected_sha256,
                f"file_sha256 mismatch for {name}",
            )
            ensure(
                hashing.file_git_and_sha256(target, "sha1") == (expected_git, expected_sha256),
                f"file_git_and_sha256 mismatch for {name}",
            )


def cases() -> list[Case]:
    return [
        Case("digest-bytes-and-streams", _digest_bytes_and_streams),
        Case("file-and-git-digests", _file_and_git_digests),
    ]
