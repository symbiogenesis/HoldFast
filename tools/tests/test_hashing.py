# SPDX-License-Identifier: Apache-2.0
"""SHA-256 byte, stream, and Git-object hashing parity across CNG and hashlib paths."""

import hashlib
import io
import json
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import Mock, patch

from tests.harness import Case, ensure, raises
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


def _short_and_bounded_reads() -> None:
    class ShortReader:
        def __init__(self, data: bytes) -> None:
            self.stream = io.BytesIO(data)

        def read(self, size: int = -1, /) -> bytes:
            return self.stream.read(min(size, 3))

    payload = b"abc\0defghijk"
    for bound in (0, 7, len(payload), len(payload) + 1):
        reader = ShortReader(payload)
        expected = payload[:bound + 1]
        ensure(hashing.read_bounded(reader, bound) == expected and reader.stream.tell() == len(expected),
               "short reads must stop at EOF or one byte past the bound")
    for bound, size in ((-1, 1), (7, 0), (7, -1)):
        reader = ShortReader(payload)
        with raises(ValueError):
            hashing.read_bounded(reader, bound, chunk_size=size)
        ensure(reader.stream.tell() == 0, "invalid bounds reached the reader")
    for limit in (None, len(payload)):
        chunks: list[bytes] = []
        result = hashing.digest_stream(ShortReader(payload), limit=limit, on_chunk=chunks.append)
        ensure(result == (hashlib.sha256(payload).hexdigest(), len(payload)), "short read truncated SHA-256")
        ensure(b"".join(chunks) == payload, "secondary consumer received different bytes")
    stream = ShortReader(payload)
    accepted = io.BytesIO()
    try:
        hashing.digest_stream(stream, limit=7, on_chunk=accepted.write)
    except hashing.DigestLimitError:
        ensure(stream.stream.tell() == 8 and accepted.tell() <= 7, "stream read or forwarded past its bound")
    else:
        raise AssertionError("oversized digest input accepted")
    for size in (0, -1):
        try:
            hashing.digest_stream(io.BytesIO(payload), chunk_size=size)
        except ValueError:
            continue
        raise AssertionError("nonpositive chunk size accepted")


def _persistent_digest_widths() -> None:
    key = ["file", 1, 2, 3, 4, 5]
    digest = hashlib.sha256(b"abc").hexdigest()
    with tempfile.TemporaryDirectory(prefix="holdfast-digest-widths-") as td:
        cache = Path(td) / "cache.json"
        cache.write_text(json.dumps({
            "format": hashing._PERSISTENT_FORMAT,
            "files": [[key, digest[:16]], [key, "g" * 64]],
            "git": [
                [["sha1", *key], [digest, digest]],
                [["sha256", *key], [digest[:40], digest]],
                [["sha1", *key], [digest[:40], digest[:40]]],
                [["other", *key], [digest, digest]],
            ],
        }), encoding="utf-8")
        ensure(hashing._read_persistent_tables(cache) == ({}, {}), "invalid persistent digest was reused")


def _file_and_git_digests() -> None:
    small = b"holdfast-small-payload\n\x00"
    large = bytes(range(256)) * 6000  # > 1 MiB multi-chunk path
    with tempfile.TemporaryDirectory(prefix="holdfast-hashing-") as td:
        root = Path(td).resolve()
        samples = (
            ("empty.bin", b""), ("small.bin", small),
            ("last-small.bin", large[:hashing._SMALL_FILE_BYTES]),
            ("first-streamed.bin", large[:hashing._SMALL_FILE_BYTES + 1]),
            ("boundary.bin", large[:1024 * 1024]), ("large.bin", large),
        )
        for name, payload in samples:
            target = root / name
            target.write_bytes(payload)
            expected_sha256 = hashlib.sha256(payload).hexdigest()
            blob = f"blob {len(payload)}\0".encode("ascii") + payload
            ensure(hashing.file_sha256(target) == expected_sha256, f"file_sha256 mismatch for {name}")
            for algorithm in ("sha1", "sha256"):
                expected_git = hashlib.new(algorithm, blob, usedforsecurity=False).hexdigest()
                ensure(
                    hashing.file_git_and_sha256(target, algorithm) == (expected_git, expected_sha256),
                    f"file_git_and_sha256 mismatch for {name} with {algorithm}",
                )


def _bulk_probes() -> None:
    visited: list[str] = []

    def probe(name: str) -> int:
        visited.append(name)
        return len(name)

    with patch.object(hashing, "_PROBE_BATCH_SIZE", 2):
        results = hashing.probe_many(iter(["two", "one", "two", "last"]), probe)
    ensure(list(results.items()) == [("two", 3), ("one", 3), ("last", 4)], "probe order changed")
    ensure(sorted(visited) == sorted(results), "repeated file probe")

    def missing(name: str) -> None:
        visited.append(name)
        raise FileNotFoundError(name)

    visited.clear()
    with patch.object(hashing, "_PROBE_BATCH_SIZE", 2), raises(FileNotFoundError) as failure:
        hashing.probe_many(["later", "earlier", "unneeded"], missing)
    ensure(str(failure.exception) == "later", "first missing input changed")
    ensure("unneeded" not in visited, "queued another batch after a failed probe")


def _stream_failure() -> None:
    provider = Mock()
    provider.BCryptCreateHash.return_value = 0
    provider.BCryptHashData.side_effect = [0, -1]
    with patch.object(hashing, "_cng", return_value=(provider, None, True)):
        try:
            hashing.digest_stream(io.BytesIO(b"abcdef"), chunk_size=2)
        except OSError:
            provider.BCryptDestroyHash.assert_called_once()
        else:
            raise AssertionError("partially hashed stream produced a digest")


def _portable_fallback() -> None:
    with patch.object(hashing, "_cng", return_value=None):
        _short_and_bounded_reads()
        _file_and_git_digests()


def cases() -> list[Case]:
    return [
        Case("digest-bytes-and-streams", _digest_bytes_and_streams),
        Case("short-and-bounded-reads", _short_and_bounded_reads),
        Case("file-and-git-digests", _file_and_git_digests),
        Case("bulk probes keep input order and surface read failures", _bulk_probes),
        Case("stream-failure", _stream_failure),
        Case("portable-fallback", _portable_fallback),
        Case("persistent-digest-widths", _persistent_digest_widths),
    ]
