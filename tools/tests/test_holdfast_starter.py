# SPDX-License-Identifier: Apache-2.0
"""Installation and edit controls for the [lookup exercise](../../examples/lookup.md)."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory

import starter
from tests.harness import Case, ensure, raises
from toolchain import packages, release_closure
from toolchain.hashing import sha256_bytes


def _install() -> None:
    with TemporaryDirectory() as directory:
        source = Path(directory).resolve()
        files = {name: sha256_bytes(name.encode()) for name in (
            starter.LAUNCHER, "tools/run.py", "tools/pyproject.toml", "tools/uv.lock", "reference/index.html",
            *(f"examples/{name}" for name in starter.LESSON_FILES),
            *(f"examples/math-packages/{name}/v1/{packages.MANIFEST}" for name in starter.LESSON_PACKAGES),
        )}
        for name in files:
            path = source / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(name.encode())
        extra = source / "tools/shadow.py"
        extra.write_bytes(b"extra file")
        manifest = {"format": release_closure.CLOSURE_FORMAT, "schema": release_closure.CLOSURE_SCHEMA,
                    "rocq_and_tcb": {"replay_rocq": True}, "artifact_sha256": files}
        raw = json.dumps(manifest).encode()
        verified = starter._inventory(raw, sha256_bytes(raw))
        with raises(ValueError):
            starter._inventory(raw + b" ", sha256_bytes(raw))
        for mutation in ({"rocq_and_tcb": {"replay_rocq": False}},
                         {"artifact_sha256": {key: value for key, value in files.items() if key != starter.LAUNCHER}},
                         *({"artifact_sha256": {**files, path: "0" * 64}}
                           for path in ("../outside", "/abs", "c:/outside", "a\\b", "a//b"))):
            changed = json.dumps({**manifest, **mutation}).encode()
            with raises(ValueError):
                starter._inventory(changed, sha256_bytes(changed))
        destination = source / "new install"
        starter._publish(source, destination, verified, receipt=raw)
        ensure((destination / "manifest.json").read_bytes() == raw and not (destination / "tools/shadow.py").exists(),
               "install lost its manifest or picked up unlisted files")
        with raises(ValueError):
            starter._publish(source, destination, verified)
        (destination / "examples/lookup.c").write_bytes(b"modified")
        lesson_dir = destination / "lesson"
        with raises(ValueError) as mismatch:
            starter._publish(destination / "examples", lesson_dir, starter._lesson(files))
        ensure("digest mismatch" in str(mismatch.exception) and not lesson_dir.exists(),
               "an altered template produced a partial project")


def cases() -> list[Case]:
    return [Case("starter publication and digest controls", _install)]
