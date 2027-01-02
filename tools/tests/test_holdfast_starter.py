# SPDX-License-Identifier: Apache-2.0
"""Installation and edit controls for the [lookup exercise](../../examples/lookup.md)."""

import json

import starter
from tests.harness import Case, ensure, raises, temporary_directory
from toolchain import packages, release_closure
from toolchain.hashing import sha256_bytes


def _install() -> None:
    with temporary_directory() as directory:
        source = directory.resolve()
        files = {name: sha256_bytes(name.encode()) for name in (
            starter.LAUNCHER, "tools/run.py", "tools/pyproject.toml", "tools/uv.lock", "reference/index.html",
            *starter.LESSON_FILES, *(f"{path}/{packages.MANIFEST}" for path in starter.LESSON_PACKAGES),
            "stdlib/common/v1/Common.hf", "stdlib/sequences/v1/Search.hf", "examples/math-packages/settings/v1/Lookup.hf",
            "examples/math-packages/settings/v2/Lookup.hf", "stdlib/helpers/v1/Values.hf",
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
        lesson = starter._lesson(verified)
        starter._publish(destination, destination / "working", lesson)
        paths = {path.relative_to(destination / "working").as_posix()
                 for path in (destination / "working").rglob("*") if path.is_file()}
        ensure(paths == {
            "holdfast-workspace.toml", "lookup.cases.toml", "examples/lookup.md", "examples/lookup.c",
            "examples/settings.lock.json", "stdlib/common/v1/Common.hf", "stdlib/sequences/v1/Search.hf",
            "examples/math-packages/settings/v1/Lookup.hf",
            *(f"{path}/{packages.MANIFEST}" for path in starter.LESSON_PACKAGES),
        }, f"lesson changed the locked source layout or included unrelated packages: {paths}")
        with raises(ValueError):
            starter._lesson({name: digest for name, digest in verified.items() if not name.startswith("stdlib/common/")})
        (destination / "examples/lookup.c").write_bytes(b"modified")
        lesson_dir = destination / "lesson"
        with raises(ValueError) as mismatch:
            starter._publish(destination, lesson_dir, lesson)
        ensure("digest mismatch" in str(mismatch.exception) and not lesson_dir.exists(),
               "an altered template produced a partial project")


def cases() -> list[Case]:
    return [Case("starter publication and digest controls", _install)]
