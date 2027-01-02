# SPDX-License-Identifier: Apache-2.0
"""Installation and edit controls for the [lookup exercise](../../examples/lookup/README.md)."""

import json

import starter
from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import lookup_lesson, packages, release_closure, testing
from toolchain.hashing import sha256_bytes


def _install() -> None:
    with temporary_directory() as directory:
        source = directory.resolve()
        root = TOOLS.parent
        sources = lookup_lesson.sources(root)
        contents = {name: name.encode() for name in (
            starter.LAUNCHER, "tools/run.py", "tools/pyproject.toml", "tools/uv.lock", "reference/index.html",
            "examples/library-clients/settings/v2/Lookup.hf", "stdlib/core/values/Values.hf",
            "examples/library-clients/settings/unlisted.hf",
        )}
        contents.update({name: (root / name).read_bytes() for name in sources})
        closure = packages.resolve(root, "settings", "v1", {})
        contents[starter.LOCK] = json.dumps(closure.lock).encode()
        for name, data in contents.items():
            path = source / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        files = {name: sha256_bytes(data) for name, data in contents.items()}
        extra = source / "tools/shadow.py"
        extra.write_bytes(b"extra file")
        manifest = {"format": release_closure.CLOSURE_FORMAT, "schema": release_closure.CLOSURE_SCHEMA,
                    "categories": {"starter_sources": sources},
                    "rocq_and_tcb": {"replay_rocq": True}, "artifact_sha256": files}
        raw = json.dumps(manifest).encode()
        verified, lesson = starter._inventory(raw, sha256_bytes(raw))
        with raises(ValueError):
            starter._inventory(raw + b" ", sha256_bytes(raw))
        for mutation in ({"rocq_and_tcb": {"replay_rocq": False}},
                         {"artifact_sha256": {key: value for key, value in files.items() if key != starter.LAUNCHER}},
                         {"artifact_sha256": {key: value for key, value in files.items() if key != lookup_lesson.SEARCH}},
                         {"categories": {"starter_sources": [path for path in sources if path != starter.TEMPLATE]}},
                         {"categories": {"starter_sources": [*sources, "../outside"]}},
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
        working = destination / "working"
        starter._publish(destination, working, lesson)
        _, lock, name, revision = packages.read_lock(working / starter.LOCK)
        packages.resolve(working, name, revision, {}, locked=lock)
        paths = {path.relative_to(working).as_posix() for path in working.rglob("*") if path.is_file()}
        ensure(paths == {
            "holdfast.tests.toml", "examples/lookup/README.md", "examples/lookup/lookup.c", starter.LOCK,
            *(path.relative_to(root).as_posix() for path in closure.files),
        }, f"lesson changed the locked source layout or included unrelated packages: {paths}")
        report = testing.run(root, working, testing.Options(list_only=True))
        ensure(report["target_sha256"] == verified[starter.TEMPLATE] and report["passed"] == 0
               and [(row["name"], row["kind"]) for row in lookup_lesson.cases(report)] == [
                   ("duplicate-and-miss", "integration"), ("lookup-proof", "proof"),
               ], f"starter did not publish a discoverable test suite: {report}")
        unsafe = b'roots = ["../outside"]'
        (destination / packages.WORKSPACE_MANIFEST).write_bytes(unsafe)
        with raises(ValueError, msg="lesson created a directory outside its workspace"):
            starter._publish(destination, destination / "unsafe", {**lesson, packages.WORKSPACE_MANIFEST: sha256_bytes(unsafe)})
        (destination / packages.WORKSPACE_MANIFEST).write_bytes(contents[packages.WORKSPACE_MANIFEST])
        (destination / starter.TEMPLATE).write_bytes(b"modified")
        lesson_dir = destination / "lesson"
        with raises(ValueError) as mismatch:
            starter._publish(destination, lesson_dir, lesson)
        ensure("digest mismatch" in str(mismatch.exception) and not lesson_dir.exists(),
               "an altered template produced a partial project")


def cases() -> list[Case]:
    return [Case("starter publication and digest controls", _install)]
