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
        contents = {name: name.encode() for name in (
            starter.LAUNCHER, "tools/run.py", "tools/pyproject.toml", "tools/uv.lock", "reference/index.html",
            *starter.LESSON_FILES, "examples/math-packages/settings/v2/Lookup.hf", "stdlib/core/primitives/Values.hf",
            "stdlib/math/unused/Unused.hf",
        )}
        contents[packages.WORKSPACE_MANIFEST] = (
            b'roots = ["stdlib/core", "stdlib/sequences", "stdlib/math", "examples/math-packages"]\n'
        )
        for package, module, dependencies in (
            ("stdlib/core/ranges", "Ranges", ""),
            ("stdlib/sequences/byte-sequences", "Search", 'ranges = "v1"'),
            ("examples/math-packages/settings", "Lookup", 'byte-sequences = "v1"'),
        ):
            contents[f"{package}/{module}.hf"] = f"module {module};\n".encode()
            contents[f"{package}/{packages.MANIFEST}"] = (
                f'name = "{package.rpartition("/")[2]}"\nrevision = "v1"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
                f'inputs = []\n[modules]\n"{module}" = "{module}.hf"\n[dependencies]\n{dependencies}\n'
            ).encode()
        for name, data in contents.items():
            path = source / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        lock_path = "examples/settings.lock.json"
        contents[lock_path] = json.dumps(packages.resolve(source, "settings", "v1", {}).lock).encode()
        (source / lock_path).write_bytes(contents[lock_path])
        files = {name: sha256_bytes(data) for name, data in contents.items()}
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
        working = destination / "working"
        starter._publish(destination, working, lesson)
        _, lock, name, revision = packages.read_lock(working / lock_path)
        packages.resolve(working, name, revision, {}, locked=lock)
        paths = {path.relative_to(working).as_posix() for path in working.rglob("*") if path.is_file()}
        ensure(paths == {
            "holdfast-workspace.toml", "lookup.cases.toml", "examples/lookup.md", "examples/lookup.c",
            "examples/settings.lock.json", "stdlib/core/ranges/Ranges.hf", "stdlib/sequences/byte-sequences/Search.hf",
            "examples/math-packages/settings/Lookup.hf",
            *(f"{path}/{packages.MANIFEST}" for path in starter.LESSON_PACKAGES),
        }, f"lesson changed the locked source layout or included unrelated packages: {paths}")
        with raises(ValueError):
            starter._lesson({name: digest for name, digest in verified.items() if not name.startswith("stdlib/core/ranges/")})
        unsafe = b'roots = ["../outside"]'
        (destination / packages.WORKSPACE_MANIFEST).write_bytes(unsafe)
        with raises(ValueError, msg="lesson created a directory outside its workspace"):
            starter._publish(destination, destination / "unsafe", {**lesson, packages.WORKSPACE_MANIFEST: sha256_bytes(unsafe)})
        (destination / packages.WORKSPACE_MANIFEST).write_bytes(contents[packages.WORKSPACE_MANIFEST])
        (destination / "examples/lookup.c").write_bytes(b"modified")
        lesson_dir = destination / "lesson"
        with raises(ValueError) as mismatch:
            starter._publish(destination, lesson_dir, lesson)
        ensure("digest mismatch" in str(mismatch.exception) and not lesson_dir.exists(),
               "an altered template produced a partial project")


def cases() -> list[Case]:
    return [Case("starter publication and digest controls", _install)]
