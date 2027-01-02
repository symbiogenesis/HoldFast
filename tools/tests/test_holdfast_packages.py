# SPDX-License-Identifier: Apache-2.0
"""Locked closure controls independent of the native parser and its cache."""

import hashlib
import json
import shutil
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises, temporary_directory
from toolchain import packages, parser


def _write(workspace: Path, name: str, revision: str, deps: dict[str, str], module: str, *, direct: bool = False) -> Path:
    directory = workspace / name if direct else workspace / name / revision
    directory.mkdir(parents=True)
    (directory / "module.hf").write_text(f"module {module};\n", encoding="utf-8")
    (directory / "target.cfg").write_bytes(b"stable-build-input")
    (directory / packages.MANIFEST).write_text(
        f'name = "{name}"\nrevision = "{revision}"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
        f'inputs = ["target.cfg"]\n[modules]\n"{module}" = "module.hf"\n[dependencies]\n'
        + "".join(f'{key} = "{value}"\n' for key, value in deps.items()), encoding="utf-8")
    return directory


def _refuses(workspace: Path, message: str, *, lock: packages.Object | None = None) -> str:
    try:
        packages.resolve(workspace, "main", "v1", {"frontend": "fixed"}, locked=lock)
    except ValueError as error:
        ensure(message in str(error), f"wrong package refusal: {error}")
        return str(error)
    raise AssertionError(f"locked build accepted {message}")


def _locked_inputs() -> None:
    with temporary_directory() as workspace:
        leaf = _write(workspace, "lib", "v1", {}, "Lib")
        top = _write(workspace, "main", "v1", {"lib": "v1"}, "Main")
        producer: packages.Object = {"frontend": "fixed"}
        first = packages.resolve(workspace, "main", "v1", producer)
        ensure(list(first.sources) == ["Lib", "Main"], "unexpected source dependency order")
        ensure(first.scopes["Lib"].modules == {"Lib"} and first.scopes["Main"].modules == {"Lib", "Main"},
               "package scopes did not respect the directed graph")
        (top / "ambient.hf").write_bytes(b"unused")
        lock = json.loads(json.dumps(first.lock))
        packages.resolve(workspace, "main", "v1", producer, locked=lock)
        copy = workspace / "elsewhere"
        for name in ("main", "lib"):
            shutil.copytree(workspace / name, copy / name)
        ensure(packages.resolve(copy, "main", "v1", producer, locked=lock).lock == lock,
               "relocation changed the exact package closure")
        for path in (leaf / "module.hf", leaf / "target.cfg", top / packages.MANIFEST):
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            _refuses(workspace, "stale package lock", lock=lock)
            path.write_bytes(original)
        lock["unexpected"] = True
        _refuses(workspace, "lock inventory", lock=lock)
        del lock["unexpected"]
        lock["producer"] = {"frontend": "changed"}
        _refuses(workspace, "compiler or parser changed", lock=lock)
        lock["producer"] = producer
        (leaf / "target.cfg").unlink()
        _refuses(workspace, "incomplete build: missing file", lock=lock)


def _configured_workspace() -> None:
    with temporary_directory() as directory:
        workspace = directory.resolve()
        lib = _write(workspace / "stdlib", "lib", "v1", {}, "Lib")
        main = _write(workspace / "examples/apps", "main", "v1", {"lib": "v1"}, "Main")
        producer: packages.Object = {"frontend": "fixed"}
        flat = packages.resolve(workspace / "stdlib", "lib", "v1", producer)
        ensure("workspace" not in flat.lock and packages.package_path(flat.lock, "lib") == "lib/v1",
               "flat workspace format changed")
        config = workspace / packages.WORKSPACE_MANIFEST
        original = b'roots = ["stdlib", "examples/apps"]\n'
        config.write_bytes(original)
        graph = packages.resolve(workspace, "main", "v1", producer)
        ensure(graph.scopes["Lib"] == flat.scopes["Lib"] and graph.scopes["Main"].modules == {"Main", "Lib"},
               "workspace layout changed package identity or visibility")
        ensure(graph.lock["workspace"] == {"manifest_sha256": hashlib.sha256(original).hexdigest(),
                                           "locations": {"main": "examples/apps", "lib": "stdlib"}},
               "workspace paths and manifest not bound by the lock")
        ensure(packages.package_directory(workspace, graph.lock, "lib") == lib
               and packages._authoring_paths(workspace, graph.lock, "main") == {"Main": main / "module.hf"},
               "locked package source paths lost their roots")
        with raises(ValueError, msg="publication overwrote the workspace manifest"):
            packages._publish(config, graph.lock, graph.files)
        with temporary_directory() as relocated:
            shutil.copytree(workspace, relocated / "copy")
            packages.resolve(relocated / "copy", "main", "v1", producer, locked=graph.lock)
        config.write_bytes(original + b"\n")
        _refuses(workspace, "workspace manifest changed", lock=graph.lock)
        config.unlink()
        _refuses(workspace, "workspace manifest added or removed", lock=graph.lock)
        config.write_bytes(original)
        replacement = workspace / "examples/apps/lib"
        lib.parent.rename(replacement)
        _refuses(workspace, "location for lib changed", lock=graph.lock)
        _write(workspace / "stdlib", "lib", "v2", {}, "Lib")
        _refuses(workspace, "ambiguous package lib", lock=graph.lock)
        _refuses(workspace, "ambiguous package lib")


def _direct_manifests() -> None:
    with temporary_directory() as directory:
        workspace = directory.resolve()
        root = workspace / "packages"
        (workspace / packages.WORKSPACE_MANIFEST).write_bytes(b'roots = ["packages"]')
        lib = _write(root, "lib", "current", {}, "Lib", direct=True)
        older = _write(root, "lib", "older", {}, "Old")
        _write(root, "main", "v1", {"lib": "current"}, "Main", direct=True)
        producer: packages.Object = {"frontend": "fixed"}
        graph = packages.resolve(workspace, "main", "v1", producer)
        ensure(packages.package_path(graph.lock, "lib") == "packages/lib"
               and packages._authoring_paths(workspace, graph.lock, "main") == {"Main": root / "main/module.hf"},
               "direct package paths lost the workspace root")
        ensure(packages.package_selections(root) == [("lib", "current"), ("lib", "older"), ("main", "v1")],
               "missing direct or revision-specific manifest")
        other = packages.resolve(root, "lib", "older", producer)
        ensure(packages.package_directory(root, other.lock, "lib") == older and set(other.sources) == {"Old"},
               "revision-specific package picked up its parent's sources")
        with raises(ValueError):
            packages.resolve(root, "lib", "missing", producer)
        duplicate = _write(root, "lib", "current", {}, "Lib")
        _refuses(workspace, "ambiguous package lib@current")
        with raises(ValueError):
            packages.package_selections(root)
        (lib / packages.MANIFEST).unlink()
        _refuses(workspace, "stale package lock", lock=graph.lock)
        relocated = packages.resolve(workspace, "main", "v1", producer)
        ensure(packages.package_directory(workspace, relocated.lock, "lib") == duplicate
               and relocated.scopes == graph.scopes, "moving identical sources changed package identity")


def _configured_selections() -> None:
    with temporary_directory() as workspace:
        core = workspace / "stdlib/core"
        clients = workspace / "examples/apps"
        (workspace / packages.WORKSPACE_MANIFEST).write_bytes(b'roots = ["examples/apps", "stdlib/core"]')
        _write(workspace, "unlisted", "v1", {}, "Unlisted", direct=True)
        _write(core, "lib", "v1", {}, "Lib", direct=True)
        _write(core, "lib", "v2", {}, "NewLib")
        _write(clients, "main", "v1", {"lib": "v2"}, "Main")
        ensure(packages.package_selections(workspace) == [("lib", "v1"), ("lib", "v2"), ("main", "v1")],
               "workspace enumeration missed a declared revision or searched outside the declared roots")
        _write(clients, "lib", "v3", {}, "ThirdLib")
        with raises(ValueError, msg="enumerated a package split across roots"):
            packages.package_selections(workspace)
        _write(clients, "lib", "v1", {}, "DuplicateLib")
        with raises(ValueError, msg="enumerated the same revision in different roots"):
            packages.package_selections(workspace)


def _workspace_boundaries() -> None:
    with temporary_directory() as workspace:
        _write(workspace, "main", "v1", {}, "Main")
        plain = packages.resolve(workspace, "main", "v1", {"frontend": "fixed"})
        (workspace / "declared").mkdir()
        manifest = workspace / packages.WORKSPACE_MANIFEST
        manifest.write_bytes(b'roots = ["declared"]')
        _refuses(workspace, "workspace manifest added or removed", lock=plain.lock)
        _refuses(workspace, "missing package main")
        for invalid in ('"/outside"', '"../outside"', '"C:/outside"', '"."', '""', '"declared//sub"', "1"):
            manifest.write_text(f"roots = [{invalid}]", encoding="utf-8")
            _refuses(workspace, "invalid package-relative path")
        for bad in ('roots = "declared"', "roots = []", 'roots = ["declared"]\nsearch = true',
                    "roots = " + json.dumps(["declared"] * (packages.MAX_PACKAGES + 1))):
            manifest.write_text(bad, encoding="utf-8")
            _refuses(workspace, "workspace requires a list")
        manifest.write_bytes(b'roots = ["declared", "declared"]')
        _refuses(workspace, "duplicate package workspace root")
        manifest.write_bytes(b'roots = ["declared", "missing"]')
        _refuses(workspace, "missing workspace directory")


def _workspace_aliases() -> None:
    with temporary_directory() as directory:
        workspace = directory / "workspace"
        workspace.mkdir()
        _write(directory / "outside", "main", "v1", {}, "Main")
        config = workspace / packages.WORKSPACE_MANIFEST
        config.write_bytes(b'roots = ["declared"]')
        (workspace / "declared").symlink_to(directory / "outside", target_is_directory=True)
        _refuses(workspace, "filesystem alias")
        (workspace / "declared").unlink()
        (workspace / "declared").mkdir()
        config.rename(directory / "redirected")
        config.symlink_to(directory / "redirected")
        _refuses(workspace, "filesystem alias")


def _diamond_and_cycle() -> None:
    with temporary_directory() as workspace:
        _write(workspace, "main", "v1", {"left": "v1", "right": "v1"}, "Main")
        _write(workspace, "left", "v1", {"base": "v1"}, "Left")
        right = _write(workspace, "right", "v1", {"base": "v2"}, "Right")
        _write(workspace, "base", "v1", {}, "Base")
        reason = _refuses(workspace, "incompatible revisions for base")
        ensure("left@v1 requires v1" in reason and "right@v1 requires v2" in reason,
               "diamond diagnostic lost one of the two requirements")
        manifest = right / packages.MANIFEST
        contents = manifest.read_text(encoding="utf-8")
        manifest.write_text(contents.replace('base = "v2"', 'base = "v1"'), encoding="utf-8")
        valid = packages.resolve(workspace, "main", "v1", {})
        ensure(list(valid.sources) == ["Base", "Left", "Right", "Main"], "diamond rebuilt a dependency twice")
        ensure("Base" not in valid.scopes["Main"].modules, "diamond exposed a transitive import")
        manifest.write_text(contents.replace('base = "v2"', 'main = "v1"'), encoding="utf-8")
        _refuses(workspace, "main -> right -> main")
        manifest.write_text(contents.replace('base = "v2"', 'absent = "v1"'), encoding="utf-8")
        _refuses(workspace, "missing file")


def _declared_files_and_module_owners() -> None:
    with temporary_directory() as workspace:
        _write(workspace, "lib", "v1", {}, "Lib")
        top = _write(workspace, "main", "v1", {"lib": "v1"}, "Lib")
        _refuses(workspace, "duplicate or built-in module path Lib")
        manifest = top / packages.MANIFEST
        text = manifest.read_text(encoding="utf-8").replace('"Lib"', '"Main"')
        for src, expected in (("../sibling.hf", "package-relative path"), ("C:/lib.hf", "package-relative path"),
                              ("unlisted.hf", "missing file")):
            manifest.write_text(text.replace("module.hf", src), encoding="utf-8")
            _refuses(workspace, expected)
        manifest.write_text(text.replace("rocq-gallina", "another-target"), encoding="utf-8")
        _refuses(workspace, "edition or target")


def _bound_producer() -> None:
    with temporary_directory() as root, patch.object(parser.native_runtime, "parser_digest") as identity:
        tools = root / "tools"
        for name in packages.PRODUCER_INPUTS:
            path = tools / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(name.encode())
        binary = root / "parser"
        binary.write_bytes(b"fixture")
        runtime = root / "runtime"
        runtime.write_bytes(b"selected native runtime")
        identity.side_effect = lambda _: hashlib.sha256(runtime.read_bytes()).hexdigest()
        toolchain = {"ocamlopt": "fixture"}
        compiled = parser.Build(root, binary, {"inputs": {}, "toolchain": toolchain,
                                             "runtime_sha256": hashlib.sha256(runtime.read_bytes()).hexdigest()})
        original = packages._producer(root, compiled)
        (tools / "toolchain" / "scratch.py").write_bytes(b"undeclared editor scratch file")
        ensure(packages._producer(root, compiled) == original, "unrelated helper invalidated the package lock")
        for name in ("surface.py", "syntax_campaigns.py"):
            (tools / "toolchain" / name).write_bytes(b"changed qualification input")
        ensure(packages._producer(root, compiled) == original, "syntax qualification edit invalidated the package lock")
        helper = tools / "toolchain" / "surface_syntax.py"
        helper_source = helper.read_bytes()
        helper.write_bytes(b"changed production syntax helper")
        ensure(packages._producer(root, compiled) != original, "changed syntax helper retained the package lock")
        helper.write_bytes(helper_source)
        (tools / "toolchain" / "elaborate_solver.py").write_bytes(b"new arithmetic")
        ensure(packages._producer(root, compiled) != original, "changed semantic implementation retained the lock")
        compiled.receipt["generated_sha256"] = {"holdfast-parser": original["parser_sha256"]}
        with patch.object(parser, "_inputs", return_value={}) as inputs, patch.object(parser, "_toolchain", return_value=toolchain):
            packages._recheck_parser(root, compiled)
            inputs.return_value = {"parser.mly": "updated grammar"}
            with raises(ValueError,
                        msg="published a lock for a grammar which changed during the build") as raised:
                packages._recheck_parser(root, compiled)
            ensure("parser sources" in str(raised.exception), "late parser change reached an unrelated refusal")
        runtime.write_bytes(b"changed native runtime")
        with raises(ValueError,
                    msg="package lock accepted different runtime bytes with the original executable") as raised:
            packages._producer(root, compiled)
        ensure("runtime changed" in str(raised.exception), "wrong runtime-mismatch refusal")


def _package_editions() -> None:
    with temporary_directory() as workspace:
        _write(workspace, "lib", "v1", {}, "Lib")
        manifest = _write(workspace, "main", "v1", {"lib": "v1"}, "Main") / packages.MANIFEST
        current = manifest.read_text()
        producer: packages.Object = {"frontend": "fixed"}
        resolved = packages.resolve(workspace, "main", "v1", producer)
        ensure(resolved.scopes["Main"].edition == "math-2" and resolved.scopes["Lib"].edition == "math-2",
               "resolved package closure lost math-2 edition")
        packages.resolve(workspace, "main", "v1", producer, locked=resolved.lock)
        for bad_edition in ("math-1", "unknown"):
            manifest.write_text(current.replace("math-2", bad_edition))
            _refuses(workspace, "stale package lock", lock=resolved.lock)
            _refuses(workspace, "unsupported manifest")


def cases() -> list[Case]:
    return [Case("bound-relocatable-closure-and-file-invalidation", _locked_inputs),
            Case("workspace-roots-bind-paths-without-changing-package-identity", _configured_workspace),
            Case("direct manifests coexist with distinct pinned revisions", _direct_manifests),
            Case("enumerate exact revisions across declared package roots", _configured_selections),
            Case("workspace-roots-require-explicit-contained-directories", _workspace_boundaries),
            Case("workspace-roots-refuse-aliased-inputs", _workspace_aliases, lane="guest"),
            Case("edition-selected-per-package-and-bound-in-lock", _package_editions),
            Case("package-diamonds-and-cycle-paths", _diamond_and_cycle),
            Case("distinct-module-owners-and-explicit-build-files", _declared_files_and_module_owners),
            Case("explicit-producer-file-closure", _bound_producer)]
