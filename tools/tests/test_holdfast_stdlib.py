# SPDX-License-Identifier: Apache-2.0
"""Check the [standard library](../../stdlib/README.md) both alone and through its example callers."""

from tests.harness import TOOLS, Case, ensure, temporary_directory
from toolchain import packages

ROOT = TOOLS.parent
LIBRARY = ROOT / "stdlib"


def _standalone() -> None:
    covered = set()
    for name, revision in packages.package_selections(LIBRARY):
        closure = packages.resolve(LIBRARY, name, revision, {})
        ensure(all(path.is_relative_to(LIBRARY) for path in closure.files), "library depends on outside sources")
        covered.update(closure.files)
    sources = set(LIBRARY.rglob("*.hf"))
    ensure(bool(sources), "the standard library has no HoldFast sources")
    ensure(sources <= covered, f"unpackaged standard library sources: {sources - covered}")


def _build() -> None:
    with temporary_directory() as directory:
        for name, revision in packages.package_selections(LIBRARY):
            lock = directory / f"{name}-{revision}.lock"
            packages.lock_package(ROOT, LIBRARY, name, revision, lock)
            packages.build_package(ROOT, LIBRARY, lock, None)


def _reference() -> None:
    guide = packages.resolve(ROOT, "guide", "v1", {})
    upgrade = packages.resolve(ROOT, "finite-maps", "v2", {})
    for name, revision in packages.package_selections(LIBRARY):
        library = packages.resolve(LIBRARY, name, revision, {})
        reference = upgrade if (name, revision) == ("finite-maps", "v2") else guide
        missing = library.files - reference.files
        ensure(not missing, f"standard library inputs missing from the offline reference: {missing}")
        for module, scope in library.scopes.items():
            ensure(reference.scopes[module] == scope, f"the workspace changed the package identity of {module}")


def cases() -> list[Case]:
    return [
        Case("all standard library packages resolve without example sources", _standalone),
        Case("each standard library revision builds as a standalone root", _build, lane="toolchain"),
        Case("the offline reference covers the standard library and clients share provider identities", _reference),
    ]
