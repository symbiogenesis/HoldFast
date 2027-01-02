# SPDX-License-Identifier: Apache-2.0
"""Check the [standard library](../../stdlib/README.md) both alone and through its example callers."""

import tomllib

from tests.harness import TOOLS, Case, ensure, temporary_directory
from toolchain import packages
from toolchain.package_navigation import Navigation

ROOT = TOOLS.parent
LIBRARY = ROOT / "stdlib"


def _layout() -> None:
    """Keep the [library naming conventions](../../stdlib/README.md#naming-conventions) visible in both workspaces."""
    roots = set(packages.workspace_roots(LIBRARY, (LIBRARY / packages.WORKSPACE_MANIFEST).read_bytes()))
    checkout = packages.workspace_roots(ROOT, (ROOT / packages.WORKSPACE_MANIFEST).read_bytes())
    ensure(roots == {root for root in checkout if root.is_relative_to(LIBRARY)}, "different library roots")
    for path in LIBRARY.rglob(packages.MANIFEST):
        manifest = tomllib.loads(path.read_text(encoding="utf-8"))
        domain, _, _ = packages.manifest_location(path, manifest)
        ensure(domain in roots, f"package outside the library roots: {path}")
        for module, source in manifest["modules"].items():
            namespace, _, name = module.partition(".")
            ensure(namespace == domain.name.capitalize() and name[:1].isupper() and "." not in name
                   and source == f"{name}.hf",
                   f"module {module} must match its directory and file: {path.parent / source}")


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


def _shared_providers() -> None:
    """Check resolved uses in the same package graph that supplies the reference."""
    with temporary_directory() as directory:
        lock = directory / "guide.lock"
        packages.lock_package(ROOT, ROOT, "guide", "v1", lock)
        nav = Navigation()
        packages.checked_modules(ROOT, ROOT, lock, navigation=nav, linked_proofs=True)
    references = {
        (use.module, target.module, nav.declarations[target].name)
        for use, target in nav.references if use.module != target.module
    }
    for client, provider, names in (
        ("Graded.Demands", "Math.Chains", {"Length"}),
        ("Math.Queues", "Math.Chains", {"Length", "Append", "Fold"}),
        ("Math.Tries", "Core.Values", {"FirstSome"}),
        ("Tensor.Equivalence", "Tensor.Conversion", {"SameNormalForm"}),
        ("Collections.HashMap", "Core.UInt32Codec", {"ReadLittleEndian32", "WriteLittleEndian32"}),
        ("Collections.FenwickTree", "Core.UInt32Codec", {"ReadLittleEndian32", "WriteLittleEndian32"}),
    ):
        missing = {(client, provider, name) for name in names} - references
        ensure(not missing, f"missing standard library calls: {sorted(missing)}")


def _reference() -> None:
    guide = packages.resolve(ROOT, "guide", "v1", {})
    upgrade = packages.resolve(ROOT, "finite-maps", "v2", {})
    for name, revision in packages.package_selections(LIBRARY):
        library = packages.resolve(LIBRARY, name, revision, {})
        reference = upgrade if (name, revision) == ("finite-maps", "v2") else guide
        missing = library.files - {LIBRARY / packages.WORKSPACE_MANIFEST} - reference.files
        ensure(not missing, f"standard library inputs missing from the offline reference: {missing}")
        for module, scope in library.scopes.items():
            ensure(reference.scopes[module] == scope, f"the workspace changed the package identity of {module}")


def cases() -> list[Case]:
    return [
        Case("library modules match their workspace roots and file names", _layout),
        Case("all standard library packages resolve without example sources", _standalone),
        Case("each standard library revision builds as a standalone root", _build, lane="toolchain"),
        Case("library clients call the shared providers in the locked guide", _shared_providers, lane="toolchain"),
        Case("the offline reference covers the standard library and clients share provider identities", _reference),
    ]
