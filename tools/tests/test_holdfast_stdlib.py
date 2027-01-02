# SPDX-License-Identifier: Apache-2.0
"""Check the [standard library](../../stdlib/README.md) both alone and through its example callers."""

from tests.harness import TOOLS, Case, ensure
from toolchain import packages

ROOT = TOOLS.parent
LIBRARY = ROOT / "stdlib"


def _standalone() -> None:
    covered = set()
    for manifest in LIBRARY.glob(f"*/*/{packages.MANIFEST}"):
        revision = manifest.parent
        closure = packages.resolve(LIBRARY, revision.parent.name, revision.name, {})
        ensure(all(path.is_relative_to(LIBRARY) for path in closure.files), "library depends on outside sources")
        covered.update(closure.files)
    sources = set(LIBRARY.rglob("*.hf"))
    ensure(bool(sources), "the standard library has no HoldFast sources")
    ensure(sources <= covered, f"unpackaged standard library sources: {sources - covered}")


def _reference() -> None:
    guide = packages.resolve(ROOT, "guide", "v1", {})
    missing = set(LIBRARY.rglob("*.hf")) - guide.files
    ensure(not missing, f"standard library sources missing from the offline reference: {missing}")
    example = packages.resolve(ROOT, "encoding", "v1", {})
    helpers = packages.resolve(LIBRARY, "helpers", "v1", {})
    for module, scope in helpers.scopes.items():
        ensure(example.scopes[module] == scope, f"the workspace changed the package identity of {module}")


def cases() -> list[Case]:
    return [
        Case("all standard library packages resolve without example sources", _standalone),
        Case("the offline reference covers the standard library and clients share provider identities", _reference),
    ]
