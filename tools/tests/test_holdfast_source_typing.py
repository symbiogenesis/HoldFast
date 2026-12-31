# SPDX-License-Identifier: Apache-2.0
"""Kernel replay of the [explicit source fragment](../../PLAN.md#q25ta)."""

import re
import subprocess

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import rocq_cache, solver_ledger, source_typing
from toolchain.hashing import sha256_bytes

# Pin the separately written expected types and executable distinguishing cases.
# Changes to proof scripts alone do not require a new review of these statements.
_REVIEW = "6e341c933a58710f83569f396394ea0270e667004418ff10a5e26ed9134c1849"


def _inventory(review: bytes, refs: tuple[str, ...]) -> None:
    if sha256_bytes(review) != _REVIEW:
        raise ValueError("changed source typing statement inventory")
    names = re.findall(r"^(?:Definition|Example) (\w+) :(?![=])", review.decode(), re.MULTILINE)
    expected = tuple(f"TypingReview.{name}" for name in names if name not in {"visible", "hidden"})
    if refs != expected:
        raise ValueError("incomplete or reordered source typing audit")


def _controls() -> None:
    review = (TOOLS / "rocq" / "source_typing_review.v").read_bytes()
    refs = source_typing.THEOREMS
    _inventory(review, refs)
    with raises(ValueError, msg="one-sided checking theorem accepted"):
        _inventory(review.replace(b"<-> typed env d t A", b"-> typed env d t A", 1), refs)
    with raises(ValueError, msg="one-sided mixed checking theorem accepted"):
        _inventory(review.replace(b"<-> Mixed.typed env d g t A", b"-> Mixed.typed env d g t A", 1), refs)
    with raises(ValueError, msg="missing evaluation budget guarantee accepted"):
        _inventory(review.replace(b"forall h, exists k, forall fuel", b"forall h, exists k fuel", 1), refs)
    with raises(ValueError, msg="missing branch scope accepted"):
        _inventory(review.replace(b"Branch.scoped_context g d /\\ ", b"", 1), refs)
    with raises(ValueError, msg="missing polymorphic erasure accepted"):
        _inventory(review.replace(b"= observe _ v :=", b"= observe _ v -> True :=", 1), refs)
    with raises(ValueError, msg="missing compatible provider guarantee accepted"):
        _inventory(review.replace(b"matches env e G s f H ->", b"True ->", 1), refs)
    with raises(ValueError, msg="missing theorem accepted"):
        _inventory(review, refs[1:])
    with raises(ValueError, msg="additional premise accepted"):
        solver_ledger.ledger("Axiom unexpected_assumption : False.\n")


def _audit() -> None:
    files = source_typing.MODULES
    units = [(f"{name}.v", (TOOLS / "rocq" / f"{name}.v").read_bytes()) for name in files]
    refs = source_typing.THEOREMS
    _inventory(units[-1][1], refs)
    for name, data in units:
        ensure(not solver_ledger.ledger(data.decode()), f"unexpected assumptions in {name}")
    try:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            units, audit_imports=files, theorem_refs=refs, module_name="SourceTyping",
            prefix="holdfast-source-typing-",
        )
    except subprocess.CalledProcessError as error:
        raise RuntimeError(f"source typing replay failed: {error.stderr or error.stdout}") from error
    ensure(not axioms, f"unexpected source axioms {axioms}")


def cases() -> list[Case]:
    return [Case("refuse stale statements, assumptions and incomplete audits", _controls),
            Case("explicit and mixed types, guarded recursion and closure evaluation", _audit, lane="toolchain")]
