# SPDX-License-Identifier: Apache-2.0
"""Independent checks of scalar rule generation, premises and kernel reduction."""

import ast
from itertools import product

from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import scalar, scalar_codegen
from toolchain.elaborate import FRONTEND_SOURCES
from toolchain.elaborate_whnf import _ground_operation


def _generated_asset() -> None:
    ensure("scalar.py" in FRONTEND_SOURCES, "a rule change must invalidate frontend snapshots")
    ensure(scalar_codegen.prepare(TOOLS.parent, check=True), "published rules are stale")
    with temporary_directory() as root:
        asset = root / scalar_codegen.OUTPUT
        (root / "docs").mkdir()
        ensure(not scalar_codegen.prepare(root, check=True) and not asset.exists(), "missing asset accepted or written")
        scalar_codegen.prepare(root, check=False)
        body = asset.read_bytes()
        asset.write_bytes(body.replace(b"left >= right", b"left > right"))
        ensure(not scalar_codegen.prepare(root, check=True), "changed subtraction guard went undetected")
        ensure(asset.read_bytes() != body, "check mode overwrote a change")
        scalar_codegen.prepare(root, check=False)
        ensure(asset.read_bytes() == body, "regeneration was not deterministic")
    for source in ("return f(x)", "return x / 2", "return x < y < z", "while x: return x"):
        with raises(ValueError):
            scalar_codegen._statements(ast.parse(source).body)


def _source_and_kernel() -> None:
    for left, right in product((0, 1, 2, 17, 2**64 + 3), repeat=2):
        total = {"+": left + right, "*": left * right, "-": max(0, left - right),
                 "/": left // right if right else 0, "%": left % right if right else left}
        for op, value in total.items():
            invalid = (op == "-" and left < right) or (op in {"/", "%"} and right == 0)
            ensure(scalar.arithmetic(op, left, right) == (None if invalid else value), "wrong source arithmetic")
            ensure(_ground_operation(op, left, right) == ("nat", value), "changed Gallina reduction")
        ensure(scalar.arithmetic("Nat.SaturatingSub", left, right) == total["-"], "explicit saturation changed")
    for op in ("<", "<=", ">", ">=", "==", "!="):
        for a, b in product(range(3), repeat=2):
            ensure(scalar.comparison(op, a, b) != scalar.comparison(scalar.inverse(op), a, b),
                   "false branch failed to invert comparison")


def _guard_demand() -> None:
    def no_evaluation() -> int:
        raise AssertionError("guard evidence should avoid static evaluation")

    for op, example in (("-", ("<=", "y", "x")), ("/", ("!=", "0", "y")), ("%", ("<", "0", "y"))):
        ensure(scalar.justified(op, "x", "y", 0, 0, None, "0", "1",
                                lambda relation, x, y, fact=example: (relation, x, y) == fact,
                                no_evaluation, no_evaluation), "ignored available guard")
    ensure(not scalar.justified("-", "x", "y", 0, 0, None, "0", "1", lambda *_: False, no_evaluation, lambda: None),
           "unknown subtrahend counted as evidence")


def cases() -> list[Case]:
    return [Case("portable-scalar-artifact-and-unsupported-rules", _generated_asset),
            Case("partial-source-and-total-kernel-arithmetic", _source_and_kernel),
            Case("guard-evaluation-demand", _guard_demand)]
