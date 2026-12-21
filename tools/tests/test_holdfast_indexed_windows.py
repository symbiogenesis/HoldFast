# SPDX-License-Identifier: Apache-2.0
"""Replay [paired windows](../../docs/language/indexed-windows.md) and challenge the public evidence."""

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import HoldFastError, commands, indexed_windows, parser
from toolchain.cli import holdfast_borrow_compare as compare
from toolchain.indexed_windows import Window, check_write, infer

INDEPENDENT_CASES = True


def _public() -> None:
    pair = Window(0, 2, 1), Window(4, 4, 2)
    plan = infer(pair, (1, 0))
    ensure(plan.writable == ((2, 3), (2, 3, 4, 5, 6, 7), tuple(range(8))), "wrong right-first schedule")
    for offset in (0, 1, 4, 7, -1, 8):
        with raises(ValueError):
            check_write(pair, plan, 0, offset)
    check_write(pair, plan, 1, 7)
    with raises(ValueError):
        check_write(pair, replace(plan, writable=(tuple(range(8)),)), 0, 0)
    with raises(ValueError):
        check_write((pair[0], replace(pair[1], index_uses=1)), plan, 0, 2)
    with raises(ValueError):
        infer(pair, (1, 1))
    for view in (Window(1, 2, 1), Window(4, 5, 2), Window(4, 0, 2), Window(4, 4, 0)):
        with raises(ValueError):
            infer((pair[0], view), (0, 1))
    command = commands.BY_NAME["holdfast-borrow-compare"]
    ensure(command.guest_only(["--windows"]) and command.guest_only(["--windows-ante", "path"])
           and not command.guest_only(["--windows-rust"]), "incorrect window dispatch")
    rust = (TOOLS / "tests/fixtures/indexed_windows.rs").read_text(encoding="utf-8")
    for trial in compare.window_trials("default"):
        for _, marker in trial.expected:
            compare._marker_line(rust, marker)


def _controls() -> None:
    source = (TOOLS / "tests/fixtures/window-provider.hf").read_text(encoding="utf-8")
    client = (TOOLS / "tests/fixtures/window-client.hf").read_text(encoding="utf-8")
    root = TOOLS.parent
    with TemporaryDirectory() as tmp, parser.cached_build(root) as compiled:
        work = Path(tmp)
        direct = (TOOLS / "tests/fixtures/window-consume.hf").read_text(encoding="utf-8")
        with raises(HoldFastError) as refusal:
            indexed_windows._build(root, compiled, work / "bad", source, direct.replace("owner[2usize]", "owner[0usize]"))
        ensure("[PHASE0_TRIPWIRE:LOAN-OPAQUE_VIEW-404f9625]" in refusal.exception.message, str(refusal.exception))
        for name, changed in (
            ("literal", client.replace("(2 + 2)", "4")),
            ("wrong", client.replace("(2 + 2)", "(2 + 3)")),
            ("unused", client.replace("values @ NatExact(1)", "values @ NatExact(0)")),
        ):
            with raises(HoldFastError) as failure:
                indexed_windows._build(root, compiled, work / name, source, changed)
            ensure("fails exact computation demand" in failure.exception.message,
                   f"wrong graded refusal for {name}: {failure.exception}")
        swapped = source.replace("Windows(in a, in b)", "Windows(in b, in a)")
        _, path, outputs = indexed_windows._build(root, compiled, work / "swapped", swapped)
        pair = indexed_windows._project(root, path, outputs["Windows.Provider"])
        with raises(RuntimeError) as rejection:
            indexed_windows._verify(root, outputs, pair)
        ensure("WindowsBinding.v" in str(rejection.exception) and "Unable to unify" in str(rejection.exception),
               f"wrong projection refusal: {rejection.exception}")


def _packages() -> None:
    replay = indexed_windows.replay(TOOLS.parent)
    callers = set()
    for name in ("development", "boundary"):
        results = cast("dict[str, dict[str, object]]", replay[name])
        for variant in ("original", "alias", "index"):
            result = results[variant]
            callers.add(cast("dict[str, str]", result["sources"])["Windows.Client"])
            proof = cast("dict[str, object]", result["kernel"])
            ensure(proof["axioms"] == [] and len(cast("list[str]", proof["theorems"])) == 18,
                   f"wrong kernel replay: {proof}")
            native = cast("dict[str, object]", result["native"])
            ensure(native["descriptor_bytes"] == 16 and native["gap_alias_detected"], "wrong host layout")
            orders = cast("list[dict[str, object]]", result["orders"])
            ensure([(order["accepted"], order["refused"]) for order in orders] == [(14, 16), (16, 14)],
                   "wrong per-order matrix")
    ensure(len(callers) == 1, "expected one unchanged caller")


def cases() -> list[Case]:
    return [
        Case("public window schedule and stale evidence", _public, lane="any"),
        Case("locked vector and swapped provider refusals", _controls, lane="toolchain"),
        Case("window provider, observer, restoration and C11", _packages, lane="toolchain"),
    ]
