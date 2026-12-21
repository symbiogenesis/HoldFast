# SPDX-License-Identifier: Apache-2.0
"""Test the [held-out clients](../../docs/language/loan-analysis.md#held-out-sample-rack) and replay controls."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import ante_borrow_compare, commands, sample_rack
from toolchain.cli import holdfast_borrow_compare as compare


def _peer_cases() -> None:
    command = commands.BY_NAME["holdfast-borrow-compare"]
    ensure(command.guest_only(["--rack-holdfast"]) and command.guest_only(["--rack-ante", "checkout"])
           and not command.guest_only(["--rack-rust"]), "incorrect sample rack dispatch")
    for argv in (["--rack-rust", "--rack-holdfast"], ["--rack-ante", ".", "--measure"],
                 ["--rack-holdfast", "--nested-rows-only"]):
        with raises(SystemExit) as failure:
            compare.main(argv)
        ensure(failure.exception.code == 2, "conflicting selectors must fail at argument parsing")

    fixtures = TOOLS / "tests" / "fixtures"
    rust = (fixtures / "sample_rack.rs").read_text(encoding="utf-8")
    for mode in compare.MODES:
        cases = compare.rack_trials(mode)
        regular = {trial.configuration for trial in cases if not trial.next_solver}
        ensure(regular == {None, "rotate", "conditional", *(edit.name for edit in sample_rack.EDITS)},
               f"missing Rust control for {mode}")
        for trial in cases:
            for _, marker in trial.expected:
                compare._marker_line(rust, marker)
    ante = ante_borrow_compare.RACK
    source = (fixtures / ante.direct).read_text(encoding="utf-8")
    ensure(source.count(ante.direct_mutation) == 1 and ante.invalidation_line in source.splitlines(),
           "ambiguous Ante rotate")
    ensure(ante.rewrite_output in (fixtures / ante.rewrite).read_text(encoding="utf-8"),
           "missing Ante observation marker")


def _model() -> None:
    report = sample_rack.replay(TOOLS.parent)
    ensure(report["observations"] == {"rack_samples": 24, "rack_selections": 8, "rack_pairs": 6},
           "incomplete sample rack matrix")
    controls = report["controls"]
    ensure(isinstance(controls, list) and len(controls) == 5, "incomplete live-use controls")


def cases() -> list[Case]:
    return [
        Case("frozen Rust and Ante comparison coverage", _peer_cases, lane="any"),
        Case("sample rack returned views, lending, frame and reuse", _model, lane="toolchain"),
    ]
