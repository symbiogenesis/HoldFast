# SPDX-License-Identifier: Apache-2.0
"""Test-selection coverage stays explicit across filters, failures, and shards."""

import json
import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, Lane, ensure
from toolchain.cli import test as runner
from toolchain.sharding import Shard

INDEPENDENT_CASES = True

_LANES: frozenset[Lane] = frozenset({"any", "host"})


def _fixture(calls: list[str]) -> list[Case]:
    return [Case("ordinary", lambda: calls.append("ordinary")),
            Case("slow", lambda: calls.append("slow"), slow=True),
            Case("kernel", lambda: calls.append("kernel"), lane="toolchain"),
            Case("slow-kernel", lambda: calls.append("slow-kernel"), slow=True, lane="toolchain")]


def _filter_coverage() -> None:
    for slow, expected, skipped_slow, skipped_lane in (
        (False, ["ordinary"], 2, 1),
        (True, ["ordinary", "slow"], 0, 2),
    ):
        calls: list[str] = []
        report = runner._run_cases("fixture", _fixture(calls), slow, _LANES)
        ensure(calls == expected and report.cases == len(expected),
               "coverage reporting changed the selected test population")
        ensure(report.findings == 0 and report.skipped_slow == skipped_slow
               and report.skipped_lane == skipped_lane,
               "each skipped case needs exactly one reason, with slow filtering first")
        ensure(any(f"{skipped_slow} slow case(s), {skipped_lane} case(s) for unavailable lanes" in line
                   for line in report.out), "module report hid its skipped coverage")


def _shard_coverage() -> None:
    calls: list[str] = []
    report = runner._run_cases("fixture", _fixture(calls), False, _LANES, Shard(2, 2))
    ensure(not calls and report.cases == 0 and report.skipped_slow == 2
           and report.skipped_lane == 0,
           "shard reports must count only their own selected cases, including overlapping filters")
    ensure(report.findings == 0, "a valid shard with only skipped cases became a failure")


def _failure_coverage() -> None:
    def failed() -> None:
        raise ValueError("fixture failure")

    report = runner._run_cases("fixture", [Case("failure", failed), *_fixture([])], False, _LANES)
    ensure(report.findings == 1 and report.cases == 2 and report.skipped_slow == 2
           and report.skipped_lane == 1,
           "failed executed cases must stay counted without absorbing skipped cases")
    ensure(any("fixture failure" in line for line in report.out)
           and any("skipped:" in line for line in report.out),
           "failure reports must retain both the finding and skipped coverage")


def _final_checks() -> None:
    calls: list[str] = []

    def audit() -> None:
        calls.append("audit")
        raise ValueError("fixture kernel failure")

    def skipped_audit() -> None:
        calls.append("unexpected audit")

    cases = [
        Case("first", lambda: calls.append("first"), final_check=audit),
        Case("other shard", skipped_audit, final_check=skipped_audit),
        Case("second", lambda: calls.append("second"), final_check=audit),
        Case("other shard again", skipped_audit, final_check=skipped_audit),
        Case("slow skipped", skipped_audit, slow=True, final_check=skipped_audit),
    ]
    report = runner._run_cases("fixture", cases, False, _LANES, Shard(1, 2))
    ensure(calls == ["first", "second", "audit"], f"wrong proof batch execution: {calls}")
    ensure(report.cases == 2 and report.findings == 1 and report.skipped_slow == 1
           and report.failure_messages == ["shared check for first, second: fixture kernel failure"],
           "an unsuccessful final check must fail the shard and identify its cases")


def _aggregate_coverage() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-runner-coverage-") as directory:
        record = Path(directory) / "timings.json"
        with patch.object(runner, "_module_names", return_value=["alpha", "beta"]), \
                patch.object(runner, "_lanes", return_value=_LANES), \
                patch.object(runner, "_load", side_effect=lambda *_args: _fixture([])), \
                patch.object(runner, "ProcessPoolExecutor") as pool:
            pool.return_value.__enter__.return_value.map.side_effect = map
            report = runner.run(record=record)
        ensure(report.findings == 0 and any(
            line == "2 case(s) run; 4 slow case(s) skipped; 2 case(s) skipped for unavailable lanes."
            for line in report.out), "suite report must aggregate worker coverage")
        units = json.loads(record.read_text(encoding="utf-8"))
        ensure([unit["name"] for unit in units] == ["alpha", "beta"]
               and all(unit["cases"] == 1 and unit["skipped_slow"] == 2
                       and unit["skipped_lane"] == 1 for unit in units),
               "timings must preserve module ordering and the same coverage as the report")


def _required_toolchain_lane() -> None:
    with patch.object(runner, "_module_names", return_value=["fixture"]), \
            patch.object(runner, "_lanes", return_value=_LANES), \
            patch.object(runner, "ProcessPoolExecutor") as pool:
        report = runner.run(require_toolchain=True)
        ensure(report.findings == 1 and not pool.called,
               "required native lane silently skipped tests or started workers without prerequisites")
        ensure(any("required lane unavailable" in line for line in report.out),
               "missing required native lane was not explained")
    calls: list[str] = []
    with patch.object(runner, "_module_names", return_value=["fixture"]), \
            patch.object(runner, "_lanes", return_value=frozenset({"any", "guest", "toolchain"})), \
            patch.object(runner, "_load", side_effect=lambda *_args: _fixture(calls)), \
            patch.object(runner, "ProcessPoolExecutor") as pool:
        pool.return_value.__enter__.return_value.map.side_effect = map
        report = runner.run(require_toolchain=True, slow=True)
        ensure(report.findings == 0 and calls == ["ordinary", "slow", "kernel", "slow-kernel"],
               "available required native lane did not execute all its selected cases")


def _native_lanes() -> None:
    with (
        patch.object(runner, "LANE", "guest"),
        patch.object(runner.shutil, "which", return_value="readelf"),
        patch.object(runner.proofenv, "toolchain_findings", side_effect=([], ["menhir"])),
        patch.object(runner.env, "target_findings", side_effect=(["simulator"], [])),
    ):
        ensure(runner._lanes() == {"any", "guest", "toolchain"}, "the parser lane requires a simulator")
        ensure(runner._lanes() == {"any", "guest", "target"}, "the simulator lane requires a parser")


def _lpt_and_fanout_merging() -> None:
    calls: list[tuple[str, int]] = []
    loaded: list[str] = []

    def fake_cases(name: str, *_args: object) -> list[Case]:
        loaded.append(name)
        return [Case(f"{name}-{idx}", lambda idx=idx, name=name: calls.append((name, idx))) for idx in range(4)]

    with tempfile.TemporaryDirectory(prefix="holdfast-runner-fanout-") as directory:
        fixtures = Path(directory)
        record = fixtures / "timings.json"
        (fixtures / "test_alpha_light.py").write_text("# light\n", encoding="utf-8")
        (fixtures / "test_heavy_indep.py").write_text(
            "INDEPENDENT_CASES = True\n# rocqchk\n# Case( Case( Case( Case(\n", encoding="utf-8")
        with (patch.object(runner, "TESTS", fixtures),
              patch.object(runner, "_lanes", return_value=_LANES),
              patch.object(runner, "_load", side_effect=lambda name, *_a: fake_cases(name)),
              patch.object(runner, "ProcessPoolExecutor") as pool):
            pool.return_value.__enter__.return_value.map.side_effect = map
            report = runner.run(jobs=4, record=record)
        ensure(report.findings == 0, f"fan-out runner reported unexpected findings: {report.out}")
        ensure(loaded == ["test_heavy_indep", "test_heavy_indep", "test_alpha_light"],
               f"LPT did not schedule both heavy slices first: {loaded}")
        ensure(sorted(calls) == [("test_alpha_light", idx) for idx in range(4)]
               + [("test_heavy_indep", idx) for idx in range(4)],
               f"fan-out changed the selected cases: {calls}")
        units = json.loads(record.read_text(encoding="utf-8"))
        ensure([unit["name"] for unit in units] == ["test_alpha_light", "test_heavy_indep"]
               and units[1]["cases"] == 4 and units[1]["share"] is None,
               f"fanned-out module did not merge cleanly in deterministic order: {units}")


def _fanout_batch_and_final_check_controls() -> None:
    loaded: list[str] = []

    def fake_cases(name: str, *_args: object) -> list[Case]:
        loaded.append(name)
        return [Case(f"{name}-{idx}", lambda: None) for idx in range(6)]

    with tempfile.TemporaryDirectory(prefix="holdfast-runner-batch-fanout-") as directory:
        fixtures = Path(directory)
        (fixtures / "test_local_batch.py").write_text(
            "INDEPENDENT_CASES = True\n# rocqchk BatchChecker\n" + "# Case(\n" * 6,
            encoding="utf-8",
        )
        (fixtures / "test_shared_final.py").write_text(
            "INDEPENDENT_CASES = True\n# rocqchk BatchChecker final_check=batch.verify_all\n" + "# Case(\n" * 6,
            encoding="utf-8",
        )
        with (patch.object(runner, "TESTS", fixtures),
              patch.object(runner, "_lanes", return_value=_LANES),
              patch.object(runner, "_load", side_effect=lambda name, *_a: fake_cases(name)),
              patch.object(runner, "ProcessPoolExecutor") as pool):
            pool.return_value.__enter__.return_value.map.side_effect = map
            report = runner.run(jobs=6)
        ensure(report.findings == 0, f"fanout batch control failed: {report.out}")
        ensure(loaded.count("test_local_batch") == 2 and loaded.count("test_shared_final") == 1,
               f"expected local BatchChecker to fan out and shared final_check= to stay serial: {loaded}")


def cases() -> list[Case]:
    return [Case("runner reports slow and unavailable-lane skips", _filter_coverage),
            Case("runner counts only its shard's skipped cases", _shard_coverage),
            Case("runner retains skipped coverage alongside failures", _failure_coverage),
            Case("runner checks shared proofs once for the selected cases", _final_checks),
            Case("runner aggregates coverage in reports and timings", _aggregate_coverage),
            Case("runner schedules LPT slices and merges independent fan-out", _lpt_and_fanout_merging),
            Case("runner fans out local BatchChecker modules while preserving shared final_check",
                 _fanout_batch_and_final_check_controls),
            Case("runner can require the native toolchain lane", _required_toolchain_lane),
            Case("runner selects parser and simulator lanes independently", _native_lanes)]
