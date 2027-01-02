# SPDX-License-Identifier: Apache-2.0
"""Test-selection coverage stays explicit across filters, failures, and shards."""

import json
import os
import shutil
import tempfile
from contextlib import chdir
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, Lane, ensure, temporary_directory
from toolchain import corpus, hashing, test_cache, test_selection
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
                   for line in report.lines), "module report hid its skipped coverage")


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
    ensure(any("fixture failure" in line for line in report.lines)
           and any("skipped:" in line for line in report.lines),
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
    with temporary_directory(prefix="holdfast-runner-coverage-") as directory:
        record = directory / "timings.json"
        with patch.object(runner, "_module_names", return_value=["alpha", "beta"]), \
                patch.object(runner, "_lanes", return_value=_LANES), \
                patch.object(runner, "_load", side_effect=lambda *_args: _fixture([])), \
                patch.object(runner, "ProcessPoolExecutor") as pool:
            pool.return_value.__enter__.return_value.map.side_effect = map
            report = runner.run(record=record)
        ensure(report.findings == 0 and any(
            line == "2 case(s) run; 4 slow case(s) skipped; 2 case(s) skipped for unavailable lanes."
            for line in report.lines), "suite report must aggregate worker coverage")
        units = json.loads(record.read_text(encoding="utf-8"))
        ensure([unit["name"] for unit in units] == ["alpha", "beta"]
               and all(unit["cases"] == 1 and unit["skipped_slow"] == 2
                       and unit["skipped_lane"] == 1 for unit in units),
               "timings must preserve module ordering and the same coverage as the report")


def _focused_union() -> None:
    calls: list[str] = []
    with temporary_directory(prefix="holdfast-runner-filters-") as root:
        record = root / "timings.json"
        for name in ("test_a", "test_ab", "test_b", "test_unused"):
            (root / f"{name}.py").touch()
        with (patch.object(runner, "TESTS", root),
              patch.object(runner, "_lanes", return_value=_LANES) as lanes,
              patch.object(runner.timings, "take_output_path", return_value=record),
              patch.object(runner, "_load", side_effect=lambda name, *_a: [Case(name, lambda: calls.append(name))]),
              patch.object(runner, "ProcessPoolExecutor") as pool,
              patch.object(test_cache, "lookup_many") as cache,
              patch.object(test_selection, "save") as save):
            pool.return_value.__enter__.return_value.map.side_effect = map
            status = runner.main(["--only", "b", "--only", "test_a", "--only", "b"])
            expected = ["test_a", "test_ab", "test_b"]
            ensure(status == 0 and sorted(calls) == expected and pool.call_count == lanes.call_count == 1,
                   f"focused filters must schedule one fresh union in one pool: {calls}")
            units = json.loads(record.read_text(encoding="utf-8"))
            ensure([unit["name"] for unit in units] == expected and all(unit["cases"] == 1 for unit in units),
                   f"filtered timings must retain each module once in discovery order: {units}")
            ensure(not cache.called and not save.called, "focused runs consulted the cache or published a baseline")
            pool.reset_mock()
            for filters in (("test_a", "missing"), ("test_a", " "), ()):
                report = runner.run(only=filters)
                ensure(report.findings > 0 and not pool.called, f"runner accepted an incomplete selection: {filters}")


def _required_toolchain_lane() -> None:
    with patch.object(runner, "_module_names", return_value=["fixture"]), \
            patch.object(runner, "_lanes", return_value=_LANES), \
            patch.object(runner, "ProcessPoolExecutor") as pool:
        report = runner.run(require_toolchain=True)
        ensure(report.findings == 1 and not pool.called,
               "required native lane silently skipped tests or started workers without prerequisites")
        ensure(any("required lane unavailable" in line for line in report.lines),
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

        def record_call(idx: int) -> str:
            calls.append((name, idx))
            return f"used a runtime for {name}"

        return [Case(f"{name}-{idx}", lambda idx=idx: record_call(idx)) for idx in range(4)]

    with temporary_directory(prefix="holdfast-runner-fanout-") as fixtures:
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
        ensure(report.findings == 0, f"fan-out runner reported unexpected findings: {report.lines}")
        for module in ("test_alpha_light", "test_heavy_indep"):
            ensure(report.lines.count(f"       used a runtime for {module}") == 1,
                   "the runtime observation must survive both plain and split modules exactly once")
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

    with temporary_directory(prefix="holdfast-runner-batch-fanout-") as fixtures:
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
        ensure(report.findings == 0, f"fanout batch control failed: {report.lines}")
        ensure(loaded.count("test_local_batch") == 2 and loaded.count("test_shared_final") == 1,
               f"expected local BatchChecker to fan out and shared final_check= to stay serial: {loaded}")


def _affected_input_capture() -> None:
    module = "tools/tests/test_holdfast_elaboration_protocol.py"
    fixture = "tools/tests/test_holdfast_elaborate.py"
    compiler = "tools/toolchain/example.py"
    assembler = "tools/cheriasm/asm.py"
    files = (*test_selection.SHARED_FILES, module, fixture, "tools/tests/test_estimates.py", compiler,
             *test_selection.ASSEMBLY_DATA, *test_selection.FANOUT_DATA)
    with temporary_directory(prefix="holdfast-test-inputs-") as root:
        for name in files:
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"original {name}\n", encoding="utf-8")
        shutil.copyfile(TOOLS / "cheriasm-pin.json", root / "tools/cheriasm-pin.json")
        shutil.copytree(TOOLS / "cheriasm", root / "tools/cheriasm", ignore=shutil.ignore_patterns("__pycache__"))
        with (chdir(root),
              patch.object(corpus, "_git", return_value=[]),
              patch.object(corpus, "git_revision", return_value="a" * 40),
              patch.object(test_cache, "_probe_tool_locations", return_value={}),
              patch.object(corpus, "read_index", return_value=corpus.Index(files, {}, frozenset(files))),
              patch.object(test_selection, "_runtime_files", return_value="runtime") as runtime):
            def capture(*, slow: bool = False, lanes: frozenset[str] = _LANES) -> str | None:
                ctx = test_cache.capture_context(test_selection.observe(root), lanes, slow=slow, require_toolchain=False)
                return ctx.baseline_key if ctx is not None else None

            original = capture()
            ensure(original is not None, "declared tracked inputs could not be captured")
            (root / fixture).write_text("updated fixture\n", encoding="utf-8")
            ensure(capture() == original, "a test fixture invalidated unrelated modules")
            ensure(capture(slow=True) != original, "a baseline carried into a different profile was eligible")
            ensure(capture(lanes=frozenset({"any", "guest"})) != original,
                   "a baseline carried into a different lane was eligible")
            (root / "tools/tests/untracked.py").write_text("# new import\n", encoding="utf-8")
            ensure(capture() is None,
                   "an untracked import was admitted into the shared closure")
            (root / "tools/tests/untracked.py").unlink()
            runtime.return_value = "other runtime"
            ensure(capture() != original,
                   "a changed runtime reused the baseline")
            runtime.return_value = "runtime"
            for source in (assembler, "tools/cheriasm/py.typed", *test_selection.ASSEMBLY_DATA, *test_selection.FANOUT_DATA):
                saved = (root / source).read_bytes()
                (root / source).write_text("changed\n", encoding="utf-8")
                ensure(capture() != original, f"a change to {source} reused the baseline")
                (root / source).write_bytes(saved)
                ensure(capture() is not None, f"restoring {source} did not restore cache eligibility")
            (root / compiler).write_text("updated compiler\n", encoding="utf-8")
            ensure(capture() != original,
                   "a changed shared compiler input reused the baseline")


def _affected_baseline_lifecycle() -> None:
    names = ["test_estimates", "test_host", "test_validate"]
    calls: list[str] = []
    fixture = "tools/tests/test_support.py"
    files = (*test_selection.SHARED_FILES, *test_selection.FANOUT_DATA, fixture,
             *(f"tools/tests/{name}.py" for name in names))

    def loaded(name: str, *_args: object) -> list[Case]:
        if name == "test_host":
            (root / "host-output.txt").write_text("uncacheable", encoding="utf-8")
        if name == "test_validate":
            return [Case("guest case", lambda: calls.append(name), lane="guest")]
        return [Case(name, lambda: calls.append(name))]

    with (tempfile.TemporaryDirectory(prefix="holdfast-affected-runner-") as directory,
          patch.object(runner, "_module_names", return_value=names),
          patch.object(runner, "_lanes", return_value=_LANES),
          patch.object(runner, "_load", side_effect=loaded) as load,
          patch.object(runner, "ProcessPoolExecutor") as pool,
          chdir(directory),
          patch.object(corpus, "_git", return_value=[]),
          patch.object(corpus, "git_revision", return_value="a" * 40),
          patch.object(corpus, "read_index", return_value=corpus.Index(files, {}, frozenset(files))),
          patch.object(test_cache, "_probe_tool_locations", return_value={}),
          patch.object(test_cache, "cache_root", return_value=Path(directory) / "out/cache"),
          patch.object(test_selection, "_runtime_files", return_value="runtime") as runtime):
        root = Path(directory).resolve()
        for name in files:
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("from tests import test_support" if name.endswith("test_estimates.py") else "",
                            encoding="utf-8")
        baseline = test_selection.baseline_path(root, slow=False, require_toolchain=False)
        pool.return_value.__enter__.return_value.map.side_effect = map
        preview = runner.run(baseline_root=root, affected=True, preview=True)
        ensure(preview.findings == 0 and not pool.called and not baseline.exists()
               and all(f"run {name}: no usable complete passing baseline" in preview.lines for name in names),
               "preview ran tests, wrote a baseline, or missed the complete fallback")
        ensure(runner.run(baseline_root=root, affected=True).findings == 0 and not baseline.exists(),
               "affected fallback replaced the baseline")
        ensure(runner.run(baseline_root=root, use_cache=True).findings == 0 and baseline.is_file(),
               "complete passing run did not write a baseline")
        accepted = baseline.read_bytes()
        saved = test_selection.load(baseline)
        ensure(saved is not None and set(saved.modules) == {"test_estimates"},
               f"baseline credited a lane-skipped or uncacheable module: {saved}")
        pool.reset_mock()
        preview = runner.run(baseline_root=root, affected=True, preview=True)
        ensure(not pool.called and "skip test_estimates: tracked inputs match the passing baseline" in preview.lines,
               "preview started workers or failed to show the unchanged module")
        calls.clear()
        report = runner.run(baseline_root=root, affected=True)
        ensure(report.findings == 0 and calls == ["test_host"] and baseline.read_bytes() == accepted,
               "affected run selected the wrong cases or rewrote its baseline")

        (root / fixture).write_text("# changed fixture", encoding="utf-8")
        calls.clear()
        ensure(runner.run(baseline_root=root, affected=True).findings == 0
               and sorted(calls) == ["test_estimates", "test_host"] and baseline.read_bytes() == accepted,
               "changed test did not keep running against the last complete passing baseline")
        ensure(runner.run(only="host", baseline_root=root).findings == 0 and baseline.read_bytes() == accepted,
               "partial run replaced the baseline")
        runtime.side_effect = ("runtime", "changed", "changed")
        ensure(runner.run(baseline_root=root).findings == 0 and baseline.read_bytes() == accepted,
               "source change during a complete run replaced the baseline")
        runtime.side_effect = None
        load.side_effect = None
        load.return_value = "failed to load"
        ensure(runner.run(baseline_root=root).findings > 0 and baseline.read_bytes() == accepted,
               "failed complete run replaced the baseline")

        corrupted = json.loads(accepted)
        corrupted["modules"]["test_estimates"] = "d" * 64
        baseline.write_text(json.dumps(corrupted), encoding="utf-8")
        ensure(test_selection.load(baseline) is None, "a substituted verdict survived baseline verification")
        baseline.write_text('{"format": "holdfast-test-baseline-v1", "format": "broken"}', encoding="utf-8")
        preview = runner.run(baseline_root=root, affected=True, preview=True)
        ensure(all(f"run {name}: no usable complete passing baseline" in preview.lines for name in names),
               "invalid baseline selected a subset of modules")


def _worker_limits() -> None:
    with patch.object(runner.os, "process_cpu_count", return_value=24):
        with patch.object(runner.sys, "platform", "win32"):
            ensure(runner._worker_budget(None, 0.099) == 8, "fast Windows host lost parallelism")
            ensure(runner._worker_budget(None, 0.1) == 2, "slow Windows host did not limit contention")
            ensure(runner._worker_budget(6, 0.4) == 6, "slow Git overrode explicit jobs")
        with patch.object(runner.sys, "platform", "linux"):
            ensure(runner._worker_budget(None, 0.4) == 12, "Windows limit applied to Linux")
    with patch.object(runner.os, "process_cpu_count", return_value=1):
        ensure(runner._worker_budget(None, 0.4) == 1, "automatic limit exceeded available CPUs")


def _editor_pool_isolation() -> None:
    editor = {"test_holdfast_lsp_delta": "# short", "test_authoring": "from tests.lsp_wire import frame",
              "test_session": "session = DiagnosticSession()",
              "test_preview": "from tests.playground_runtime import run_playground_script"}
    rest = {f"test_{idx}": "# short" for idx in range(9)}
    modules = editor | rest
    observed: list[tuple[str, str]] = []

    def loaded(name: str, *_args: object) -> list[Case]:
        observed.append((name, os.environ[hashing.TEST_WORKERS_ENV]))
        return [Case(name, lambda: None)]

    with (temporary_directory(prefix="holdfast-runner-editor-") as root,
          patch.object(runner, "_worker_budget", side_effect=(2, 8)),
          patch.object(runner, "_lanes", return_value=_LANES),
          patch.object(runner, "_module_names", return_value=sorted(modules)),
          patch.object(runner, "_module_source", side_effect=modules.__getitem__),
          patch.object(runner, "_load", side_effect=loaded),
          patch.object(runner, "ProcessPoolExecutor") as pool):
        pool.return_value.__enter__.return_value.map.side_effect = map
        record = root / "timings.json"
        report = runner.run(record=record)
        ensure(not report.findings and [c.kwargs["max_workers"] for c in pool.call_args_list] == [2, 8],
               "slow Git should constrain just the separate editor pool")
        ensure(sorted(observed[:len(editor)]) == sorted((name, "2") for name in editor)
               and sorted(observed[len(editor):]) == sorted((name, "8") for name in rest),
               f"wrong membership or worker counts for the two batches: {observed}")
        ensure([unit["name"] for unit in json.loads(record.read_text(encoding="utf-8"))] == sorted(modules),
               "editor isolation changed report order or dropped modules")


def _focused_scheduling() -> None:
    calls: list[str] = []
    with (temporary_directory(prefix="holdfast-runner-scheduling-") as root,
          patch.object(runner, "TESTS", root / "tools/tests"),
          patch.object(runner, "LANE", "guest"),
          patch.object(runner, "_lanes", return_value=_LANES),
          patch.object(runner, "_load", side_effect=lambda name, *_a: [Case(name, lambda: calls.append(name))]),
          patch.object(runner, "ProcessPoolExecutor") as pool):
        pool.return_value.__enter__.return_value.map.side_effect = map
        runner.TESTS.mkdir(parents=True)
        (runner.TESTS / "test_short.py").write_text("# lightweight\n" * 50, encoding="utf-8")
        (runner.TESTS / "test_service.py").write_text("service.verify_projection()", encoding="utf-8")
        filters = ("short", "service")
        ensure(not runner.run(only=filters).findings and calls == ["test_service", "test_short"],
               f"cold native replays started late: {calls}")
        calls.clear()
        hints = runner._timing_hints_path(root, slow=False, require_toolchain=False)
        runner._save_timing_hints(hints, {"test_short": 12.0, "test_service": 1.0})
        ensure(not runner.run(only=filters).findings and calls == ["test_short", "test_service"],
               f"fresh focused execution ignored local module costs: {calls}")


def _unusable_timing_hints() -> None:
    with temporary_directory(prefix="holdfast-runner-hints-") as root:
        path = root / "hints.json"
        for invalid in ("1e308", "9" * 400, "9" * 5000, "-1", "true", "NaN"):
            path.write_text('{"format":"holdfast-test-timings-v1","modules":{"ok":2,"bad":' + invalid + "}}",
                            encoding="utf-8")
            ensure(runner._load_timing_hints(path) == {"ok": 2.0},
                   "invalid hint must not break scheduling or discard valid module timings")
        path.write_text("[" * 5000 + "]" * 5000, encoding="utf-8")
        ensure(runner._load_timing_hints(path) == {}, "unreadable timing history affected test execution")


def _timing_guided_lpt_and_worker_env() -> None:
    scheduled: list[str] = []
    seen_env: list[str | None] = []
    fake_elapsed = {"test_a_first": 0.2, "test_b_slow": 20.0, "test_c_fast_heavy": 0.5}

    def fake_cases(name: str, *_args: object) -> list[Case]:
        scheduled.append(name)
        seen_env.append(os.environ.get(hashing.TEST_WORKERS_ENV))
        return [Case(f"{name}-{idx}", lambda: None) for idx in range(6)]

    with temporary_directory(prefix="holdfast-runner-timings-") as root:
        hints_path = runner._timing_hints_path(root, slow=False, require_toolchain=False)
        if hints_path is None:
            raise AssertionError("timing hints path was unexpectedly None")
        hints_path.parent.mkdir(parents=True, exist_ok=True)
        hints_path.write_text('{"format": "broken", "modules": {"test_b_slow": "bad"}}', encoding="utf-8")
        ensure(runner._load_timing_hints(hints_path) == {}, "corrupt timing hints did not fall back to empty")

        (root / "test_a_first.py").write_text("# light\n", encoding="utf-8")
        (root / "test_b_slow.py").write_text("INDEPENDENT_CASES = True\n" + "# Case(\n" * 6, encoding="utf-8")
        (root / "test_c_fast_heavy.py").write_text(
            "INDEPENDENT_CASES = True\n# rocqchk\n" + "# Case(\n" * 6, encoding="utf-8",
        )
        runner._save_timing_hints(hints_path, fake_elapsed)
        ensure(runner._load_timing_hints(hints_path) == fake_elapsed, "saved timing hints did not round-trip")

        prior = os.environ.get(hashing.TEST_WORKERS_ENV)
        with (patch.object(runner, "TESTS", root),
              patch.object(runner, "_lanes", return_value=_LANES),
              patch.object(runner, "_load", side_effect=lambda name, *_a: fake_cases(name)),
              patch.object(runner, "ProcessPoolExecutor") as pool,
              patch.object(test_selection, "observe", return_value=None)):
            pool.return_value.__enter__.return_value.map.side_effect = map
            progress: list[str] = []
            report = runner.run(jobs=6, baseline_root=root, progress=progress.append)
        ensure(progress == ["Running 3 of 3 test module(s) with 6 worker(s) (0 cached)."],
               f"progress must count modules separately from scheduled slices: {progress}")
        ensure(report.findings == 0, f"timing-guided run failed: {report.lines}")
        ensure(os.environ.get(hashing.TEST_WORKERS_ENV) == prior,
               f"{hashing.TEST_WORKERS_ENV} leaked across runner.run()")
        # test_b_slow (20s -> 5 slices of ~4s weight) schedules first; fast-heavy (<3s) avoids fanout.
        ensure(scheduled[:5] == ["test_b_slow"] * 5 and scheduled.count("test_c_fast_heavy") == 1,
               f"timing-guided LPT or fast-heavy skip mismatched: {scheduled}")
        ensure(seen_env == ["6"] * len(scheduled), f"expected worker budget env in pool: {seen_env}")


def cases() -> list[Case]:
    return [Case("runner reports slow and unavailable-lane skips", _filter_coverage),
            Case("runner counts only its shard's skipped cases", _shard_coverage),
            Case("runner retains skipped coverage alongside failures", _failure_coverage),
            Case("runner checks shared proofs once for the selected cases", _final_checks),
            Case("runner aggregates coverage in reports and timings", _aggregate_coverage),
            Case("repeated filters require every match and schedule a single fresh union", _focused_union),
            Case("runner schedules LPT slices and merges independent fan-out", _lpt_and_fanout_merging),
            Case("runner fans out local BatchChecker modules while preserving shared final_check",
                 _fanout_batch_and_final_check_controls),
            Case("worker limits adapt to slow Git on Windows and honor explicit jobs", _worker_limits),
            Case("only editor modules run in the slow Git pool and all results retain discovery order",
                 _editor_pool_isolation),
            Case("focused batches start cold replays early and prefer measured costs", _focused_scheduling),
            Case("unusable timing hints do not interrupt test scheduling", _unusable_timing_hints),
            Case("timing-guided LPT and worker budget env stay consistent across runs",
                 _timing_guided_lpt_and_worker_env),
            Case("affected-test capture binds working-tree inputs, runtime, lane, and profile", _affected_input_capture),
            Case("only complete passing unselected runs replace an affected-test baseline", _affected_baseline_lifecycle),
            Case("runner can require the native toolchain lane", _required_toolchain_lane),
            Case("runner selects parser and simulator lanes independently", _native_lanes)]
