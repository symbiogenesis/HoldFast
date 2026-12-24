# SPDX-License-Identifier: Apache-2.0
"""Regression history must only widen the pinned population."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import Case, Lane, ensure, raises
from toolchain import test_canaries as corpus
from toolchain.cli import test as runner

_LANES: frozenset[Lane] = frozenset({"host", "any"})


def _population() -> None:
    with TemporaryDirectory() as directory:
        root = Path(directory)
        for lane in ("host", "guest"):
            selection = corpus.select(root, lane, runner._module_names(None))
            expected = corpus.PORTABLE + (corpus.NATIVE if lane == "guest" else ())
            ensure(sum(map(len, selection.values())) == len(expected), "pinned case disappeared")
            for name, labels in selection.items():
                loaded = runner._load(name)
                if isinstance(loaded, str):
                    raise TypeError(loaded)
                lanes: frozenset[Lane] = _LANES if lane == "host" else frozenset({"any", "guest", "toolchain"})
                corpus.resolve(loaded, labels, lanes)


def _selection() -> None:
    with TemporaryDirectory() as directory:
        root = Path(directory)
        path = corpus.history(root, "host")
        names = [name for name, _ in corpus.PORTABLE]
        corpus.remember(path, {("fixture", "one")})
        corpus.remember(path, {("fixture", "two"), ("fixture", "one")})
        with raises(ValueError, msg="lost an undiscoverable regression"):
            corpus.select(root, "host", names)
        selected = corpus.select(root, "host", [*names, "fixture"])
        ensure(selected["fixture"] == {"one", "two"}, "history lost an earlier failure")
        worker = root / "worker"
        corpus.remember(corpus.history(worker, "host"), {("fixture", "third")})
        selected = corpus.select(worker, "host", [*names, "fixture"], primary=root)
        ensure(selected["fixture"] == {"one", "two", "third"}, "worker missed a landing regression")
        for raw in ("[]", '[["x", "a"], ["x", "a"]]', '[[7, "a"]]', '["truncated"'):
            path.write_text(raw, encoding="utf-8")
            with raises(ValueError):
                corpus.select(root, "host", names)
    one = Case("one", lambda: None)
    for cases in ([], [one, one], [Case("one", lambda: None, lane="guest")]):
        with raises(ValueError):
            corpus.resolve(cases, frozenset({"one"}), _LANES)


def _exercise() -> None:
    seen: list[str] = []

    def reject() -> None:
        seen.append("failed")
        raise ValueError("private diagnostic")

    failing = [Case("later", reject, slow=True), Case("shared", lambda: None, final_check=reject)]
    repaired = [Case(label, lambda label=label: seen.append(label), slow=True)
                for label in ("later", "shared", "seed", "other")]
    with (
        TemporaryDirectory() as directory,
        patch.object(runner, "_module_names", return_value=["fixture"]),
        patch.object(runner, "_lanes", return_value=_LANES),
        patch.object(runner, "LANE", "host"),
        patch.object(runner, "_primary_checkout", return_value=None),
        patch.object(runner, "ProcessPoolExecutor") as pool,
        patch.object(runner, "_load", return_value=failing) as load,
        patch.object(runner.test_selection, "capture", return_value=None) as capture,
        patch.object(corpus, "PORTABLE", (("fixture", "seed"),)),
    ):
        root = Path(directory)
        path = corpus.history(root, "host")
        pool.return_value.__enter__.return_value.map.side_effect = map
        ensure(runner.run(only="fixture", slow=True, baseline_root=root).findings == 2
               and not path.exists(), "focused failures escaped into the corpus")
        ensure(runner.run(slow=True, baseline_root=root).findings == 2, "failed full suite passed")
        data = path.read_bytes()
        ensure(b"private" not in data, "history retained diagnostic text")
        capture.reset_mock()
        seen.clear()
        load.return_value = repaired
        preview = runner.run(canary=True, preview=True, baseline_root=root)
        ensure(not preview.findings and not seen and sum(s.startswith("run fixture") for s in preview.lines) == 3,
               "preview ran cases or lost a learned failure")
        result = runner.run(canary=True, baseline_root=root)
        ensure(not result.findings and seen == ["later", "shared", "seed"],
               "canary missed a slow or shared failure, or ran unrelated tests")
        ensure(not capture.called and path.read_bytes() == data, "canary refreshed baseline or forgot failures")
        load.return_value = repaired[1:]
        ensure(runner.run(canary=True, baseline_root=root).findings > 0, "vanished case passed")


def cases() -> list[Case]:
    return [
        Case("pinned regression cases still resolve on both platforms", _population),
        Case("canary selection rejects stale, malformed or unavailable inputs", _selection),
        Case("full failures persist across repair without upgrading focused verdicts", _exercise),
    ]
