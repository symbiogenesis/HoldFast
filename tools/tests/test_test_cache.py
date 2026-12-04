# SPDX-License-Identifier: Apache-2.0
"""Soundness and invalidation tests for persistent digest caching and per-module test verdict caching."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure
from toolchain import hashing, test_cache
from toolchain.cli import test as runner

INDEPENDENT_CASES = True
_LANES = frozenset({"any", "host" if sys.platform == "win32" else "guest"})


def _git(cwd: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True)


def _init_fixture_repo(root: Path, files: dict[str, str]) -> None:
    for rel, content in files.items():
        target = root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8", newline="\n")
    _git(root, "init", "--quiet")
    _git(root, "-c", "core.autocrlf=false", "add", "--", *sorted(files))
    _git(
        root,
        "-c",
        "user.name=HoldFast Test",
        "-c",
        "user.email=test@example.invalid",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "--quiet",
        "-m",
        "fixture",
    )


def _persistent_digest_cache_and_observer() -> None:
    saved_files = dict(hashing._FILE_DIGEST_CACHE)
    saved_git = dict(hashing._GIT_SHA256_CACHE)
    saved_new_files = dict(hashing._NEW_FILE_ENTRIES)
    saved_new_git = dict(hashing._NEW_GIT_ENTRIES)
    saved_state = dict(hashing._PERSISTENT_STATE)
    saved_env = os.environ.get(hashing.DIGEST_CACHE_ENV)
    observed: list[Path] = []
    try:
        with tempfile.TemporaryDirectory(prefix="holdfast-digest-cache-") as tmp:
            tmp_dir = Path(tmp)
            cache_file = tmp_dir / "digests-v1.json"
            subject = tmp_dir / "subject.txt"
            subject.write_bytes(b"alpha\n")
            info = subject.stat()
            racy_now = max(info.st_mtime_ns, info.st_ctime_ns) + 1_000_000
            clean_now = max(info.st_mtime_ns, info.st_ctime_ns) + hashing.RACILY_CLEAN_NS + 1_000_000

            os.environ[hashing.DIGEST_CACHE_ENV] = str(cache_file)
            hashing._FILE_DIGEST_CACHE.clear()
            hashing._GIT_SHA256_CACHE.clear()
            hashing._NEW_FILE_ENTRIES.clear()
            hashing._NEW_GIT_ENTRIES.clear()
            hashing._PERSISTENT_STATE.update({"loaded": False, "env": None})

            with patch.object(hashing.time, "time_ns", return_value=racy_now):
                digest_racy = hashing.file_sha256(subject)
                ensure(hashing.cached_file_digest(subject) is None, "racy file was cached")
            hashing.flush_persistent_cache()
            ensure(not cache_file.exists(), "racy entry leaked to persistent digest cache")

            with patch.object(hashing.time, "time_ns", return_value=clean_now):
                digest_clean = hashing.file_sha256(subject)
                git_pair = hashing.file_git_and_sha256(subject, "sha1")
                ensure(digest_racy == digest_clean and git_pair[1] == digest_clean, "digest mismatch")
            hashing.flush_persistent_cache()
            ensure(cache_file.is_file(), "persistent digest cache was not written")

            hashing._FILE_DIGEST_CACHE.clear()
            hashing._GIT_SHA256_CACHE.clear()
            hashing._PERSISTENT_STATE.update({"loaded": False, "env": None})

            prev = hashing.set_read_observer(observed.append)
            try:
                with patch.object(hashing.time, "time_ns", return_value=clean_now):
                    hit = hashing.cached_file_digest(subject)
                    ensure(hit == (digest_clean, len(b"alpha\n")), f"persistent hit failed: {hit!r}")
                    git_hit = hashing.file_git_and_sha256(subject, "sha1")
                    ensure(git_hit == git_pair, f"persistent git+sha256 hit failed: {git_hit!r}")
                    ensure(observed.count(subject) == 2, f"read observer missed cached hits: {observed!r}")
            finally:
                hashing.set_read_observer(prev)

            subject.write_bytes(b"beta!!\n")
            after_edit = subject.stat()
            after_clean_now = max(after_edit.st_mtime_ns, after_edit.st_ctime_ns) + hashing.RACILY_CLEAN_NS + 1_000_000
            with patch.object(hashing.time, "time_ns", return_value=after_clean_now):
                ensure(hashing.cached_file_digest(subject) is None, "modified file kept stale digest")
                ensure(hashing.file_sha256(subject) != digest_clean, "modified file returned stale sha256")
    finally:
        hashing._FILE_DIGEST_CACHE.clear()
        hashing._FILE_DIGEST_CACHE.update(saved_files)
        hashing._GIT_SHA256_CACHE.clear()
        hashing._GIT_SHA256_CACHE.update(saved_git)
        hashing._NEW_FILE_ENTRIES.clear()
        hashing._NEW_FILE_ENTRIES.update(saved_new_files)
        hashing._NEW_GIT_ENTRIES.clear()
        hashing._NEW_GIT_ENTRIES.update(saved_new_git)
        hashing._PERSISTENT_STATE.clear()
        hashing._PERSISTENT_STATE.update(saved_state)
        if saved_env is None:
            os.environ.pop(hashing.DIGEST_CACHE_ENV, None)
        else:
            os.environ[hashing.DIGEST_CACHE_ENV] = saved_env


def _provenance_tracking_and_refusals() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-prov-") as tmp:
        repo = Path(tmp).resolve()
        (repo / "fixtures").mkdir()
        (repo / "scanned").mkdir()
        (repo / "out" / "logs").mkdir(parents=True)
        data_file = repo / "fixtures" / "data.txt"
        data_file.write_text("hello\n", encoding="utf-8")
        (repo / "scanned" / "item.txt").write_text("x\n", encoding="utf-8")
        cached_file = repo / "fixtures" / "hashed.txt"
        cached_file.write_text("hashed\n", encoding="utf-8")
        info = cached_file.stat()
        clean_now = max(info.st_mtime_ns, info.st_ctime_ns) + hashing.RACILY_CLEAN_NS + 1_000_000

        with (
            patch.object(hashing.time, "time_ns", return_value=clean_now),
            test_cache.record_module_provenance(repo) as holder,
        ):
            _ = data_file.read_text(encoding="utf-8")
            _ = sorted(p.name for p in (repo / "scanned").iterdir())
            _ = hashing.file_sha256(cached_file)
            _ = hashing.file_sha256(cached_file)
            from toolchain import timings as lazy_timings

            _ = lazy_timings.TIMINGS_ENV
            subprocess.run([sys.executable, "-c", "pass"], cwd=tempfile.gettempdir(), check=True)
            test_cache._audit_hook("socket.connect", (None, ("127.0.0.1", 8080)))
        prov = holder.provenance
        if prov is None:
            raise AssertionError("provenance was not captured")
        ensure(not prov.uncacheable_reasons, f"unexpected uncacheable: {prov!r}")
        ensure(
            "fixtures/data.txt" in prov.repo_files and "fixtures/hashed.txt" in prov.repo_files,
            f"missing opened/hashed repo files: {prov.repo_files!r}",
        )
        ensure("scanned" in prov.repo_dirs, f"missing scanned repo dir: {prov.repo_dirs!r}")
        ensure("toolchain.timings" in prov.runtime_imports, f"missing lazy import: {prov.runtime_imports!r}")

        with test_cache.record_module_provenance(repo) as write_holder:
            (repo / "fixtures" / "written.txt").write_text("mutated\n", encoding="utf-8")
        ensure(
            write_holder.provenance is not None and any(
                r.startswith("repo-write:") for r in write_holder.provenance.uncacheable_reasons
            ),
            f"repo write was not marked uncacheable: {write_holder.provenance!r}",
        )

        with test_cache.record_module_provenance(repo) as sub_holder:
            subprocess.run([sys.executable, "-c", "pass"], cwd=repo, check=True)
        ensure(
            sub_holder.provenance is not None and "child-python-in-repo" in sub_holder.provenance.uncacheable_reasons,
            f"repo-scoped python child was not marked uncacheable: {sub_holder.provenance!r}",
        )

        with test_cache.record_module_provenance(repo) as net_holder:
            test_cache._audit_hook("socket.connect", (None, ("203.0.113.10", 443)))
        ensure(
            net_holder.provenance is not None and "network:socket.connect" in net_holder.provenance.uncacheable_reasons,
            f"external socket connect was not marked uncacheable: {net_holder.provenance!r}",
        )

        with test_cache.record_module_provenance(repo) as temp_exe_holder:
            with tempfile.TemporaryDirectory(prefix="holdfast-temp-exe-") as exe_tmp:
                temp_exe = Path(exe_tmp) / ("fake-tool.cmd" if sys.platform == "win32" else "fake-tool.sh")
                temp_exe.write_text("@echo off\n" if sys.platform == "win32" else "#!/bin/sh\nexit 0\n", encoding="utf-8")
                if sys.platform != "win32":
                    temp_exe.chmod(0o755)
                subprocess.run([str(temp_exe)], cwd=exe_tmp, check=True)
            _git(repo, "-C", tempfile.gettempdir(), "--version")
        ensure(
            temp_exe_holder.provenance is not None and not temp_exe_holder.provenance.uncacheable_reasons,
            f"ephemeral temp executable or git -C temp was marked uncacheable: {temp_exe_holder.provenance!r}",
        )


def _invalidation_across_all_dependency_surfaces() -> None:
    files = {
        ".gitignore": "/out/\n",
        "tools/run.py": "# run\n",
        "tools/pyproject.toml": "[project]\nname='hf'\n",
        "tools/uv.lock": "version = 1\n",
        "tools/tests/__init__.py": "",
        "tools/tests/harness.py": "# harness\n",
        "tools/toolchain/__init__.py": "",
        "tools/toolchain/helper_top.py": "VALUE = 1\n",
        "tools/toolchain/helper_lazy.py": "LAZY = 2\n",
        "tools/toolchain/unrelated.py": "OTHER = 3\n",
        "tools/tests/test_sample.py": "from toolchain import helper_top\n",
        "tools/tests/test_git_user.py": "# reads git head\n",
        "fixtures/data.txt": "payload\n",
        "scanned/a.txt": "a\n",
        "README.md": "readme\n",
    }
    saved_cwd = Path.cwd()
    with tempfile.TemporaryDirectory(prefix="holdfast-cache-inv-") as tmp:
        tmp_dir = Path(tmp).resolve()
        repo = tmp_dir / "repo"
        repo.mkdir()
        cache_dir = tmp_dir / "verdict-cache"
        ext_file = tmp_dir / "external.txt"
        ext_file.write_text("ext-1\n", encoding="utf-8", newline="\n")
        _init_fixture_repo(repo, files)
        try:
            os.chdir(repo)
            ctx = test_cache.capture_context(repo, _LANES, slow=False, require_toolchain=False)
            if ctx is None:
                raise AssertionError("failed to capture clean fixture context")

            sample_prov = test_cache.ModuleProvenance(
                runtime_imports=frozenset({"toolchain.helper_lazy"}),
                repo_files=frozenset({"fixtures/data.txt"}),
                repo_dirs=frozenset({"scanned"}),
                external_files=frozenset({str(ext_file)}),
                tool_executables=frozenset(),
                uses_rocq_lib=False,
                uses_parser_sources=False,
                uses_parser_checked=False,
                uses_docs_web=False,
                uses_editor_assets=False,
                uses_rustc=False,
                uses_git_index=False,
                uses_repo_git_head=False,
                uncacheable_reasons=(),
            )
            git_prov = test_cache.ModuleProvenance(
                runtime_imports=frozenset(),
                repo_files=frozenset(),
                repo_dirs=frozenset(),
                external_files=frozenset(),
                tool_executables=frozenset(),
                uses_rocq_lib=False,
                uses_parser_sources=False,
                uses_parser_checked=False,
                uses_docs_web=False,
                uses_editor_assets=False,
                uses_rustc=False,
                uses_git_index=False,
                uses_repo_git_head=True,
                uncacheable_reasons=(),
            )
            test_cache.store_many(
                cache_dir,
                ctx,
                {
                    "test_sample": (3, 1, 0, 1.25, sample_prov),
                    "test_git_user": (1, 0, 0, 0.25, git_prov),
                },
            )
            hits = test_cache.lookup_many(cache_dir, ctx, ["test_sample", "test_git_user"])
            ensure(set(hits) == {"test_sample", "test_git_user"}, f"clean lookup missed: {hits!r}")
            ensure(hits["test_sample"].cases == 3 and hits["test_sample"].skipped_slow == 1, "metadata mismatch")

            # Unrelated toolchain module edit keeps test_sample cached!
            unrelated = repo / "tools/toolchain/unrelated.py"
            unrelated.write_text("OTHER = 99\n", encoding="utf-8")
            ensure("test_sample" in test_cache.lookup_many(cache_dir, ctx, ["test_sample"]), "unrelated edit missed")
            unrelated.write_text("OTHER = 3\n", encoding="utf-8")

            # Each real dependency surface must invalidate test_sample immediately.
            mutations: list[tuple[str, Path, str, str]] = [
                ("test module", repo / "tools/tests/test_sample.py", "from toolchain import helper_top\n# edit\n",
                 files["tools/tests/test_sample.py"]),
                ("top-level import", repo / "tools/toolchain/helper_top.py", "VALUE = 99\n",
                 files["tools/toolchain/helper_top.py"]),
                ("lazy import", repo / "tools/toolchain/helper_lazy.py", "LAZY = 99\n",
                 files["tools/toolchain/helper_lazy.py"]),
                ("repo file", repo / "fixtures/data.txt", "changed\n", files["fixtures/data.txt"]),
                ("external file", ext_file, "ext-2\n", "ext-1\n"),
            ]
            for label, target_path, bad_text, orig_text in mutations:
                target_path.write_text(bad_text, encoding="utf-8", newline="\n")
                ensure(
                    "test_sample" not in test_cache.lookup_many(cache_dir, ctx, ["test_sample"]),
                    f"editing {label} did not invalidate cache",
                )
                target_path.write_text(orig_text, encoding="utf-8", newline="\n")
                ensure(
                    "test_sample" in test_cache.lookup_many(cache_dir, ctx, ["test_sample"]),
                    f"restoring {label} did not recover cache",
                )

            extra_in_dir = repo / "scanned/b.txt"
            extra_in_dir.write_text("b\n", encoding="utf-8")
            ensure("test_sample" not in test_cache.lookup_many(cache_dir, ctx, ["test_sample"]), "dir add missed")
            extra_in_dir.unlink()

            # Untracked .py file under tools/tests refuses context capture completely.
            shadow = repo / "tools/tests/shadow.py"
            shadow.write_text("# untracked\n", encoding="utf-8")
            ensure(
                test_cache.capture_context(repo, _LANES, slow=False, require_toolchain=False) is None,
                "untracked Python module did not disable context capture",
            )
            shadow.unlink()

            # Advancing git HEAD invalidates test_git_user while test_sample stays valid.
            (repo / "README.md").write_text("updated readme\n", encoding="utf-8")
            _git(repo, "-c", "core.autocrlf=false", "add", "--", "README.md")
            _git(
                repo,
                "-c",
                "user.name=HoldFast Test",
                "-c",
                "user.email=test@example.invalid",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "--quiet",
                "-m",
                "update readme",
            )
            ctx2 = test_cache.capture_context(repo, _LANES, slow=False, require_toolchain=False)
            if ctx2 is None:
                raise AssertionError("failed to recapture context after README commit")
            hits2 = test_cache.lookup_many(cache_dir, ctx2, ["test_sample", "test_git_user"])
            ensure(
                "test_sample" in hits2 and "test_git_user" not in hits2,
                f"git HEAD change misclassified modules: {hits2!r}",
            )

            # Corrupt cache file degrades cleanly to a miss.
            bucket = cache_dir / ctx2.context_key[:16]
            (bucket / "test_sample.json").write_text("{corrupt", encoding="utf-8")
            ensure("test_sample" not in test_cache.lookup_many(cache_dir, ctx2, ["test_sample"]), "corrupt hit")
        finally:
            os.chdir(saved_cwd)


def _runner_cache_lifecycle() -> None:
    files = {
        ".gitignore": "/out/\n",
        "tools/run.py": "# run\n",
        "tools/pyproject.toml": "[project]\nname='hf'\n",
        "tools/uv.lock": "version = 1\n",
        "tools/tests/__init__.py": "",
        "tools/tests/harness.py": "# harness\n",
        "tools/toolchain/__init__.py": "",
        "tools/tests/test_alpha.py": "# alpha\n",
        "tools/tests/test_beta.py": "# beta\n",
    }
    saved_cwd = Path.cwd()
    with tempfile.TemporaryDirectory(prefix="holdfast-runner-cache-") as tmp:
        tmp_dir = Path(tmp).resolve()
        repo = tmp_dir / "repo"
        repo.mkdir()
        cache_dir = tmp_dir / "verdict-cache"
        _init_fixture_repo(repo, files)
        calls: list[str] = []
        should_fail = False

        def fake_load(name: str, *_args: object) -> list[Case]:
            def run_case() -> None:
                calls.append(name)
                if should_fail and name == "test_beta":
                    raise AssertionError("boom")

            return [Case(f"{name}-case", run_case)]

        try:
            os.chdir(repo)
            with (
                patch.object(runner, "TESTS", repo / "tools/tests"),
                patch.object(runner, "_module_names", return_value=["test_alpha", "test_beta"]),
                patch.object(runner, "_lanes", return_value=_LANES),
                patch.object(runner, "_load", side_effect=fake_load),
                patch.object(test_cache, "cache_root", return_value=cache_dir),
                patch.object(runner, "ProcessPoolExecutor") as pool,
            ):
                pool.return_value.__enter__.return_value.map.side_effect = map
                first = runner.run(baseline_root=repo, use_cache=True)
                ensure(first.findings == 0 and sorted(calls) == ["test_alpha", "test_beta"], f"cold failed: {first.out}")

                calls.clear()
                pool.reset_mock()
                second = runner.run(baseline_root=repo, use_cache=True)
                ensure(
                    second.findings == 0 and not pool.called and not calls,
                    f"warm hit unexpectedly ran pool: calls={calls!r}, out={second.out!r}",
                )
                ensure(
                    any("2 case(s) cached across 2 module(s)" in line for line in second.out),
                    f"missing cached summary: {second.out!r}",
                )

                calls.clear()
                pool.reset_mock()
                no_cache = runner.run(baseline_root=repo, use_cache=False)
                ensure(
                    no_cache.findings == 0 and pool.called and sorted(calls) == ["test_alpha", "test_beta"],
                    f"--no-cache did not force fresh run: {calls!r}",
                )

                (repo / "tools/tests/test_beta.py").write_text("# beta v2\n", encoding="utf-8")
                calls.clear()
                should_fail = True
                failed = runner.run(baseline_root=repo, use_cache=True)
                ensure(failed.findings == 1 and calls == ["test_beta"], f"edited failure wrong: {calls!r}")

                should_fail = False
                calls.clear()
                recovered = runner.run(baseline_root=repo, use_cache=True)
                ensure(
                    recovered.findings == 0 and calls == ["test_beta"],
                    f"failed module was cached or alpha was not cached: {calls!r}",
                )
        finally:
            os.chdir(saved_cwd)


def cases() -> list[Case]:
    return [
        Case("persistent digest cache round-trips racily-clean files and fires read observer",
             _persistent_digest_cache_and_observer),
        Case("provenance recorder tracks lazy imports, files, dirs, and refuses opaque operations",
             _provenance_tracking_and_refusals),
        Case("verdict cache invalidates across code, fixtures, dirs, untracked files, and git HEAD",
             _invalidation_across_all_dependency_surfaces),
        Case("test runner reuses cached module verdicts, bypasses on --no-cache, and skips failing saves",
             _runner_cache_lifecycle),
    ]
