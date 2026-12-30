# SPDX-License-Identifier: Apache-2.0
"""Soundness and invalidation tests for persistent digest caching and per-module test verdict caching."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import env, hashing, test_cache, test_selection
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
            written = repo / "fixtures" / "written.txt"
            written.write_text("mutated\n", encoding="utf-8")
            hashing.notify_path_read(written)
        ensure(
            write_holder.provenance is not None and "fixtures/written.txt" in write_holder.provenance.repo_files and any(
                r.startswith("repo-write:") for r in write_holder.provenance.uncacheable_reasons
            ),
            f"hashed read and uncacheable write were not both recorded: {write_holder.provenance!r}",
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

        with (
            test_cache.record_module_provenance(repo) as temp_py_ok,
            tempfile.TemporaryDirectory(prefix="holdfast-temp-py-") as py_tmp,
        ):
            temp_script = Path(py_tmp) / "helper.py"
            temp_script.write_text("import sys\nassert sys.argv[1] == 'ok'\n", encoding="utf-8")
            subprocess.run([sys.executable, str(temp_script), "ok"], cwd=py_tmp, check=True)
        ensure(
            temp_py_ok.provenance is not None and not temp_py_ok.provenance.uncacheable_reasons,
            f"temp python script was marked uncacheable: {temp_py_ok.provenance!r}",
        )

        with (
            test_cache.record_module_provenance(repo) as temp_py_repo_cwd,
            tempfile.TemporaryDirectory(prefix="holdfast-temp-py-") as py_tmp,
        ):
            temp_script = Path(py_tmp) / "helper.py"
            temp_script.write_text("pass\n", encoding="utf-8")
            subprocess.run([sys.executable, str(temp_script)], cwd=repo, check=True)
        ensure(
            temp_py_repo_cwd.provenance is not None
            and "child-python-in-repo" in temp_py_repo_cwd.provenance.uncacheable_reasons,
            f"temp python script with repo cwd was not refused: {temp_py_repo_cwd.provenance!r}",
        )

        with (
            test_cache.record_module_provenance(repo) as temp_py_repo_arg,
            tempfile.TemporaryDirectory(prefix="holdfast-temp-py-") as py_tmp,
        ):
            temp_script = Path(py_tmp) / "helper.py"
            temp_script.write_text("pass\n", encoding="utf-8")
            subprocess.run([sys.executable, str(temp_script), str(data_file)], cwd=py_tmp, check=True)
        ensure(
            temp_py_repo_arg.provenance is not None
            and "child-python-reads-repo" in temp_py_repo_arg.provenance.uncacheable_reasons,
            f"temp python script reading repo path was not refused: {temp_py_repo_arg.provenance!r}",
        )


def _batched_dependency_probes() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-dependencies-") as tmp:
        root = Path(tmp)
        stable, flaky, missing = (root / name for name in ("stable", "flaky", "missing"))
        stable.write_bytes(b"stable")
        flaky.write_bytes(b"flaky")
        paths = [stable, missing, root, stable, flaky]
        expected = {stable: hashing.sha256_bytes(b"stable"), flaky: hashing.sha256_bytes(b"flaky"),
                    missing: "MISSING", root: "MISSING"}
        if sys.platform != "win32":
            link = root / "link"
            link.symlink_to(stable)
            paths.append(link)
            expected[link] = "MISSING"
        reads: list[Path] = []

        def read(path: Path) -> str:
            reads.append(path)
            if path == flaky and reads.count(path) == 1:
                raise OSError("transient read failure")
            return hashing.file_sha256(path)

        with patch.object(test_cache, "file_sha256", read):
            ensure(test_cache._hash_paths_with_missing(paths) == expected, "wrong dependency digests")
        ensure(reads.count(stable) == 1 and reads.count(flaky) == 2 and len(reads) == 3,
               f"unexpected file probes: {reads}")
        reads.clear()
        sources = test_selection.Sources("shared", {stable: expected[stable]})
        with patch.object(test_cache, "file_sha256", read):
            ensure(test_cache._hash_paths_with_missing(paths, sources) == expected and stable not in reads,
                   "verdict lookup reread an input from the same source inventory")


def _subprocess_classifier_and_rocq_sources() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-cls-") as tmp:
        tmp_dir = Path(tmp).resolve()
        repo = tmp_dir / "repo"
        tools_dir = tmp_dir / "tools-bin"
        ext_work = tmp_dir / "work"
        repo.mkdir()
        tools_dir.mkdir()
        ext_work.mkdir()
        (repo / "tools" / "rocq").mkdir(parents=True)
        (repo / "tools" / "opam").mkdir(parents=True)
        (repo / "tools" / "rocq" / "sample.v").write_text("Definition x := 0.\n", encoding="utf-8", newline="\n")
        (repo / "tools" / "opam" / "rocq.lock").write_text("lock\n", encoding="utf-8", newline="\n")
        _init_fixture_repo(repo, {
            ".gitignore": "/out/\n",
            "tools/run.py": "# run\n",
            "tools/pyproject.toml": "[project]\nname='hf'\n",
            "tools/uv.lock": "version = 1\n",
            "tools/tests/__init__.py": "",
            "tools/tests/harness.py": "# harness\n",
            "tools/toolchain/__init__.py": "",
            "tools/tests/test_rocq_user.py": "# uses rocq sources\n",
            "tools/opam/rocq.lock": "lock\n",
            "tools/rocq/sample.v": "Definition x := 0.\n",
        })

        def classify(
            exe_path: Path,
            argv: tuple[str, ...],
            cwd_path: Path,
            *,
            temp_prefixes: tuple[Path, ...] = (),
        ) -> tuple[set[str], set[str], dict[str, bool], set[str]]:
            runtime_imports: set[str] = set()
            repo_files: set[str] = set()
            repo_dirs: set[str] = set()
            tool_executables: set[str] = set()
            uncacheable: set[str] = set()
            flags: dict[str, bool] = {
                "uses_rocq_lib": False,
                "uses_rocq_sources": False,
                "uses_parser_sources": False,
                "uses_docs_web": False,
                "uses_editor_assets": False,
                "uses_rustc": False,
                "uses_git_index": False,
                "uses_repo_git_head": False,
            }
            test_cache._classify_subprocess(
                str(exe_path),
                argv,
                str(cwd_path),
                repo_root=repo,
                start_cwd=repo,
                temp_prefixes=temp_prefixes,
                runtime_imports=runtime_imports,
                repo_files=repo_files,
                repo_dirs=repo_dirs,
                tool_executables=tool_executables,
                uncacheable=uncacheable,
                flags=flags,
            )
            return runtime_imports, tool_executables, flags, uncacheable

        git_bin = tools_dir / "git"
        git_bin.write_text("", encoding="utf-8")
        _, seen, flags, reasons = classify(git_bin, (str(git_bin), "--exec-path"), repo)
        ensure(str(git_bin) in seen and not reasons and not any(flags.values()),
               "Git launcher discovery must depend only on the executable")
        _, _, _, reasons = classify(git_bin, (str(git_bin), "--exec-path=other", "add", "file"), repo)
        ensure("git:add" in reasons, "Git launcher discovery hid a checkout write")

        def git_in_fixture(*args: str) -> tuple[dict[str, bool], set[str]]:
            _, seen, flags, reasons = classify(
                git_bin, (str(git_bin), "-C", str(ext_work), *args), repo, temp_prefixes=(ext_work,),
            )
            ensure(str(git_bin) in seen, "fixture Git identity was lost")
            return flags, reasons

        for args in (("add", "--", "README.md"), ("merge-base", "--is-ancestor", "HEAD", "main"),
                     ("-C", "worker", "rev-parse", "HEAD")):
            flags, reasons = git_in_fixture(*args)
            ensure(not reasons and not any(flags.values()), f"fixture depended on the checkout: {args!r} {reasons!r}")
        for args in (("add", str(repo / "file")), ("add", "../repo/file"),
                     ("-C", "worker", "-C../../repo", "add", "file"),
                     ("--work-tree=../repo", "add", "file")):
            _, reasons = git_in_fixture(*args)
            ensure("git:add" in reasons, f"Git write to the checkout escaped detection: {args!r}")
        _, reasons = git_in_fixture("worktree", "add", str(repo))
        ensure("git:worktree" in reasons, "checkout worktree mutation was treated as a listing")
        _, reasons = git_in_fixture("-C", str(tools_dir), "commit", "-m", "external")
        ensure("git:external-checkout" in reasons, "non-temporary Git target was treated as a fixture")
        _, reasons = git_in_fixture("--git-dir")
        ensure("git:unresolved-target" in reasons, "missing Git directory was ignored")
        flags, _ = git_in_fixture("-C", "../repo", "worktree", "list")
        ensure(flags["uses_repo_git_head"], "worktree listing lost the checkout dependency")
        flags, _ = git_in_fixture("-C../repo", "ls-files", "--stage")
        ensure(flags["uses_git_index"], "relative -C lost the checkout index dependency")
        flags, _ = git_in_fixture("-C", "../repo", "rev-parse", "HEAD")
        ensure(flags["uses_repo_git_head"], "relative -C lost the checkout HEAD dependency")

        for tool_name, flag_key in (
            ("ocamlc.opt", "uses_parser_sources"),
            ("oxlint-aarch64-pc-windows-msvc", None),
        ):
            tool_bin = tools_dir / tool_name
            tool_bin.write_text("", encoding="utf-8")
            _, tools_seen, flags, reasons = classify(tool_bin, (str(tool_bin), "--version"), ext_work)
            ensure(not reasons and str(tool_bin) in tools_seen, f"{tool_name} rejected: {reasons!r}")
            if flag_key is not None:
                ensure(flags[flag_key], f"{tool_name} did not set {flag_key}")

        loader = tools_dir / "ld-linux-aarch64.so.1"
        loader.write_bytes(b"loader")
        native = ext_work / "holdfast-parser"
        native.write_bytes(b"native")
        with patch.dict(os.environ, {"LD_LIBRARY_PATH": ""}):
            _, seen, flags, reasons = classify(loader, (str(loader), "--list", str(native)), ext_work)
        ensure(not reasons and flags["uses_parser_sources"]
               and {str(loader), str(native), "/etc/ld.so.cache", "/etc/ld.so.preload"} <= seen,
               f"native parser lookup lost runtime inputs: {seen!r}")
        _, _, _, reasons = classify(loader, (str(loader), "--list", str(ext_work / "other")), ext_work)
        ensure(bool(reasons), "native parser lookup accepted an unrelated loader command")

        rocqchk_bin = tools_dir / "rocqchk"
        rocqchk_bin.write_text("", encoding="utf-8")
        _, _, rocq_flags, rocq_reasons = classify(rocqchk_bin, (str(rocqchk_bin), "--print-version"), repo)
        ensure(not rocq_reasons and rocq_flags["uses_rocq_lib"], f"rocqchk --print-version failed: {rocq_reasons!r}")

        py_exe = Path(sys.executable).resolve()
        tools_str = str(repo / "tools")
        compiler_script = (
            f"import sys; sys.path.insert(0, {tools_str!r}); "
            "from toolchain.compiler_worker import serve_batch; raise SystemExit(serve_batch())"
        )
        compiler_imports, _, _, compiler_reasons = classify(py_exe, (str(py_exe), "-I", "-c", compiler_script), repo)
        ensure(
            not compiler_reasons and {"toolchain.compiler_worker", "toolchain.authoring_preview"} <= compiler_imports,
            f"compiler_worker script classification failed: imports={compiler_imports!r} reasons={compiler_reasons!r}",
        )

        pg_script = (
            f"import sys; sys.path.insert(0, {tools_str!r}); from pathlib import Path; "
            "from toolchain.playground_worker import serve_batch; "
            "raise SystemExit(serve_batch(mathematical_parser=Path('/tmp/p'), parser_sha256='abc'))"
        )
        pg_imports, _, pg_flags, pg_reasons = classify(py_exe, (str(py_exe), "-I", "-c", pg_script), repo)
        ensure(
            not pg_reasons
            and "toolchain.playground_worker" in pg_imports
            and pg_flags["uses_parser_sources"]
            and pg_flags["uses_rocq_lib"]
            and pg_flags["uses_rocq_sources"],
            f"playground_worker script classification failed: imports={pg_imports!r} flags={pg_flags!r} reasons={pg_reasons!r}",
        )

        for bad_script in (
            "import os; print(1)",
            f"{pg_script[:-2]}; os.system('echo oops'))",
        ):
            _, _, _, bad_reasons = classify(py_exe, (str(py_exe), "-I", "-c", bad_script), repo)
            ensure("child-python-in-repo" in bad_reasons, f"unsafe -I -c script was not rejected: {bad_script!r}")

        # uses_rocq_sources invalidates cached entries when a tracked tools/rocq/*.v file changes.
        cache_dir = tmp_dir / "verdict-cache"
        saved_cwd = Path.cwd()
        try:
            os.chdir(repo)
            ctx = test_cache.capture_context(test_selection.observe(repo), _LANES, slow=False, require_toolchain=False)
            if ctx is None:
                raise AssertionError("failed to capture rocq-sources fixture context")
            rocq_prov = test_cache.ModuleProvenance(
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
                uses_repo_git_head=False,
                uncacheable_reasons=(),
                uses_rocq_sources=True,
            )
            test_cache.store_many(cache_dir, ctx, {"test_rocq_user": (1, 0, 0, 0.5, rocq_prov)})
            ensure(
                "test_rocq_user" in test_cache.lookup_many(cache_dir, ctx, ["test_rocq_user"]),
                "rocq_sources entry failed initial cache lookup",
            )
            v_file = repo / "tools" / "rocq" / "sample.v"
            v_file.write_text("Definition x := 1.\n", encoding="utf-8", newline="\n")
            ensure(
                "test_rocq_user" not in test_cache.lookup_many(cache_dir, ctx, ["test_rocq_user"]),
                "editing tools/rocq/*.v did not invalidate uses_rocq_sources entry",
            )
        finally:
            os.chdir(saved_cwd)


def _check_verdict_binding(
    cache_dir: Path,
    ctx: test_cache.ContextSnapshot,
    provenance: test_cache.ModuleProvenance,
) -> None:
    bucket = cache_dir / ctx.context_key[:16]
    path = bucket / "test_sample.json"
    original = json.loads(path.read_bytes())
    digest = original["entries"][0]["entry_digest"]
    test_cache.store_many(cache_dir, ctx, {"test_sample": (3, 1, 0, 2.5, provenance)})
    saved = path.read_bytes()
    payload = json.loads(saved)
    entry, = payload["entries"]
    ensure(len(digest) == 64 and entry["entry_digest"] == digest and entry["worker_seconds"] == 2.5,
           "a new timing should replace the scheduling hint for the same verdict")

    with patch.object(test_cache, "_hash_paths_with_missing", side_effect=AssertionError("unverified dependencies")):
        ensure(not test_cache.lookup_many(cache_dir, ctx, ["test_sample"], required={"test_sample": "0" * 64}),
               "a different passing verdict stood in for the one recorded in the baseline")
        for field, value in (
            ("entry_digest", digest[:16]),
            ("entry_digest", "0" * 64),
            ("repo_files", {}),
            ("cases", 4),
            ("skipped_slow", 0),
            ("skipped_lane", 1),
            ("worker_seconds", -1),
            ("git_index_digest", float("nan")),
        ):
            payload["entries"] = [{**entry, field: value}]
            path.write_text(json.dumps(payload), encoding="utf-8")
            ensure(not test_cache.lookup_many(cache_dir, ctx, ["test_sample"]), f"accepted corrupt {field}")

        (bucket / "test_other.json").write_bytes(saved)
        ensure(not test_cache.lookup_many(cache_dir, ctx, ["test_other"]), "accepted another module's verdict")
        path.write_bytes(saved)
        last = "1" if ctx.context_key.endswith("0") else "0"
        other = replace(ctx, context_key=ctx.context_key[:-1] + last)
        ensure(not test_cache.lookup_many(cache_dir, other, ["test_sample"]), "accepted a context prefix match")
        payload = json.loads(saved)
        path.write_text(json.dumps({**payload, "context_key": other.context_key}), encoding="utf-8")
        ensure(not test_cache.lookup_many(cache_dir, other, ["test_sample"]), "accepted a relabeled context")
        path.write_text(json.dumps({**payload, "format": "holdfast-test-verdict-cache-v1"}), encoding="utf-8")
        ensure(not test_cache.lookup_many(cache_dir, ctx, ["test_sample"]), "accepted a legacy cache file")
    path.write_bytes(saved)


def _invalidation_across_all_dependency_surfaces() -> None:
    files = {
        ".gitignore": "/out/\n",
        "tools/run.py": "# run\n",
        "tools/pyproject.toml": "[project]\nname='hf'\n",
        "tools/uv.lock": "version = 1\n",
        "tools/tests/__init__.py": "",
        "tools/tests/harness.py": "# harness\n",
        "tools/toolchain/__init__.py": "",
        "tools/toolchain/helper_top.py": (
            "from toolchain.nested.child import VALUE\nfrom toolchain.fanout_api import manager\nfrom cheriasm import asm\n"
            "from toolchain import markguard_pin\n"
        ),
        "tools/toolchain/fanout_api.py": "import gitfanout_bootstrap\nfrom gitfanout import manager\n",
        "tools/gitfanout-pin.json": "{}\n",
        "tools/gitfanout_bootstrap.py": "# bootstrap\n",
        "tools/cheriasm-pin.json": (TOOLS / "cheriasm-pin.json").read_text(encoding="utf-8"),
        "tools/toolchain/markguard_pin.py": "DEPTH = 1\n",
        "tools/markguard.json": "{}\n",
        "licensing.toml": "version = 1\n",
        "REUSE.toml": "version = 1\n",
        "COPYRIGHT.md": "Terms\n",
        "tools/generated/dialect-table.json": "{}\n",
        "tools/toolchain/nested/__init__.py": "from toolchain import helper_top\n",
        "tools/toolchain/nested/child.py": "from .values import VALUE\n",
        "tools/toolchain/nested/values.py": "VALUE = 1\n",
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
        files[".gitignore"] += "/tools/cheriasm/\n"
        _init_fixture_repo(repo, files)
        shutil.copytree(TOOLS / "cheriasm", repo / "tools/cheriasm", ignore=shutil.ignore_patterns("__pycache__"))
        try:
            os.chdir(repo)
            ctx = test_cache.capture_context(test_selection.observe(repo), _LANES, slow=False, require_toolchain=False)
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
            _check_verdict_binding(cache_dir, ctx, sample_prov)

            with patch.object(env, "DEFAULT_CCOMP_CANDIDATES", (tmp_dir / "absent", ext_file)):
                changed = test_cache.capture_context(test_selection.observe(repo), _LANES, slow=False, require_toolchain=False)
            ensure(changed is not None and changed.context_key != ctx.context_key,
                   "a different fallback compiler reused the verdict context")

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
                ("transitive import", repo / "tools/toolchain/nested/child.py", "VALUE = 99\n",
                 files["tools/toolchain/nested/child.py"]),
                ("package initializer", repo / "tools/toolchain/nested/__init__.py", "# changed\n",
                 files["tools/toolchain/nested/__init__.py"]),
                ("relative package import", repo / "tools/toolchain/nested/values.py", "VALUE = 2\n",
                 files["tools/toolchain/nested/values.py"]),
                ("fanout pin", repo / "tools/gitfanout-pin.json", "null\n", files["tools/gitfanout-pin.json"]),
                ("fanout bootstrap", repo / "tools/gitfanout_bootstrap.py", "# edit\n",
                 files["tools/gitfanout_bootstrap.py"]),
                ("assembler", repo / "tools/cheriasm/asm.py", "BITS = 64\n",
                 (TOOLS / "cheriasm/asm.py").read_text(encoding="utf-8")),
                ("typing marker", repo / "tools/cheriasm/py.typed", "partial\n",
                 (TOOLS / "cheriasm/py.typed").read_text(encoding="utf-8")),
                ("assembler pin", repo / "tools/cheriasm-pin.json", "null\n", files["tools/cheriasm-pin.json"]),
                ("mark loader", repo / "tools/toolchain/markguard_pin.py", "DEPTH = 5\n",
                 files["tools/toolchain/markguard_pin.py"]),
                ("mark pin", repo / "tools/markguard.json", "null\n", files["tools/markguard.json"]),
                ("mark policy", repo / "licensing.toml", "version = 2\n", files["licensing.toml"]),
                ("annotations", repo / "REUSE.toml", "version = 2\n", files["REUSE.toml"]),
                ("encoding table", repo / "tools/generated/dialect-table.json", "null\n",
                 files["tools/generated/dialect-table.json"]),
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
                test_cache.capture_context(test_selection.observe(repo), _LANES, slow=False, require_toolchain=False) is None,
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
            ctx2 = test_cache.capture_context(test_selection.observe(repo), _LANES, slow=False, require_toolchain=False)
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
        **dict.fromkeys(test_selection.FANOUT_DATA, "{}\n"),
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
                with patch.object(test_selection, "_runtime_files", wraps=test_selection._runtime_files) as runtime:
                    first = runner.run(baseline_root=repo, use_cache=True)
                ensure(runtime.call_count == 3, "expected one initial inventory and fresh verdict and baseline checks")
                ensure(first.findings == 0 and sorted(calls) == ["test_alpha", "test_beta"], f"cold failed: {first.lines}")

                calls.clear()
                pool.reset_mock()
                second = runner.run(baseline_root=repo, use_cache=True)
                ensure(
                    second.findings == 0 and not pool.called and not calls,
                    f"warm hit unexpectedly ran pool: calls={calls!r}, out={second.lines!r}",
                )
                ensure(
                    any("2 case(s) cached across 2 module(s)" in line for line in second.lines),
                    f"missing cached summary: {second.lines!r}",
                )

                calls.clear()
                pool.reset_mock()
                baseline = test_selection.baseline_path(repo, slow=False, require_toolchain=False)
                saved = baseline.read_bytes()
                preview = runner.run(baseline_root=repo, affected=True, preview=True)
                ensure(sum(line.startswith("skip ") for line in preview.lines) == 2 and not pool.called,
                       f"warm verdicts did not contribute to selection: {preview.lines}")
                changed = repo / "tools/tests/test_beta.py"
                original = changed.read_bytes()
                changed.write_text("# beta changed", encoding="utf-8")
                selected = runner.run(baseline_root=repo, affected=True)
                ensure(not selected.findings and calls == ["test_beta"] and baseline.read_bytes() == saved,
                       f"expected only the changed module to run fresh: {selected.lines}")
                changed.write_bytes(original)
                calls.clear()
                pool.reset_mock()
                with patch.object(test_cache, "cache_root", side_effect=AssertionError("verdict cache accessed")):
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
                before = baseline.read_bytes()
                blocked = tmp_dir / "blocked"
                blocked.write_bytes(b"not a directory")
                with patch.object(test_cache, "cache_root", return_value=blocked):
                    uncached = runner.run(baseline_root=repo, use_cache=True)
                ensure(uncached.findings == 0 and baseline.read_bytes() == before
                       and any("affected-test baseline not saved" in line for line in uncached.lines),
                       f"unwritable cache corrupted a pass or its baseline: {uncached.lines}")
                calls.clear()
                # Even an untracked module appearing after the verdict check must prevent baseline publication.
                shadow = repo / "tools/tests/timings.py"
                recovered = runner.run(baseline_root=repo, use_cache=True, record=shadow)
                ensure(
                    recovered.findings == 0 and calls == ["test_beta"],
                    f"failed module was cached or alpha was not cached: {calls!r}",
                )
                ensure(shadow.exists() and any("affected-test baseline not saved" in line for line in recovered.lines),
                       "baseline reused stale observations after timing publication")
        finally:
            os.chdir(saved_cwd)


def cases() -> list[Case]:
    return [
        Case("persistent digest cache round-trips racily-clean files and fires read observer",
             _persistent_digest_cache_and_observer),
        Case("provenance recorder tracks lazy imports, files, dirs, and refuses opaque operations",
             _provenance_tracking_and_refusals),
        Case("dependency probes deduplicate reads and retry only transient errors", _batched_dependency_probes),
        Case("verdict cache invalidates across code, fixtures, dirs, untracked files, and git HEAD",
             _invalidation_across_all_dependency_surfaces),
        Case("test runner reuses cached module verdicts, bypasses on --no-cache, and skips failing saves",
             _runner_cache_lifecycle),
        Case("subprocess classifier handles native, rocq, temp-script, and worker patterns soundly",
             _subprocess_classifier_and_rocq_sources),
    ]
