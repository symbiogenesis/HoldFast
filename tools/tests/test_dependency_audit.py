# SPDX-License-Identifier: Apache-2.0
"""Dependency audits retain exact coverage and publish only validated upgrades."""

import os
import shutil
from contextlib import nullcontext
from datetime import UTC, datetime
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises, temporary_directory
from toolchain import commands, dependency_audit, dependency_ci, dependency_python, env
from toolchain.cli import dependencies
from toolchain.dependency_audit import Finding

INDEPENDENT_CASES = True


def _osv_coverage() -> None:
    versions = [("a", "1"), ("b", "2")]
    with patch.object(dependency_audit, "get_json", return_value={"results": [
        {}, {"vulns": [{"id": "two"}, {"id": "one"}, {"id": "one"}]},
    ]}):
        ensure(dependency_audit.osv("npm", versions) == {versions[0]: (), versions[1]: ("one", "two")},
               "an advisory was lost, duplicated or attached to the wrong pin")
    for result in ({"results": [{}]}, {"results": [{}, {"next_page_token": "more"}]}):
        with patch.object(dependency_audit, "get_json", return_value=result), raises(ValueError):
            dependency_audit.osv("npm", versions)


def _wheel_cooldown() -> None:
    cutoff = datetime(2026, 12, 1, tzinfo=UTC)
    wheel: dict[str, object] = {
        "packagetype": "bdist_wheel",
        "upload_time_iso_8601": "2026-12-01T01:00:00+01:00",
    }
    ensure(dependency_python._eligible_wheel(wheel, cutoff), "a wheel at the cutoff was rejected")
    for change in ({"yanked": True}, {"packagetype": "sdist"},
                   {"upload_time_iso_8601": "2026-12-01T00:00:00.001Z"}):
        ensure(not dependency_python._eligible_wheel({**wheel, **change}, cutoff),
               "an ineligible wheel was accepted")
    with raises(ValueError):
        dependency_python._eligible_wheel({**wheel, "upload_time_iso_8601": "2026-12-01T00:00:00"}, cutoff)


def _action_references() -> None:
    pin = "a" * 40
    text = ("steps:\n  - uses: $/.github/actions/setup-toolchain\n"
            f"  - uses: 'owner/action/subdir@{pin}' # v1.2.3\n")
    actions = dependency_ci._scan(text, ".github/workflows/check.yml")
    ensure(actions == [dependency_ci.Action("owner/action", "subdir", pin, "v1.2.3",
                                            ".github/workflows/check.yml")],
           "local actions or quoted pins were classified incorrectly")
    with patch.object(dependency_ci, "_definition", return_value=""), \
            patch.object(dependency_ci, "_commit", return_value="b" * 40):
        verdict, children = dependency_ci._review_action(Path.cwd(), actions[0], apply=True)
    ensure(verdict.status == "security" and not children, "a moved release tag was accepted")


def _action_npm_locks() -> None:
    action = dependency_ci.Action("owner/action", "subdir", "a" * 40, "v1.0.0", ".github/workflows/check.yml")
    source = dependency_ci._npm_source(action, action.pin)
    packages = {
        "": {"name": "action"},
        "node_modules/@scope/pkg": {"version": "1.0.0", "resolved": "https://registry.npmjs.org/pkg/1"},
        "node_modules/parent/node_modules/alias": {
            "name": "@scope/pkg", "version": "2.0.0-rc.1", "inBundle": True,
        },
        "node_modules/dev-only": {"dev": True, "version": "3.0.0"},
    }
    pins = [("@scope/pkg", "1.0.0"), ("@scope/pkg", "2.0.0-rc.1")]
    definition = "runs:\n  using: 'node24'\n  main: dist/index.js\n  post: 'dist/save.js'\n"
    scripts = [b"./node_modules/parent/node_modules/alias/main.js", b"//# sourceMappingURL=save.js.map",
               b'{"sources":["../node_modules/@scope/pkg/index.js"]}']
    with patch.object(dependency_ci, "_definition", return_value=definition), \
            patch.object(dependency_ci, "get_bytes", side_effect=scripts), \
            patch.object(dependency_ci, "get_json", return_value={"lockfileVersion": 3, "packages": packages}) as lock, \
            patch.object(dependency_ci, "osv", return_value={pins[0]: ("GHSA-fixture",), pins[1]: ()}) as advisory:
        rows = dependency_ci._runtime_findings([action], {"bash"})
        lock.assert_called_once_with(source)
        advisory.assert_called_once_with("npm", pins)
    ensure(any(row.status == "ambient" and row.current == "node24" for row in rows)
           and any(row.status == "ambient" and row.current == "bash" for row in rows)
           and [(row.name, row.current) for row in rows if row.status == "security"] == [pins[0]],
           "the audit missed the runner runtime or associated an advisory with the wrong version")
    ensure(len([row for row in rows if row.category == "ci/bundle" and row.status == "current"]) == 2,
           "missing main or post bundle")
    [finding] = [row for row in rows if row.status == "security"]
    ensure("post path node_modules/@scope/pkg" in finding.detail and "main path" not in finding.detail,
           "source map evidence confused an alias with the top-level version")
    packages["node_modules/unsupported"] = {"version": "3.0.0", "resolved": "git+https://example.invalid/repo.git"}
    with patch.object(dependency_ci, "get_json", return_value={"lockfileVersion": 3, "packages": packages}), \
            raises(ValueError):
        dependency_ci._npm_lock(source)


def _action_bundle_refusals() -> None:
    action = dependency_ci.Action("owner/action", "", "a" * 40, "v1.0.0", ".github/workflows/check.yml")
    pin = ("pkg", "1.0.0")
    paths = {pin: {"node_modules/pkg"}}
    definition = "runs:\r\n  using: node24\r\n  main: dist/index.js\r\n  post: dist/index.js\r\n"
    with patch.object(dependency_ci, "get_bytes", return_value=b"node_modules/other/node_modules/pkg/main.js") as read:
        markers = dependency_ci._bundle_evidence(action, definition, paths, [])
        ensure(markers[pin] == "path unresolved" and read.call_count == 1, "nested dependency assigned to root")
    for bad in ("../x.js", "https://example.invalid/index.js"):
        with raises(ValueError):
            dependency_ci._entry_paths(definition.replace("dist/index.js", bad))
    for body in (b"//# sourceMappingURL=https://example.invalid/file.map", b"//# sourceMappingURL=index.js.map"):
        with (patch.object(dependency_ci, "_definition", return_value=definition),
              patch.object(dependency_ci, "_npm_paths", return_value=paths),
              patch.object(dependency_ci, "get_bytes", return_value=body),
              patch.object(dependency_ci, "osv", return_value={pin: ("GHSA-fixture",)})):
            rows = dependency_ci._runtime_findings([action], set())
            ensure(any(row.status == "error" and row.category == "ci/bundle" for row in rows)
                   and any(row.status == "security" and "unavailable" in row.detail for row in rows),
                   "a bad map hid an advisory or silently skipped bundle review")


def _action_npm_candidate() -> None:
    action = dependency_ci.Action("owner/action", "", "a" * 40, "v1.0.0", ".github/workflows/check.yml")
    definition = "runs:\n  using: 'node24'\n"
    with patch.object(dependency_ci, "_definition", return_value=definition), \
            patch.object(dependency_ci, "_license", return_value=b"unchanged"), \
            patch.object(dependency_ci, "osv", return_value={(action.name, "v1.0.1"): ()}), \
            patch.object(dependency_ci, "_npm_security", side_effect=[set(), {("pkg", "GHSA-fixture")}]), \
            patch.object(dependency_ci, "_update") as update:
        verdict = dependency_ci._new_action(Path.cwd(), action, "v1.0.1", "b" * 40, definition)
        update.assert_not_called()
    ensure("GHSA-fixture" in verdict, "the action candidate introduced an unchecked advisory")


def _workspace_inventory() -> None:
    ensure(commands.BY_NAME["dependencies"].environment == "runtime",
           "the workspace inventory imports the package checker and its locked runtime dependencies")
    with temporary_directory(prefix="holdfast-package-inventory-") as root:
        paths: list[str] = []

        def package(workspace: str, name: str, dependencies: str = "", *, revision: str = "v1") -> None:
            directory = root / workspace / name
            if revision != "v1":
                directory /= revision
            manifest = directory / "holdfast-package.toml"
            manifest.parent.mkdir(parents=True)
            manifest.write_text(f'name = "{name}"\nrevision = "{revision}"\n[dependencies]\n{dependencies}', encoding="utf-8")
            paths.append(manifest.relative_to(root).as_posix())

        package("math", "dispatch")
        package("mutation", "dispatch")
        package("math", "schedule", 'dispatch = "v1"')
        package("other", "schedule", 'dispatch = "v1"')
        package("examples/interfaces", "review", 'freehold = "v1"')
        package("other", "review", 'freehold = "v1"')
        rows = dependencies._workspace_packages(root, paths)
        ensure([row.status for row in rows] == ["current", "error", "manual", "error"],
               "a sibling workspace or unrelated external export satisfied a missing pin")
        package("stdlib", "common")
        package("math", "slices", 'common = "v1"')
        package("other", "slices", 'common = "v1"')
        package("stdlib", "common", revision="v2")
        package("math", "updated", 'common = "v2"')
        (root / "holdfast-workspace.toml").write_text('roots = ["stdlib", "math"]\n', encoding="utf-8")
        rows = dependencies._workspace_packages(root, paths, configured=True)
        ensure([row.status for row in rows[-3:]] == ["current", "error", "current"], "incorrect library visibility")
        package("math", "common")
        with raises(ValueError):
            dependencies._workspace_packages(root, paths, configured=True)
        (root / "stdlib/common/v2/holdfast-package.toml").write_text('name = "common"\nrevision = "v3"\n', encoding="utf-8")
        with raises(ValueError):
            dependencies._workspace_packages(root, paths)


def _cargo_inventory() -> None:
    with temporary_directory(prefix="holdfast-cargo-inventory-") as root:
        files = dependencies._PACKET_FILES
        for name in files:
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(Path(__file__).resolve().parents[2] / name, root / name)
        with patch.object(dependencies, "_git", return_value=b"\0".join(name.encode() for name in files)):
            ensure(dependencies._inventory(root, False)[0].status == "current", "local packet closure was rejected")
            for name, extra in (("Cargo.lock", '[[package]]\nname = "external"\nversion = "1"'),
                                ("validator/Cargo.toml", '[build-dependencies]\nexternal = "1"'),
                                ("client/Cargo.toml", 'external = "1"')):
                path = root / dependencies._PACKET_CARGO / name
                original = path.read_bytes()
                path.write_bytes(original + b"\n" + extra.encode())
                ensure(dependencies._inventory(root, False)[0].status == "error", f"unowned input in {name}")
                path.write_bytes(original)


def _textmate_inventory() -> None:
    with temporary_directory(prefix="holdfast-dependency-inventory-test-") as root:
        path = root / dependencies._TEXTMATE_MANIFEST
        path.parent.mkdir(parents=True)
        with patch.object(dependencies, "_git", return_value=dependencies._TEXTMATE_MANIFEST.encode() + b"\0"):
            path.write_text('{"engines": {"vscode": "^1.90.0"}}', encoding="utf-8")
            ensure(not dependencies._inventory(root, False), "the existing editor engine was counted twice")
            path.write_text('{"optionalDependencies": {"example": "1.0.0"}}', encoding="utf-8")
            rows = dependencies._inventory(root, False)
            ensure(len(rows) == 1 and rows[0].status == "error", "a new npm dependency escaped inventory")


def _github_public_refs() -> None:
    commit, tag = "a" * 40, "b" * 40
    records = (b"# service=git-upload-pack\n", f"{commit} HEAD\0caps\n".encode(),
               f"{tag} refs/tags/v1.0.0\n".encode(), f"{commit} refs/tags/v1.0.0^{{}}\n".encode())
    advertisement = b"".join(f"{len(record) + 4:04x}".encode() + record for record in records)
    with patch.object(dependency_audit, "get_bytes", return_value=advertisement):
        refs = dependency_audit.github_refs("holdfast-audit-fixture/tool")
    ensure((refs["HEAD"], refs["refs/tags/v1.0.0"], refs["refs/tags/v1.0.0^{}"])
           == (commit, tag, commit), "annotated tag lost its peeled commit")
    with patch.object(dependency_audit, "get_bytes", return_value=advertisement[:-2]), raises(ValueError):
        dependency_audit.github_refs("holdfast-audit-fixture/truncated")


def _upgrade_transaction() -> None:
    with temporary_directory(prefix="holdfast-dependency-audit-test-") as temp:
        root = temp.resolve()
        dependencies._git(root, "init", "--quiet")
        (root / ".gitignore").write_text("/out/\n", encoding="utf-8")
        for name in ("good", "bad"):
            (root / name).write_text("1\n", encoding="utf-8")
        dependencies._git(root, "add", "--", ".gitignore", "good", "bad")
        dependencies._git(root, "-c", "user.name=HoldFast audit fixture", "-c", "user.email=fixture@example.invalid",
                          "commit", "--quiet", "-m", "Two independent pins")

        def good(stage: Path, apply: bool) -> list[Finding]:
            ensure(apply, "upgrade did not invoke the application path")
            (stage / "good").write_text("2\n", encoding="utf-8")
            return [Finding("good", "package", "1", "2", "applied", "test")]

        def bad(stage: Path, apply: bool) -> list[Finding]:
            ensure(apply, "upgrade did not invoke the application path")
            (stage / "bad").write_text("2\n", encoding="utf-8")
            return [Finding("bad", "package", "1", "2", "applied", "test")]

        def validate(stage: Path, _log: Path) -> bool:
            before = dependencies._patch(stage)
            with dependencies._validation_checkout(stage) as checkout:
                ensure(not dependencies._git(checkout, "status", "--porcelain"),
                       "dependency validation did not receive a clean snapshot")
                for name in ("good", "bad"):
                    ensure((checkout / name).read_bytes() == (stage / name).read_bytes(),
                           "dependency validation checked a different pin")
                passed = (checkout / "bad").read_text(encoding="utf-8").strip() == "1"
            ensure(dependencies._patch(stage) == before, "validation consumed the staged upgrade")
            return passed

        with patch.object(dependencies, "_validate", side_effect=validate):
            findings = dependencies._upgrade(root, {"good": good, "bad": bad})
        ensure((root / "good").read_text(encoding="utf-8").strip() == "2"
               and (root / "bad").read_text(encoding="utf-8").strip() == "1",
               "validation failed to isolate the incompatible upgrade")
        ensure([(row.category, row.status) for row in findings] == [("good", "applied"), ("bad", "manual"),
                                                                    ("bad", "error")],
               "candidate report claimed an upgrade that was rolled back")
        ensure(dependencies._git(root, "worktree", "list", "--porcelain").count(b"worktree ") == 1,
               "temporary dependency upgrade worktree was left registered")


def _checker_fallback() -> None:
    with temporary_directory(prefix="holdfast-dependency-checker-test-") as root:
        log = root / "validation.log"
        log.write_bytes(b"FAIL ruff: from an earlier attempt\n")
        validations = iter((False, True))

        def validate(_candidate_root: Path, candidate_log: Path) -> bool:
            passed = next(validations)
            with candidate_log.open("ab") as stream:
                stream.write(b"ok gate\n" if passed else b"FAIL ty: changed diagnostics\n")
            return passed

        row = Finding("python", "filelock", "1", "2", "applied", "test")

        def reviewer(_root: Path, _apply: bool) -> list[Finding]:
            return [row]

        with patch.object(dependencies, "_patch", return_value=b"prior"), \
                patch.object(dependencies, "_restore") as restore, \
                patch.object(dependencies, "_stage", return_value=([row], True)) as stage, \
                patch.object(dependencies, "_validate", side_effect=validate):
            findings = dependencies._retry(root, "python", reviewer, log)
        ensure(findings == [row] and stage.call_args_list[1].kwargs["keep"] == frozenset({"ty"}),
               "a failing checker prevented an independent Python upgrade or held an unrelated checker")
        restore.assert_called_once_with(root, b"prior")


def _native_candidate_uses_replayed_switches() -> None:
    with temporary_directory(prefix="holdfast-dependency-opam-test-") as workspace:
        stage = workspace / "checkout"
        stage.mkdir()
        opam_workspace = workspace / dependencies._OPAM_WORKSPACE
        opam_workspace.mkdir()
        log = workspace / "validation.log"
        with (patch.object(dependencies, "_git", side_effect=[b"tools/opam/menhir.lock\0", b"", b""]),
              patch.object(dependencies, "_validation_checkout", return_value=nullcontext(stage)),
              patch.object(dependencies.dependency_python, "validation_uv", return_value=None),
              patch.object(dependencies.subprocess, "run") as run):
            run.return_value.returncode = 0
            ensure(dependencies._validate(stage, log), "the native candidate did not reach ordinary validation")
            environment = run.call_args.kwargs["env"]
        ensure(environment["OPAMROOT"] == str(opam_workspace / "opam")
               and environment["VOS_BUILD_ROOT"] == str(opam_workspace / "build"),
               "ordinary validation lost the replayed switches or proof cache")

        with (patch.object(dependencies, "_git", return_value=b""),
              patch.object(dependencies, "_validation_checkout", return_value=nullcontext(stage)),
              patch.object(dependencies.dependency_python, "validation_uv", return_value=None),
              patch.object(dependencies.subprocess, "run") as run):
            run.return_value.returncode = 0
            ensure(dependencies._validate(stage, log), "the recovered candidate did not validate")
            environment = run.call_args.kwargs["env"]
        ensure(environment.get("OPAMROOT") != str(opam_workspace / "opam"),
               "validation reused candidate tools after rolling back the native lock changes")


def _candidate_target_settings() -> None:
    with temporary_directory() as temp:
        workspace = temp.resolve()
        origin = workspace / "HoldFast/.worktrees/worker/tools/toolchain/env.py"
        target = workspace / "FreeHold/tools/holdfast-target.json"
        target.parent.mkdir(parents=True)
        target.write_bytes(b"{}")
        stage = workspace / "stage/checkout"
        with (patch.object(env, "__file__", str(origin)),
              patch.object(dependencies, "_git", return_value=b""),
              patch.object(dependencies, "_validation_checkout", return_value=nullcontext(stage)),
              patch.object(dependency_python, "validation_uv", return_value=None),
              patch.object(dependencies.subprocess, "run") as run):
            run.return_value.returncode = 0
            for explicit, model, expected in (("", "", str(target)), ("custom.json", "", "custom.json"),
                                              ("", "other/model", "")):
                with patch.dict(os.environ, HOLDFAST_TARGET=explicit, VOS_MODEL=model):
                    ensure(dependencies._validate(stage, workspace / "validation.log"), "candidate did not run")
                    child = run.call_args.kwargs["env"]
                    ensure(child["HOLDFAST_TARGET"] == expected and child["VOS_MODEL"] == model,
                           "detached candidate lost the sibling target or overrode explicit configuration")
                    if expected == str(target):
                        with patch.dict(os.environ, child), raises(ValueError, msg="unreviewed target accepted"):
                            env.freehold_target()


def cases() -> list[Case]:
    return [Case("dependency advisory batches require complete coverage", _osv_coverage),
            Case("Python wheel cooldown requires an explicit UTC offset", _wheel_cooldown),
            Case("dependency action tags resolve to their selected commit", _action_references),
            Case("JavaScript actions audit exact production npm lock versions", _action_npm_locks),
            Case("action evidence distinguishes nested packages and keeps unresolved advisories", _action_bundle_refusals),
            Case("action upgrades reject newly reported production npm advisories", _action_npm_candidate),
            Case("dependency inventory detects new editor package dependencies", _textmate_inventory),
            Case("local package revisions resolve only within their workspace", _workspace_inventory),
            Case("packet Cargo manifests and lock require an all-local closure", _cargo_inventory),
            Case("public GitHub references preserve annotated tag commits", _github_public_refs),
            Case("dependency upgrades keep independent validated changes", _upgrade_transaction),
            Case("candidate validation uses isolated switches for staged opam locks", _native_candidate_uses_replayed_switches),
            Case("candidate validation preserves FreeHold target selection", _candidate_target_settings),
            Case("a failed Python checker pin does not block independent updates", _checker_fallback)]
