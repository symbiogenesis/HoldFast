# SPDX-License-Identifier: Apache-2.0
"""Dependency audits retain exact coverage and publish only validated upgrades."""

import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import dependency_audit, dependency_ci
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
    with tempfile.TemporaryDirectory(prefix="holdfast-dependency-audit-test-") as temp:
        root = Path(temp).resolve()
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
            return (stage / "bad").read_text(encoding="utf-8").strip() == "1"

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
    with tempfile.TemporaryDirectory(prefix="holdfast-dependency-checker-test-") as temp:
        root = Path(temp)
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


def cases() -> list[Case]:
    return [Case("dependency advisory batches require complete coverage", _osv_coverage),
            Case("dependency action tags resolve to their selected commit", _action_references),
            Case("public GitHub references preserve annotated tag commits", _github_public_refs),
            Case("dependency upgrades keep independent validated changes", _upgrade_transaction),
            Case("a failed Python checker pin does not block independent updates", _checker_fallback)]
