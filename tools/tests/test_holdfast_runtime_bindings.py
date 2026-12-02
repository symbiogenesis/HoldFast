# SPDX-License-Identifier: Apache-2.0
"""Working-directory independence and external identity controls for Rocq receipts."""

import hashlib
import os
import tempfile
from collections.abc import Generator, Iterator
from contextlib import contextmanager
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import elaboration_check as replay
from toolchain.hashing import installed_library_hashes


def _directory_identity() -> None:
    header = "Installed / Logical Path / Physical path:\n"
    first = header + "i Corelib /runtime/theories\ni Extra /runtime/plugin\n  <> /qualification-a\n"
    second = header + "i Corelib /runtime/theories\ni Extra /runtime/plugin\n  <> /qualification-b\n"
    before = replay._load_path_identity(first, Path("/qualification-a"))
    after = replay._load_path_identity(second, Path("/qualification-b"))
    ensure(before == after, "qualification directory changed the installed runtime identity")
    ensure(before[0] == {Path("/runtime/theories").resolve(), Path("/runtime/plugin").resolve()},
           "qualification cwd entered the installed runtime inventory")
    ensure(before[1] == header + "i Corelib /runtime/theories\ni Extra /runtime/plugin\n  <> <qualification-directory>\n",
           "normalization changed an external path, logical name or installation marker")
    for changed in (first.replace("Extra", "Other"), first.replace("/runtime/plugin", "/other/plugin"),
                    first.replace("i Extra", "  Extra"), first.replace("  <>", "  Local"),
                    first.replace("/qualification-a", "/qualification-a/nested")):
        ensure(replay._load_path_identity(changed, Path("/qualification-a")) != before,
               "external or logical load-path change was hidden by cwd normalization")
    for malformed in ("", "unsupported\n", header + "  relative /\n", header + "  Extra relative\n"):
        with raises(ValueError, msg="unsupported load-path listing acquired an identity"):
            replay._load_path_identity(malformed, Path("/qualification-a"))


def _installed_libraries() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        nested = root / "theories"
        nested.mkdir()
        unit = nested / "Nat.vo"
        alias = root / "Alias.vo"
        alias.symlink_to(unit)
        roots = {root, nested}
        for content in (b"old", b"new"):
            unit.write_bytes(content)
            entries = installed_library_hashes(roots, "test library")
            expected = hashlib.sha256(content).hexdigest()
            ensure(list(entries.items()) == [(str(alias), expected), (str(unit), expected)],
                   "library inventory lost a file alias, its order or its current bytes")
        (root / "elsewhere").symlink_to(nested, target_is_directory=True)
        with raises(ValueError, msg="a directory alias entered the proof inventory"):
            installed_library_hashes(roots, "test library")


def _replace_listed_entry(*, directory: bool) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        root = base / "library"
        root.mkdir()
        member = root / "member"
        if directory:
            member.mkdir()
        else:
            member.write_bytes(b"original")
        external = base / "external"
        external.mkdir()
        (external / "other.vo").write_bytes(b"external")
        scandir = os.scandir

        @contextmanager
        def replace_after_listing(path: str | Path) -> Generator[Iterator[os.DirEntry[str]]]:
            with scandir(path) as entries:
                yield entries
            if Path(path) == root and not member.is_symlink():
                member.rename(base / "original")
                member.symlink_to(external, target_is_directory=True)

        with patch.object(os, "scandir", replace_after_listing), raises(ValueError) as failure:
            installed_library_hashes({root}, "test library")
        ensure(str(failure.exception) == "test library has a directory alias",
               "a listed library entry replaced by a directory alias escaped the alias check")


def _library_alias_replacements() -> None:
    _replace_listed_entry(directory=True)
    _replace_listed_entry(directory=False)


def cases() -> list[Case]:
    return [Case("qualification cwd normalization preserves external load-path identity", _directory_identity),
            Case("installed proof library inventory binds current files and aliases", _installed_libraries, lane="guest"),
            Case("installed library refuses entries replaced by directory aliases", _library_alias_replacements, lane="guest")]
