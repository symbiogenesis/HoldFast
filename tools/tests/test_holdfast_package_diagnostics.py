# SPDX-License-Identifier: Apache-2.0
"""Check unsaved imported calls against a locked workspace."""

import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure
from toolchain import lookup_feedback as lesson
from toolchain import lsp_workspace, packages
from toolchain.source import SourceSnapshot

ROOT = TOOLS.parent


def _diagnostics() -> None:
    with TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        lesson._stage(ROOT, root)
        workspace, lock = root / "math-packages", root / lesson.LOCK
        packages.lock_package(ROOT, workspace, "settings", "v1", lock)
        caller, search = workspace / lesson.CALLER, workspace / lesson.SEARCH
        edits = lesson._edits(workspace)
        original = caller.read_bytes()
        changed = edits[lesson.CALLER].replace(b"return Search.LowerBound", "return /* 🚀 */ Search.LowerBound".encode())
        document = SourceSnapshot(caller.as_uri(), 2, changed.decode(), 2)
        opened = {document.uri: document}

        def check() -> list[dict[str, object]]:
            return lsp_workspace.diagnostics(workspace, lock, opened, set()).get(document.uri, [])

        finding, = check()
        line = changed.decode().splitlines()[70]
        column = len(line[:line.index("Search")].encode("utf-16-le")) // 2
        ensure(cast("dict[str, object]", finding["range"])["start"] == {"line": 70, "character": column}
               and "Sequences.Search:9:5" in str(finding["message"])
               and search.as_uri() in str(finding["relatedInformation"]), f"wrong diagnostic: {finding}")
        ensure(not lsp_workspace.diagnostics(workspace, lock, opened, {document.uri}), "desynchronized reply")
        opened[lock.as_uri()] = SourceSnapshot(lock.as_uri(), 1, "{}", 3)
        ensure(not check(), "stale lock overlay retained a diagnostic")
        del opened[lock.as_uri()]
        opened[document.uri] = SourceSnapshot(document.uri, 3, original.decode(), 4)
        ensure(not check(), "saved baseline retained the failure")
        opened[search.as_uri()] = SourceSnapshot(search.as_uri(), 1, edits[lesson.SEARCH].decode(), 5)
        post, = check()
        ensure("Unproved postcondition" in str(post["message"]) and "relatedInformation" not in post,
               "provider edit did not invalidate the importing proof")
        shutil.copyfile(caller, search)
        ensure(not check(), "stale provider bytes retained an old diagnostic")


def cases() -> list[Case]:
    return [Case("locked overlay diagnostics and invalidation", _diagnostics, lane="toolchain")]
