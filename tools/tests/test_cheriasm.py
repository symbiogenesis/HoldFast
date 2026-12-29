# SPDX-License-Identifier: Apache-2.0
"""Exercise the shared assembler in an isolated offline starter directory."""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import checks, release_closure

_PROBE = r"""
import sys
sys.path.insert(0, "tools")
from toolchain import compiler_diff
refusals, elf, _, _ = compiler_diff.assemble_bytes(".text\nmain: ret\n", "starter")
if refusals or not elf.startswith(b"\x7fELF"):
    raise ValueError(f"starter did not assemble main: {refusals}")
"""


def _starter() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-cheriasm-") as folder:
        root = Path(folder)
        starter = frozenset(release_closure._starter_paths(TOOLS.parent))
        for name in starter:
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(TOOLS.parent / name, target)
        ensure(not checks.snapshot_findings(root, starter, "CheriAsm"), "clean starter rejected")
        subprocess.run([sys.executable, "-I", "-B", "-c", _PROBE], cwd=root, check=True, timeout=30)
        for missing in ("tools/cheriasm-pin.json", "tools/cheriasm/image.py", "tools/cheriasm/py.typed"):
            ensure(bool(checks.snapshot_findings(root, starter - {missing}, "CheriAsm")),
                   f"untracked {missing} accepted")
        for name in ("tools/cheriasm/image.py", "tools/cheriasm/py.typed"):
            (root / name).write_bytes(b"# local edit\n")
            ensure(bool(checks.snapshot_findings(root, starter, "CheriAsm")), f"changed {name} accepted")
            with raises(ValueError, msg=f"starter selected unpinned {name}"):
                release_closure._starter_paths(root)
            shutil.copyfile(TOOLS.parent / name, root / name)


def cases() -> list[Case]:
    return [Case("CheriAsm source pin, index and offline starter", _starter)]
