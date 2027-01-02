# SPDX-License-Identifier: Apache-2.0
"""Exercise the pure server with the [external protocol probe](../../docs/tooling/lsp-prototype.md#protocol-probe)."""

import json
import platform
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import cast

from toolchain import parser
from toolchain.hashing import read_bounded, sha256_bytes

VERSION = "0.2.1"
_EXECUTABLES = {
    ("win32", "arm64"): "75558062d67ee5b67719363c29053dbc12fe089f63c2a679e53854687932581f",
    ("win32", "amd64"): "ff3ff5679cd416093f4a0d108b9681ed305ab961e41e3464472ec869ea585f1d",
    ("linux", "aarch64"): "050cd6e2f02d544cdd1a433040b54bb73112337a27df2e93402e808c915e3da9",
    ("linux", "x86_64"): "81dca27961d787ebb6f104e21fb19b670106cb6b16048659a4ddc994d1dd7970",
}
_EXAMPLES = (Path(parser.CONSTANTS_EXAMPLE), Path(parser.EXPRESSIONS_EXAMPLE))


def _checked_result(payload: object) -> dict[str, object]:
    if (not isinstance(payload, dict) or payload.get("ok") is not True or payload.get("command") != "check"
            or not isinstance(result := payload.get("result"), dict)
            or not isinstance(cells := result.get("cells"), list) or len(cells) != 1
            or not isinstance(cell := cells[0], dict) or cell.get("spec") != "3.17"
            or cell.get("clientProfile") != "neovim" or cell.get("positionEncoding") != "utf-16"
            or not isinstance(files := cell.get("files"), list) or not all(isinstance(f, str) for f in files)
            or sorted(Path(f).name for f in files) != [f"{path.stem}.holdfast" for path in _EXAMPLES]
            or not isinstance(report := cell.get("report"), dict) or report.get("suppressed") != 0
            or report.get("violations") != [] or not isinstance(capabilities := cell.get("capabilities"), list)):
        raise ValueError("lspdev did not return a clean LSP 3.17 report for both examples")
    # The tool can report success when didOpen was ignored and every request failed.
    methods: set[str] = set()
    for row in capabilities:
        if (not isinstance(row, dict) or row.get("failed", 0) != 0 or row.get("status") != "exercised"
                or not isinstance(method := row.get("method"), str)
                or type(sent := row.get("sent")) is not int or sent < len(_EXAMPLES)):
            raise ValueError(f"lspdev failed to exercise a capability: {row}")
        methods.add(method)
    if not {"textDocument/didOpen", "textDocument/hover", "textDocument/semanticTokens/full/delta"} <= methods:
        raise ValueError("lspdev missed required document requests")
    return cast("dict[str, object]", result)


def check(executable: Path) -> dict[str, object]:
    root = Path(__file__).resolve().parents[2]
    with executable.open("rb") as stream:
        binary = read_bounded(stream, 16 * 1024 * 1024)
    digest = sha256_bytes(binary)
    if digest != _EXECUTABLES.get((sys.platform, platform.machine().lower())):
        raise ValueError(f"expected the lspdev {VERSION} release executable for this platform")
    with tempfile.TemporaryDirectory(prefix="holdfast-lspdev-") as temp:
        stage = Path(temp)
        tool = stage / ("lspdev.exe" if sys.platform == "win32" else "lspdev")
        tool.write_bytes(binary)
        tool.chmod(0o700)
        workspace = stage / "examples"
        workspace.mkdir()
        # lspdev uses the file extension as the languageId.
        for path in _EXAMPLES:
            (workspace / f"{path.stem}.holdfast").write_bytes((root / path).read_bytes())
        command = [str(tool), "check", "--spec", "3.17", "--client", "neovim", "--no-commands",
                   "--workspace", "examples", "--format", "json", "--", sys.executable,
                   str(root / "tools/run.py"), "holdfast-lsp"]
        run = subprocess.run(command, cwd=stage, stdin=subprocess.DEVNULL, capture_output=True,
                             timeout=60, check=False)
        if run.returncode:
            detail = (run.stderr or run.stdout)[-2048:].decode("utf-8", errors="replace")
            raise ValueError(f"lspdev exited with {run.returncode}: {detail}")
        return {"lspdev": VERSION, "sha256": digest, "result": _checked_result(json.loads(run.stdout))}
