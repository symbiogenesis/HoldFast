# SPDX-License-Identifier: Apache-2.0
"""Public JSON examples for the [independent suggester](../../examples/proof-suggestions/README.md)."""

import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure

SCRIPT = TOOLS.parent / "examples/proof-suggestions/suggest.py"


def _law(name: str, parameters: str, conclusion: str, visibility: str = "public") -> dict[str, object]:
    return {
        "alias": "Grid",
        "declaration": {
            "name": name,
            "visibility": visibility,
            "kind": "theorem",
            "parameters": [
                {"name": p, "type": "Nat", "modifier": None, "const": False}
                for p in parameters.split()
            ],
        },
        "requires": [],
        "ensures": [conclusion],
    }


def _check(script: Path, goal: str, wanted: str | None) -> None:
    request = {
        "schema": 1,
        "producer": "synthetic-display",
        "snapshot": "a" * 64,
        "probe": {
            "ok": True,
            "status": "unresolved",
            "kernelReplayed": False,
            "module": "Client.Cells",
            "lockHash": "b" * 64,
            "sourceHash": "c" * 64,
            "hole": "?next",
            "offset": 512,
            "context": "Context: column: Nat, width: Nat, base: Nat, enabled: bool",
            "expected": goal,
        },
        "laws": [
            _law("Hidden", "a b c", "a + b < c", "private"),
            _law("NeedsMore", "a b c d", "a + b < c"),
            _law("Double", "n size", "n + n < size"),
            _law("Within", "n size start", "start + n < size"),
            _law("Rectangle", "height width", "height * width <= 100"),
        ],
    }
    raw = json.dumps(request, indent=1).encode() + b"\n"
    done = subprocess.run(
        [sys.executable, "-I", str(script)], cwd=script.parent, input=raw,
        capture_output=True, timeout=10, check=True,
    )
    ensure(
        json.loads(done.stdout) == {
            "schema": 1,
            "requestHash": hashlib.sha256(raw).hexdigest(),
            "candidate": wanted,
            "candidateHash": hashlib.sha256(wanted.encode()).hexdigest() if wanted is not None else None,
        },
        f"wrong application or binding for {goal}",
    )


def _discovery() -> None:
    with tempfile.TemporaryDirectory() as directory:
        script = Path(directory) / "suggest.py"
        script.write_bytes(SCRIPT.read_bytes())
        _check(script, "Eq(bool, <(+(base, column), width), true)", "Grid.Within(column, width, base)")
        _check(script, "Eq(bool, <(+(column, column), width), true)", "Grid.Double(column, width)")
        _check(script, "Eq(bool, <=(*(column, width), 100), true)", "Grid.Rectangle(column, width)")
        _check(script, "Eq(bool, <(+(base, enabled), width), true)", None)
        _check(script, "Eq(bool, <(+(base, column), width), false)", None)
        _check(script, "Eq(bool, <(+(base, column), width), true) extra", None)
        _check(script, "Eq(bool, <=(*(column, width), 101), true)", None)


def cases() -> list[Case]:
    return [Case("imported proof applications follow public binders and goal shapes", _discovery)]
