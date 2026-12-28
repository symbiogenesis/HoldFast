# SPDX-License-Identifier: Apache-2.0
"""Use the [HoldFast table](../generated/dialect-table.json) with [CheriAsm](../cheriasm/dialect.py)."""

from pathlib import Path
from typing import Final

from cheriasm import pin
from cheriasm.dialect import ABI_NAMES, REGISTERS, AsmError, Row, load, matches_encoding

__all__ = [
    "ABI_NAMES", "ISA", "REGISTERS", "TABLE", "TABLE_PATH", "AsmError", "Row",
    "assembly_inputs", "encode", "matches_encoding",
]

TABLE_PATH: Final = "tools/generated/dialect-table.json"
ISA: Final = load(Path(__file__).resolve().parents[2] / TABLE_PATH)
TABLE: Final = ISA.table
encode = ISA.encode


def assembly_inputs(root: Path) -> tuple[str, ...]:
    """Bind the verified source snapshot and encoding table in packet receipts and starter bundles."""
    tools = root / "tools"
    pin.verify(tools)
    modules = sorted(path.relative_to(root).as_posix() for path in (tools / "cheriasm").iterdir()
                     if path.suffix == ".py")
    return (TABLE_PATH, "tools/cheriasm-pin.json", *modules)
