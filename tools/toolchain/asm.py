# SPDX-License-Identifier: Apache-2.0
"""Bind the [shared assembler](../README.md#shared-cheri-assembler) to HoldFast's [dialect](dialect.py)."""

from cheriasm.asm import (
    DATA_BASE,
    LABEL_RE,
    PSEUDO_INSTRUCTIONS,
    TEXT_BASE,
    AssemblyItem,
    without_comment,
)
from cheriasm.asm import Assembler as BaseAssembler
from toolchain.dialect import ISA

__all__ = ["DATA_BASE", "LABEL_RE", "PSEUDO_INSTRUCTIONS", "TEXT_BASE", "Assembler", "AssemblyItem", "without_comment"]


class Assembler(BaseAssembler):
    def __init__(self, source: str, name: str = "<source>", *,
                 text_base: int = TEXT_BASE, data_base: int = DATA_BASE,
                 externals: dict[str, int] | None = None, section_limit: int | None = None) -> None:
        super().__init__(source, name, isa=ISA, text_base=text_base, data_base=data_base,
                         externals=externals, section_limit=section_limit)
