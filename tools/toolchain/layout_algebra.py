# SPDX-License-Identifier: Apache-2.0
"""Declarative bit-level layout validation, runtime lens, and Rocq emitter (Q25eu)."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class BitFieldSpec:
    name: str
    bit_off: int
    bit_width: int
    is_cheri_cap: bool = False


@dataclass(frozen=True)
class LayoutSpec:
    name: str
    total_bits: int
    fields: tuple[BitFieldSpec, ...]


@dataclass(frozen=True)
class LayoutVerdict:
    accepted: bool
    emitted_gallina: str
    errors: tuple[str, ...]


class LayoutValidator:
    """Validates bit widths, bounds, pairwise disjointness, CHERI 128-bit granule alignment."""

    def validate(self, spec: LayoutSpec) -> LayoutVerdict:
        errors: list[str] = []
        if spec.total_bits <= 0 or spec.total_bits % 8 != 0:
            errors.append(f"{spec.name}: total_bits ({spec.total_bits}) must be a positive byte multiple")

        for i, f in enumerate(spec.fields):
            if f.bit_off < 0 or f.bit_width <= 0:
                errors.append(f"{spec.name}.{f.name}: invalid offset/width ({f.bit_off}, {f.bit_width})")
                continue
            if f.bit_off + f.bit_width > spec.total_bits:
                errors.append(
                    f"{spec.name}.{f.name}: range [{f.bit_off}..{f.bit_off + f.bit_width}) "
                    f"exceeds total_bits {spec.total_bits}"
                )
            if f.is_cheri_cap and (f.bit_off % 128 != 0 or f.bit_width != 128):
                errors.append(
                    f"{spec.name}.{f.name}: CHERI capability requires 128-bit offset alignment and width=128 "
                    f"(got off={f.bit_off}, width={f.bit_width})"
                )
            for j in range(i + 1, len(spec.fields)):
                g = spec.fields[j]
                if not (f.bit_off + f.bit_width <= g.bit_off or g.bit_off + g.bit_width <= f.bit_off):
                    errors.append(
                        f"{spec.name}: overlapping fields {f.name} and {g.name}"
                    )

        if errors:
            return LayoutVerdict(False, "", tuple(errors))

        field_defs = "\n".join(
            f"Definition field_{f.name}_off : nat := {f.bit_off}.\n"
            f"Definition field_{f.name}_width : nat := {f.bit_width}."
            for f in spec.fields
        )
        gallina = (
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            "From Stdlib Require Import Arith.PeanoNat Lia.\n"
            f"Module LayoutModel_{spec.name}.\n"
            f"{field_defs}\n"
            "Theorem layout_total_byte_aligned : exists k, "
            f"{spec.total_bits} = 8 * k.\n"
            "Proof.\n"
            f"  exists {spec.total_bits // 8}. reflexivity.\n"
            "Qed.\n"
            f"End LayoutModel_{spec.name}.\n"
        )
        return LayoutVerdict(True, gallina, ())


class LayoutLensRuntime:
    """Bitwise LSB-first runtime lens over byte arrays with padding zeroization."""

    def __init__(self, spec: LayoutSpec) -> None:
        verdict = LayoutValidator().validate(spec)
        if not verdict.accepted:
            raise ValueError("; ".join(verdict.errors))
        self.spec = spec
        self._fields = {f.name: f for f in spec.fields}

    def get(self, buf: bytes, field_name: str) -> int:
        if len(buf) * 8 != self.spec.total_bits:
            raise ValueError(f"expected {self.spec.total_bits // 8} bytes, got {len(buf)}")
        f = self._fields[field_name]
        val = 0
        for bit_i in range(f.bit_width):
            abs_bit = f.bit_off + bit_i
            bit = (buf[abs_bit // 8] >> (abs_bit % 8)) & 1
            val |= bit << bit_i
        return val

    def set(self, buf: bytes, field_name: str, value: int) -> bytes:
        if len(buf) * 8 != self.spec.total_bits:
            raise ValueError(f"expected {self.spec.total_bits // 8} bytes, got {len(buf)}")
        f = self._fields[field_name]
        arr = bytearray(buf)
        for bit_i in range(f.bit_width):
            abs_bit = f.bit_off + bit_i
            b_idx = abs_bit // 8
            b_pos = abs_bit % 8
            if (value >> bit_i) & 1:
                arr[b_idx] |= 1 << b_pos
            else:
                arr[b_idx] &= ~(1 << b_pos)
        return bytes(arr)

    def zero_padding(self, buf: bytes) -> bytes:
        if len(buf) * 8 != self.spec.total_bits:
            raise ValueError(f"expected {self.spec.total_bits // 8} bytes, got {len(buf)}")
        arr = bytearray(len(buf))
        for f in self.spec.fields:
            for bit_i in range(f.bit_width):
                abs_bit = f.bit_off + bit_i
                b_idx = abs_bit // 8
                b_pos = abs_bit % 8
                if (buf[b_idx] >> b_pos) & 1:
                    arr[b_idx] |= 1 << b_pos
        return bytes(arr)
