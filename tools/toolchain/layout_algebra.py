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
            f"Definition field_{f.name} : LayoutLenses.BitRange := LayoutLenses.mkBitRange {f.bit_off} {f.bit_width}."
            for f in spec.fields
        )
        disjoint_lemmas = "\n".join(
            f"Theorem disjoint_{f.name}_{g.name} : LayoutLenses.ranges_disjoint field_{f.name} field_{g.name}.\n"
            f"Proof.\n  unfold field_{f.name}, field_{g.name}, LayoutLenses.ranges_disjoint; cbn; "
            + ("left" if f.bit_off + f.bit_width <= g.bit_off else "right")
            + "; apply Nat.leb_le; reflexivity.\nQed.\n"
            f"Theorem get_set_other_{f.name}_{g.name} : forall v mem,\n"
            f"  LayoutLenses.get_bits field_{g.name} (LayoutLenses.set_bits field_{f.name} v mem) = LayoutLenses.get_bits field_{g.name} mem.\n"
            f"Proof.\n  intros v mem. apply LayoutLenses.get_set_other. exact disjoint_{f.name}_{g.name}.\nQed."
            for i, f in enumerate(spec.fields)
            for g in spec.fields[i + 1 :]
        )
        cheri_lemmas = "\n".join(
            f"Theorem cheri_aligned_{f.name} : LayoutLenses.cheri_cap_aligned field_{f.name}.\n"
            f"Proof.\n  unfold field_{f.name}, LayoutLenses.cheri_cap_aligned; cbn; split; reflexivity.\nQed."
            for f in spec.fields
            if f.is_cheri_cap
        )
        field_list = "; ".join(f"field_{f.name}" for f in spec.fields)
        lens_lemmas = "\n".join(
            f"Theorem range_{f.name} : 0 < LayoutLenses.br_width field_{f.name} /\\\n"
            f"  LayoutLenses.br_off field_{f.name} + LayoutLenses.br_width field_{f.name} <= {spec.total_bits}.\n"
            f"Proof. unfold field_{f.name}; cbn. split.\n"
            "  - apply Nat.ltb_lt; reflexivity.\n"
            "  - apply Nat.leb_le; reflexivity.\nQed.\n"
            f"Theorem get_set_same_{f.name} : forall v mem,\n"
            f"  LayoutLenses.get_bits field_{f.name} (LayoutLenses.set_bits field_{f.name} v mem) = v mod (Nat.pow 2 {f.bit_width}).\n"
            f"Proof.\n  intros v mem. exact (LayoutLenses.get_set_same field_{f.name} v mem).\nQed.\n"
            f"Theorem set_set_same_{f.name} : forall v1 v2 mem idx,\n"
            f"  LayoutLenses.set_bits field_{f.name} v2 (LayoutLenses.set_bits field_{f.name} v1 mem) idx =\n"
            f"  LayoutLenses.set_bits field_{f.name} v2 mem idx.\n"
            "Proof. intros; apply LayoutLenses.set_set_same. Qed.\n"
            f"Theorem zero_padding_preserves_{f.name} : forall mem,\n"
            f"  LayoutLenses.get_bits field_{f.name} (LayoutLenses.mask_declared [{field_list}] mem) = LayoutLenses.get_bits field_{f.name} mem.\n"
            f"Proof.\n  intro mem. apply LayoutLenses.zero_padding_preserves_field. cbn; tauto.\nQed."
            for f in spec.fields
        )
        gallina = (
            # REUSE-IgnoreStart
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            # REUSE-IgnoreEnd
            "From Stdlib Require Import Lists.List Arith.PeanoNat.\n"
            "Require Import layout_lenses.\n"
            "Import ListNotations.\n"
            f"Module LayoutModel_{spec.name}.\n"
            f"{field_defs}\n"
            f"{disjoint_lemmas}\n"
            f"{cheri_lemmas}\n"
            f"{lens_lemmas}\n"
            "Theorem zero_padding_clears : forall mem idx,\n"
            f"  (forall r, In r [{field_list}] -> LayoutLenses.in_range idx r = false) ->\n"
            f"  LayoutLenses.mask_declared [{field_list}] mem idx = false.\n"
            "Proof. intros; apply LayoutLenses.zero_padding_clears_pad_bit; assumption. Qed.\n"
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
