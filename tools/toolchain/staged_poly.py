# SPDX-License-Identifier: Apache-2.0
"""Two-level compile-time mode and effect-row polymorphism specializer (Q25eo)."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from typing import Literal

type ConcreteMode = Literal["in", "ref", "owned"]
type EffectLabel = Literal["reads", "writes", "calls"]


@dataclass(frozen=True)
class EffectRow:
    """Closed effect row over `{reads, writes, calls}`."""

    effects: frozenset[EffectLabel] = frozenset()

    def union(self, other: EffectRow) -> EffectRow:
        return EffectRow(self.effects | other.effects)

    def is_sub(self, bound: EffectRow) -> bool:
        return self.effects.issubset(bound.effects)

    def is_pure(self) -> bool:
        return not self.effects


@dataclass(frozen=True)
class StagedOp:
    """Symbolic AST operation inside a staged generic template."""

    kind: Literal["pure", "read", "mut_write", "call"]
    mode_ref: str | None = None
    explicit_effect: EffectLabel | None = None
    target: str = ""


@dataclass(frozen=True)
class StagedTemplate:
    """Generic function template parameterized by compile-time `mode` and `effects` variables."""

    name: str
    mode_param: str
    allowed_modes: tuple[ConcreteMode, ...]
    effect_param: str
    max_effects: EffectRow
    ops: tuple[StagedOp, ...]


@dataclass(frozen=True)
class SpecializationReceipt:
    """SHA-256 bound monomorphic specialization record with zero stage variables."""

    template_name: str
    concrete_mode: ConcreteMode
    concrete_effects: tuple[str, ...]
    monomorphic_signature: str
    receipt_sha256: str


@dataclass(frozen=True)
class StagedVerdict:
    accepted: bool
    receipt: SpecializationReceipt | None
    errors: tuple[str, ...]


def _sha256_payload(payload: object) -> str:
    raw = json.dumps(
        payload,
        ensure_ascii=True,
        allow_nan=False,
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _allows_mut(mode: ConcreteMode) -> bool:
    return mode in ("ref", "owned")


class StagingSpecializer:
    """Validates staged templates symbolically and lowers instances to zero-cost monomorphic code."""

    def check_template(self, template: StagedTemplate) -> tuple[bool, tuple[str, ...]]:
        errors: list[str] = []
        for op in template.ops:
            if op.kind == "read":
                if "reads" not in template.max_effects.effects:
                    errors.append(
                        f"{template.name}: read operation requires 'reads' in effect upper bound"
                    )
            elif op.kind == "mut_write":
                if "writes" not in template.max_effects.effects:
                    errors.append(
                        f"{template.name}: mutation requires 'writes' in effect upper bound"
                    )
                if op.mode_ref == template.mode_param:
                    disallowed = [m for m in template.allowed_modes if not _allows_mut(m)]
                    if disallowed:
                        errors.append(
                            f"{template.name}: unconstrained mode parameter `{template.mode_param}` "
                            f"admits {disallowed}, which cannot mutate {op.target!r}"
                        )
            elif (
                op.kind == "call"
                and op.explicit_effect is not None
                and op.explicit_effect not in template.max_effects.effects
            ):
                errors.append(
                    f"{template.name}: effect {op.explicit_effect!r} escapes bound "
                    f"{sorted(template.max_effects.effects)}"
                )
        return (not errors, tuple(errors))

    def specialize(
        self,
        template: StagedTemplate,
        *,
        mode_arg: ConcreteMode,
        effects_arg: EffectRow,
    ) -> StagedVerdict:
        _, sym_errors = self.check_template(template)
        errors = list(sym_errors)
        if mode_arg not in template.allowed_modes:
            errors.append(
                f"{template.name}: mode {mode_arg!r} violates allowed set {template.allowed_modes}"
            )
        if not effects_arg.is_sub(template.max_effects):
            errors.append(
                f"{template.name}: concrete effects {sorted(effects_arg.effects)} exceed bound "
                f"{sorted(template.max_effects.effects)}"
            )
        for op in template.ops:
            if op.kind == "read" and "reads" not in effects_arg.effects:
                errors.append(f"{template.name}: specialization uses 'reads' missing from {sorted(effects_arg.effects)}")
            if op.kind == "mut_write":
                if not _allows_mut(mode_arg):
                    errors.append(f"{template.name}: specialization mode {mode_arg!r} cannot mutate {op.target!r}")
                if "writes" not in effects_arg.effects:
                    errors.append(f"{template.name}: specialization uses 'writes' missing from {sorted(effects_arg.effects)}")
            if op.kind == "call" and op.explicit_effect is not None and op.explicit_effect not in effects_arg.effects:
                errors.append(
                    f"{template.name}: specialization uses {op.explicit_effect!r} outside {sorted(effects_arg.effects)}"
                )

        if errors:
            return StagedVerdict(accepted=False, receipt=None, errors=tuple(errors))

        eff_list = tuple(sorted(effects_arg.effects))
        eff_clause = f"effects {', '.join(eff_list)}" if eff_list else "pure"
        sig = f"fn {template.name}__{mode_arg}({mode_arg} self) -> {mode_arg} Elem {eff_clause}"
        digest = _sha256_payload({
            "template": template.name,
            "allowed_modes": template.allowed_modes,
            "max_effects": sorted(template.max_effects.effects),
            "ops": [
                {
                    "kind": op.kind,
                    "mode_ref": op.mode_ref,
                    "explicit_effect": op.explicit_effect,
                    "target": op.target,
                }
                for op in template.ops
            ],
            "mode_arg": mode_arg,
            "effects_arg": list(eff_list),
            "signature": sig,
        })
        receipt = SpecializationReceipt(
            template_name=template.name,
            concrete_mode=mode_arg,
            concrete_effects=eff_list,
            monomorphic_signature=sig,
            receipt_sha256=digest,
        )
        return StagedVerdict(accepted=True, receipt=receipt, errors=())


def build_standard_get_template() -> StagedTemplate:
    return StagedTemplate(
        name="Get",
        mode_param="m",
        allowed_modes=("in", "ref"),
        effect_param="E",
        max_effects=EffectRow(frozenset({"reads"})),
        ops=(StagedOp(kind="read", mode_ref="m", explicit_effect="reads", target="self"),),
    )


def build_standard_map_template() -> StagedTemplate:
    return StagedTemplate(
        name="MapSlice",
        mode_param="m",
        allowed_modes=("ref", "owned"),
        effect_param="E",
        max_effects=EffectRow(frozenset({"reads", "writes"})),
        ops=(
            StagedOp(kind="read", mode_ref="m", explicit_effect="reads", target="self"),
            StagedOp(kind="mut_write", mode_ref="m", explicit_effect="writes", target="self"),
        ),
    )
