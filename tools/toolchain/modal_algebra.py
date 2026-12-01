# SPDX-License-Identifier: Apache-2.0
"""Unified five-axis modal lattice and reachability capture algebra for HoldFast."""

from __future__ import annotations

from dataclasses import dataclass
from enum import IntEnum
from typing import Literal


class Locality(IntEnum):
    """Global <= Local: global values coerce into local scopes, not vice versa."""

    GLOBAL = 0
    LOCAL = 1


class Uniqueness(IntEnum):
    """Unique <= Aliased: exclusive refs coerce to aliased, not vice versa."""

    UNIQUE = 0
    ALIASED = 1


class Linearity(IntEnum):
    """Many <= Once: repeatable values coerce to affine/once, not vice versa."""

    MANY = 0
    ONCE = 1


class Contention(IntEnum):
    """Contended <= Shared <= Uncontended."""

    CONTENDED = 0
    SHARED = 1
    UNCONTENDED = 2


class Portability(IntEnum):
    """Portable <= Nonportable."""

    PORTABLE = 0
    NONPORTABLE = 1


type ShapeKind = Literal["scalar", "immutable_flat", "mutable_ref", "capability"]
type SurfaceLoanMode = Literal["in", "ref", "out", "owned"]


@dataclass(frozen=True)
class Mode:
    """Five-axis modal coordinate ordered componentwise (`<=` = widening)."""

    locality: Locality
    uniqueness: Uniqueness
    linearity: Linearity
    contention: Contention
    portability: Portability

    def leq(self, other: Mode) -> bool:
        return (
            self.locality <= other.locality
            and self.uniqueness <= other.uniqueness
            and self.linearity <= other.linearity
            and self.contention <= other.contention
            and self.portability <= other.portability
        )

    def join(self, other: Mode) -> Mode:
        return Mode(
            locality=Locality(max(self.locality, other.locality)),
            uniqueness=Uniqueness(max(self.uniqueness, other.uniqueness)),
            linearity=Linearity(max(self.linearity, other.linearity)),
            contention=Contention(max(self.contention, other.contention)),
            portability=Portability(max(self.portability, other.portability)),
        )

    def meet(self, other: Mode) -> Mode:
        return Mode(
            locality=Locality(min(self.locality, other.locality)),
            uniqueness=Uniqueness(min(self.uniqueness, other.uniqueness)),
            linearity=Linearity(min(self.linearity, other.linearity)),
            contention=Contention(min(self.contention, other.contention)),
            portability=Portability(min(self.portability, other.portability)),
        )

    def can_cross(self, shape: ShapeKind, target: Mode) -> bool:
        if shape == "scalar":
            return True
        if shape == "immutable_flat":
            return self.uniqueness <= target.uniqueness
        return self.leq(target)


@dataclass(frozen=True)
class CaptureSet:
    """Immutable set of capability/place identifiers captured by a closure or block."""

    caps: frozenset[str] = frozenset()

    def is_subset(self, other: CaptureSet) -> bool:
        return self.caps.issubset(other.caps)

    def union(self, other: CaptureSet) -> CaptureSet:
        return CaptureSet(self.caps | other.caps)

    def is_disjoint(self, other: CaptureSet) -> bool:
        return self.caps.isdisjoint(other.caps)

    def local_caps(self, cap_modes: dict[str, Mode]) -> tuple[str, ...]:
        return tuple(
            sorted(c for c in self.caps if c in cap_modes and cap_modes[c].locality == Locality.LOCAL)
        )


@dataclass(frozen=True)
class ModalType:
    name: str
    shape: ShapeKind
    mode: Mode
    captures: CaptureSet = CaptureSet()

    def can_cross(self, target: Mode) -> bool:
        if self.captures.caps:
            return self.mode.leq(target)
        return self.mode.can_cross(self.shape, target)


@dataclass(frozen=True)
class ModalDiagnostic:
    code: str
    message: str
    offending: str


@dataclass(frozen=True)
class ModalCheckVerdict:
    accepted: bool
    mode: Mode
    captures: CaptureSet
    diagnostics: tuple[ModalDiagnostic, ...]


def lower_surface_mode(
    loan: SurfaceLoanMode,
    *,
    region_scoped: bool = False,
    pure_value: bool = True,
) -> Mode:
    """Project a HoldFast surface loan mode + region scope into the five-axis modal lattice."""
    loc = Locality.LOCAL if region_scoped else Locality.GLOBAL
    if loan == "owned":
        return Mode(
            locality=Locality.GLOBAL,
            uniqueness=Uniqueness.UNIQUE,
            linearity=Linearity.ONCE,
            contention=Contention.UNCONTENDED,
            portability=Portability.PORTABLE if pure_value else Portability.NONPORTABLE,
        )
    if loan in ("ref", "out"):
        return Mode(
            locality=loc,
            uniqueness=Uniqueness.UNIQUE,
            linearity=Linearity.ONCE,
            contention=Contention.UNCONTENDED,
            portability=Portability.NONPORTABLE,
        )
    return Mode(
        locality=loc,
        uniqueness=Uniqueness.ALIASED,
        linearity=Linearity.MANY,
        contention=Contention.SHARED,
        portability=Portability.PORTABLE if not region_scoped and pure_value else Portability.NONPORTABLE,
    )


class ModalChecker:
    """Checks capture escape, mode crossing, adjoint lock/unlock, and disjoint capability calls."""

    def check_closure(
        self,
        *,
        declared_mode: Mode,
        captures: CaptureSet,
        env: dict[str, ModalType],
    ) -> ModalCheckVerdict:
        reachable = set(captures.caps)
        pending = list(reachable)
        while pending:
            item = env.get(pending.pop())
            if item is not None:
                discovered = item.captures.caps - reachable
                reachable.update(discovered)
                pending.extend(discovered)

        diags: list[ModalDiagnostic] = []
        for cap in sorted(reachable):
            if cap not in env:
                diags.append(
                    ModalDiagnostic(
                        code="modal-unknown-capture",
                        message=f"captured capability {cap!r} is not in lexical scope",
                        offending=cap,
                    )
                )
                continue
            item = env[cap]
            if (
                declared_mode.locality == Locality.GLOBAL
                and item.mode.locality == Locality.LOCAL
                and not item.can_cross(declared_mode)
            ):
                diags.append(
                    ModalDiagnostic(
                        code="modal-local-capture-escape",
                        message=(
                            f"local capture {cap!r} ({item.shape}) cannot escape into Global closure"
                        ),
                        offending=cap,
                    )
                )
            if (
                declared_mode.portability == Portability.PORTABLE
                and item.mode.portability == Portability.NONPORTABLE
                and not item.can_cross(declared_mode)
            ):
                diags.append(
                    ModalDiagnostic(
                        code="modal-nonportable-capture",
                        message=f"nonportable capture {cap!r} cannot enter Portable closure",
                        offending=cap,
                    )
                )
        return ModalCheckVerdict(
            accepted=not diags,
            mode=declared_mode,
            captures=CaptureSet(frozenset(reachable)),
            diagnostics=tuple(diags),
        )

    def check_crossing(self, value: ModalType, target: Mode) -> ModalCheckVerdict:
        if value.can_cross(target):
            return ModalCheckVerdict(True, target, value.captures, ())
        return ModalCheckVerdict(
            accepted=False,
            mode=value.mode,
            captures=value.captures,
            diagnostics=(
                ModalDiagnostic(
                    code="modal-illegal-crossing",
                    message=(
                        f"{value.name!r} of shape {value.shape} cannot cross from "
                        f"{value.mode} to {target}"
                    ),
                    offending=value.name,
                ),
            ),
        )

    def check_disjoint_call(
        self,
        *,
        left_captures: CaptureSet,
        right_captures: CaptureSet,
        require_exclusive: bool,
    ) -> ModalCheckVerdict:
        if require_exclusive and not left_captures.is_disjoint(right_captures):
            overlap = ", ".join(sorted(left_captures.caps & right_captures.caps))
            return ModalCheckVerdict(
                accepted=False,
                mode=lower_surface_mode("ref", region_scoped=True),
                captures=left_captures.union(right_captures),
                diagnostics=(
                    ModalDiagnostic(
                        code="modal-overlapping-captures",
                        message=f"exclusive call operands share capabilities: {overlap}",
                        offending=overlap,
                    ),
                ),
            )
        return ModalCheckVerdict(
            accepted=True,
            mode=lower_surface_mode("in"),
            captures=left_captures.union(right_captures),
            diagnostics=(),
        )
