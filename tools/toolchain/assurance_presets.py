# SPDX-License-Identifier: Apache-2.0
"""Enforce [assurance policy](../../docs/extensions/assurance-profiles.md) over locked closures
using [packages](packages.py), [solver ledgers](solver_ledger.py) and [Rocq caches](rocq_cache.py).
"""

import json
import re
import subprocess
import tomllib
from bisect import bisect_left
from collections.abc import Callable, Mapping, Sequence
from concurrent.futures import Future, ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Literal, cast

from toolchain import packages, parser, proofenv, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.elaborate_holes import AssertionGoalError, OpenGoalsError
from toolchain.elaborate_types import PROOF_PRELUDE, CheckedElaboration
from toolchain.hashing import inner_worker_budget, sha256_bytes
from toolchain.jsonutil import canonical_bytes, exceeds_nesting, json_digest, unique_object
from toolchain.package_navigation import Navigation, Site
from toolchain.source import SourceIndex

Preset = Literal["safe", "contracted", "complete"]
ClaimStatus = Literal["established", "checked-on-success", "conditional", "unestablished"]
PendingGoalPolicy = Literal["reject", "allow-scratch"]
AxiomPolicy = Literal["reject", "allow-conditional"]
ReportStatus = Literal["accepted", "refused"]

_VALID_PRESETS: frozenset[str] = frozenset({"safe", "contracted", "complete"})
_PRESET_RANK: dict[str, int] = {"safe": 0, "contracted": 1, "complete": 2}
_VALID_ENDPOINTS: frozenset[str] = frozenset({
    "source-verified",
    "artifact-connected",
    "production-qualified",
    "production-qualified-image",
})
_DEFAULT_SCOPE: dict[Preset, str] = {
    "safe": "baseline",
    "contracted": "selected-contracts",
    "complete": "release-implementation-closure",
}
_DEFAULT_REQUIRED_PROPERTIES: dict[Preset, tuple[str, ...]] = {
    "safe": ("type-safety", "ownership", "effects"),
    "contracted": ("type-safety", "ownership", "effects", "selected-contracts"),
    "complete": ("memory-safety", "functional", "bounded-memory"),
}
_SOURCE_PROPERTIES = frozenset({"type-safety", "ownership", "effects", "selected-contracts", "functional"})
_ENGINE_SHA256 = sha256_bytes(Path(__file__).read_bytes())
_STATUS_LABEL: dict[ClaimStatus, str] = {
    "established": "Established",
    "checked-on-success": "Checked on success",
    "conditional": "Conditional",
    "unestablished": "Unestablished",
}
_FLAT_POLICY_KEYS: frozenset[str] = frozenset({
    "preset",
    "scope",
    "required_properties",
    "pending_required_goals",
    "project_added_axioms",
    "approved_environment",
    "endpoint",
    "selected_claims",
    "external_assumptions",
    "foreign_grants",
})
_SECTIONED_POLICY_KEYS: frozenset[str] = frozenset({
    "authoring",
    "assurance",
    "execution",
    "evidence",
})
_CONTRACT_CLAUSE_ROLES: frozenset[str] = frozenset({
    "ensures",
    "restores",
    "invariant",
    "theorem",
    "lemma",
})
_ASSUMPTION_INPUT_NAMES: frozenset[str] = frozenset({
    "assumptions.json",
    "external-assumptions.json",
    "assurance.toml",
})


def _require_str(raw: object, field: str) -> str:
    if not isinstance(raw, str):
        raise TypeError(f"expected string for policy field {field!r}, got {type(raw).__name__}")
    if not raw.strip():
        raise ValueError(f"policy field {field!r} must be a non-empty string")
    return raw


def _require_str_tuple(raw: object, field: str) -> tuple[str, ...]:
    if not isinstance(raw, (list, tuple)):
        raise TypeError(f"expected list or tuple of strings for policy field {field!r}")
    items: list[str] = []
    for index, element in enumerate(raw):
        if not isinstance(element, str):
            raise TypeError(
                f"expected string at {field}[{index}], got {type(element).__name__}"
            )
        if not element.strip():
            raise ValueError(f"policy field {field}[{index}] must be non-empty")
        items.append(element)
    return tuple(items)


def _require_mapping(raw: object, label: str) -> Mapping[str, object]:
    if not isinstance(raw, Mapping):
        raise TypeError(f"expected mapping for {label}, got {type(raw).__name__}")
    return cast("Mapping[str, object]", raw)


_FOREIGN_KINDS = frozenset({"external", "native", "callback"})
_MAX_GRANTS = 4096


@dataclass(frozen=True, order=True)
class ForeignGrant:
    """One caller-approved premise in one exact package instance along one route."""

    path: tuple[str, ...]
    kind: str
    name: str
    instance: str

    def to_dict(self) -> dict[str, object]:
        return {"path": list(self.path), "kind": self.kind, "name": self.name, "instance": self.instance}

    def describe(self) -> str:
        return f"{self.kind} assumption '{self.name}' via {' -> '.join(self.path)} at {self.instance}"


def _foreign_grants(raw: object) -> tuple[ForeignGrant, ...]:
    if not isinstance(raw, list) or len(raw) > _MAX_GRANTS:
        raise ValueError(f"foreign_grants must be a list of at most {_MAX_GRANTS} grants")
    grants: set[ForeignGrant] = set()
    for value in raw:
        row = _require_mapping(value, "foreign grant")
        if row.keys() != {"path", "kind", "name", "instance"}:
            raise ValueError("foreign grant requires exactly path, kind, name and instance")
        path = _require_str_tuple(row["path"], "path")
        kind = _require_str(row["kind"], "kind")
        instance = _require_str(row["instance"], "instance")
        if (not path or len(path) > packages.MAX_PACKAGES or len(set(path)) != len(path)
                or not all(packages.NAME.fullmatch(name) for name in path)):
            raise ValueError("foreign grant needs an exact acyclic package path from the root")
        if kind not in _FOREIGN_KINDS or not re.fullmatch("[0-9a-f]{64}", instance):
            raise ValueError("invalid foreign grant kind or package instance")
        grant = ForeignGrant(path, kind, _require_str(row["name"], "name"), instance)
        if grant in grants:
            raise ValueError(f"duplicate foreign grant for {grant.describe()}")
        grants.add(grant)
    return tuple(sorted(grants))


@dataclass(frozen=True)
class AssurancePolicy:
    """Validated assurance preset and evidence policy configuration."""

    preset: Preset
    scope: str
    required_properties: tuple[str, ...]
    pending_required_goals: PendingGoalPolicy
    project_added_axioms: AxiomPolicy
    approved_environment: tuple[str, ...]
    endpoint: str = "source-verified"
    selected_claims: tuple[str, ...] = ()
    external_assumptions: tuple[str, ...] = ()
    foreign_grants: tuple[ForeignGrant, ...] = ()

    def to_dict(self) -> dict[str, object]:
        return {
            "preset": self.preset,
            "scope": self.scope,
            "required_properties": list(self.required_properties),
            "pending_required_goals": self.pending_required_goals,
            "project_added_axioms": self.project_added_axioms,
            "approved_environment": list(self.approved_environment),
            "endpoint": self.endpoint,
            "selected_claims": list(self.selected_claims),
            "external_assumptions": list(self.external_assumptions),
            "foreign_grants": [grant.to_dict() for grant in self.foreign_grants],
        }


@dataclass(frozen=True)
class ClaimRecord:
    """Machine-readable evidence record attached to one declaration claim."""

    package: str
    module: str
    declaration: str
    clause_role: str
    status: ClaimStatus
    endpoint: str
    assumptions: tuple[str, ...]
    assumption_paths: tuple[str, ...]
    establishing_outcome: str | None
    binding_sha256: str
    reason: str

    def to_dict(self) -> dict[str, object]:
        return {
            "package": self.package,
            "module": self.module,
            "declaration": self.declaration,
            "clause_role": self.clause_role,
            "status": self.status,
            "endpoint": self.endpoint,
            "assumptions": list(self.assumptions),
            "assumption_paths": list(self.assumption_paths),
            "establishing_outcome": self.establishing_outcome,
            "binding_sha256": self.binding_sha256,
            "reason": self.reason,
        }


@dataclass(frozen=True)
class AssuranceReport:
    """Full assurance evaluation verdict for a locked package closure."""

    status: ReportStatus
    preset: Preset
    endpoint: str
    lock_sha256: str
    closure_sha256: str
    claims: tuple[ClaimRecord, ...]
    violations: tuple[str, ...]
    coverage: dict[str, object]
    dependency_edges: tuple[dict[str, object], ...]
    policy: dict[str, object]

    def to_dict(self) -> dict[str, object]:
        claims = [claim.to_dict() for claim in self.claims]
        return {
            "status": self.status,
            "preset": self.preset,
            "endpoint": self.endpoint,
            "lock_sha256": self.lock_sha256,
            "closure_sha256": self.closure_sha256,
            "engine_sha256": _ENGINE_SHA256,
            "claims": claims,
            "claims_sha256": json_digest(claims),
            "violations": list(self.violations),
            "coverage": self.coverage,
            "dependency_edges": [dict(edge) for edge in self.dependency_edges],
            "policy": self.policy,
        }


@dataclass(frozen=True)
class _DeclaredAssumption:
    name: str
    provenance: str
    kind: str
    declarations: tuple[str, ...]
    binding: dict[str, str] | None = None


@dataclass(frozen=True)
class _SourceDecl:
    declaration: str
    syntax: dict[str, object]


@dataclass(frozen=True)
class _ExportedDecl:
    package: str
    module: str
    declaration: str
    kind: str
    result_type: str | None
    requires_nodes: tuple[dict[str, object], ...]
    has_effects: bool
    ensures_nodes: tuple[dict[str, object], ...]
    restores_nodes: tuple[dict[str, object], ...]
    invariant_nodes: tuple[dict[str, object], ...]
    validating_outcome: str | None
    signature_sha256: str
    decl_span: tuple[int, int]
    name_site: Site


def parse_policy(raw: Mapping[str, object]) -> AssurancePolicy:
    """Validate and normalize an assurance policy from a TOML or dictionary mapping."""
    table = _require_mapping(raw, "assurance policy")
    keys = {str(key) for key in table}
    if "assurance" in table:
        if unknown_sections := keys - _SECTIONED_POLICY_KEYS:
            raise ValueError(f"unsupported sectioned policy table(s): {sorted(unknown_sections)}")
        assurance = _require_mapping(table["assurance"], "assurance section")
        flat: dict[str, object] = {str(k): v for k, v in assurance.items()}
        if "evidence" in table:
            evidence = _require_mapping(table["evidence"], "evidence section")
            for k, v in evidence.items():
                if str(k) == "endpoint" and "endpoint" not in flat:
                    flat["endpoint"] = v
    else:
        if unknown := keys - _FLAT_POLICY_KEYS:
            raise ValueError(f"unsupported policy field(s): {sorted(unknown)}")
        flat = {str(k): v for k, v in table.items()}

    if "preset" not in flat:
        raise ValueError("policy must specify 'preset'")
    raw_preset = _require_str(flat["preset"], "preset")
    if raw_preset not in _VALID_PRESETS:
        raise ValueError(f"unknown assurance preset {raw_preset!r}; expected one of {sorted(_VALID_PRESETS)}")
    preset = cast("Preset", raw_preset)

    if unknown_inner := set(flat) - _FLAT_POLICY_KEYS:
        raise ValueError(f"unsupported policy field(s): {sorted(unknown_inner)}")

    source_complete = preset == "complete" and flat.get("endpoint", "source-verified") == "source-verified"
    default_scope = "locked-mathematical-closure" if source_complete else _DEFAULT_SCOPE[preset]
    scope = _require_str(flat.get("scope", default_scope), "scope")
    default_properties = _DEFAULT_REQUIRED_PROPERTIES[preset]
    if source_complete:
        default_properties = ("type-safety", "ownership", "effects", "functional")
    required_properties = _require_str_tuple(flat.get("required_properties", default_properties), "required_properties")

    raw_pending = (
        _require_str(flat["pending_required_goals"], "pending_required_goals")
        if "pending_required_goals" in flat
        else "reject"
    )
    if raw_pending == "reject":
        pending_required_goals: PendingGoalPolicy = "reject"
    elif raw_pending == "allow-scratch":
        pending_required_goals = "allow-scratch"
    else:
        raise ValueError(
            f"invalid pending_required_goals {raw_pending!r}; expected 'reject' or 'allow-scratch'"
        )

    raw_axioms = (
        _require_str(flat["project_added_axioms"], "project_added_axioms")
        if "project_added_axioms" in flat
        else "reject"
    )
    if raw_axioms == "reject":
        project_added_axioms: AxiomPolicy = "reject"
    elif raw_axioms == "allow-conditional":
        project_added_axioms = "allow-conditional"
    else:
        raise ValueError(
            f"invalid project_added_axioms {raw_axioms!r}; expected 'reject' or 'allow-conditional'"
        )

    approved_environment = (
        _require_str_tuple(flat["approved_environment"], "approved_environment")
        if "approved_environment" in flat
        else ()
    )

    endpoint = _require_str(flat["endpoint"], "endpoint") if "endpoint" in flat else "source-verified"
    if endpoint not in _VALID_ENDPOINTS:
        raise ValueError(
            f"unsupported evidence endpoint {endpoint!r}; expected one of {sorted(_VALID_ENDPOINTS)}"
        )

    selected_claims = (
        _require_str_tuple(flat["selected_claims"], "selected_claims")
        if "selected_claims" in flat
        else ()
    )
    external_assumptions = (
        _require_str_tuple(flat["external_assumptions"], "external_assumptions")
        if "external_assumptions" in flat
        else ()
    )

    return AssurancePolicy(
        preset=preset,
        scope=scope,
        required_properties=required_properties,
        pending_required_goals=pending_required_goals,
        project_added_axioms=project_added_axioms,
        approved_environment=approved_environment,
        endpoint=endpoint,
        selected_claims=selected_claims,
        external_assumptions=external_assumptions,
        foreign_grants=_foreign_grants(flat.get("foreign_grants", [])),
    )


def _node_name(node: object) -> str | None:
    if not isinstance(node, dict):
        return None
    text = node.get("text")
    if isinstance(text, str):
        return text
    inner = node.get("name")
    if isinstance(inner, dict):
        return _node_name(inner)
    return None


def _return_type_name(result_node: object) -> str | None:
    if not isinstance(result_node, dict):
        return None
    if result_node.get("kind") == "type":
        return _node_name(result_node.get("name"))
    return None


def _contains_constructor_pattern(node: object, target_ctors: frozenset[str]) -> bool:
    stack: list[object] = [node]
    while stack:
        current = stack.pop()
        if isinstance(current, dict):
            if current.get("kind") == "constructor_pattern":
                cname = _node_name(current.get("name"))
                if cname in target_ctors:
                    return True
            stack.extend(current.values())
        elif isinstance(current, list):
            stack.extend(current)
    return False


def _is_true_literal(node: object) -> bool:
    return bool(isinstance(node, dict) and node.get("kind") == "bool" and node.get("value") is True)


def _detect_validating_outcome(
    decl: dict[str, object],
    ensures_nodes: tuple[dict[str, object], ...],
) -> str | None:
    if decl.get("kind") != "function" or not ensures_nodes:
        return None
    ret = _return_type_name(decl.get("result"))
    if ret == "Result":
        success_ctor, failure_ctor = "Ok", "Err"
    elif ret == "Option":
        success_ctor, failure_ctor = "Some", "None"
    else:
        return None

    for ens_node in ensures_nodes:
        val = ens_node.get("value")
        if not isinstance(val, dict):
            continue
        val_kind = val.get("kind")
        if val_kind == "match_expression":
            cases = val.get("cases")
            if not isinstance(cases, list):
                continue
            has_success = False
            preserves_failure = False
            for case in cases:
                if not isinstance(case, dict):
                    continue
                pat = case.get("pattern")
                arm_val = case.get("value")
                if _contains_constructor_pattern(pat, frozenset({success_ctor})):
                    has_success = True
                elif (
                    _contains_constructor_pattern(pat, frozenset({failure_ctor}))
                    or (isinstance(pat, dict) and pat.get("kind") == "wildcard_pattern")
                ) and (_is_true_literal(arm_val) or isinstance(arm_val, dict)):
                    preserves_failure = True
            if has_success and preserves_failure:
                return success_ctor
        elif val_kind == "binary":
            op = _node_name(val.get("operator"))
            left = val.get("left")
            if op == "==>" and _contains_constructor_pattern(left, frozenset({success_ctor})):
                return success_ctor
    return None


def _span_tuple(node: Mapping[str, object]) -> tuple[int, int]:
    span = node.get("span")
    if isinstance(span, list) and len(span) == 2 and isinstance(span[0], int) and isinstance(span[1], int):
        return span[0], span[1]
    return 0, 0


def _collect_module_declarations(
    package_name: str,
    module_name: str,
    source: bytes,
    ast: dict[str, object],
) -> tuple[tuple[_ExportedDecl, ...], dict[Site, _SourceDecl]]:
    exports: list[_ExportedDecl] = []
    source_decls: dict[Site, _SourceDecl] = {}
    declarations = ast.get("declarations")
    if not isinstance(declarations, list):
        return (), source_decls

    def visit_decl(decl: dict[str, object], prefix: str = "") -> None:
        modifiers = decl.get("modifiers")
        is_public = isinstance(modifiers, list) and "public" in modifiers
        kind = str(decl.get("kind", ""))
        if kind == "import":
            return
        name_node = decl.get("name")
        if kind == "impl":
            target = _node_name(decl.get("target")) or "Impl"
            iface = _node_name(decl.get("interface")) or "Interface"
            nested = decl.get("declarations")
            if isinstance(nested, list):
                for item in nested:
                    if isinstance(item, dict):
                        visit_decl(item, prefix=f"{target}:{iface}.")
            return
        if not isinstance(name_node, dict) or (raw_name := _node_name(name_node)) is None:
            return
        full_name = f"{prefix}{raw_name}"
        name_site = Site(module_name, *_span_tuple(name_node))
        source_decls[name_site] = _SourceDecl(full_name, decl)
        if kind in {"record", "distinct", "interface"}:
            nested = decl.get("declarations")
            if isinstance(nested, list):
                for item in nested:
                    if isinstance(item, dict):
                        visit_decl(item, prefix=f"{full_name}.")
        if not is_public:
            return
        if kind not in {"function", "definition", "theorem", "lemma", "constant", "property", "record", "distinct"}:
            return
        raw_contracts = decl.get("contracts")
        contracts = raw_contracts if isinstance(raw_contracts, list) else []
        requires_nodes: list[dict[str, object]] = []
        ensures_nodes: list[dict[str, object]] = []
        restores_nodes: list[dict[str, object]] = []
        invariant_nodes: list[dict[str, object]] = []
        has_effects = False
        for item in contracts:
            if not isinstance(item, dict):
                continue
            ckind = item.get("kind")
            if ckind == "effects":
                has_effects = True
            elif ckind == "contract":
                role = item.get("role")
                if role == "requires":
                    requires_nodes.append(item)
                elif role == "ensures":
                    ensures_nodes.append(item)
                elif role == "restores":
                    restores_nodes.append(item)
                elif role == "invariant":
                    invariant_nodes.append(item)
        sig_payload = {
            "kind": kind,
            "name": full_name,
            "result": decl.get("result"),
            "parameters": decl.get("parameters"),
            "contracts": [source[s:e].decode("utf-8", errors="replace") for s, e in (_span_tuple(c) for c in contracts if isinstance(c, dict))],
        }
        exports.append(
            _ExportedDecl(
                package=package_name,
                module=module_name,
                declaration=full_name,
                kind=kind,
                result_type=_return_type_name(decl.get("result")),
                requires_nodes=tuple(requires_nodes),
                has_effects=has_effects,
                ensures_nodes=tuple(ensures_nodes),
                restores_nodes=tuple(restores_nodes),
                invariant_nodes=tuple(invariant_nodes),
                validating_outcome=_detect_validating_outcome(decl, tuple(ensures_nodes)),
                signature_sha256=json_digest(sig_payload),
                decl_span=_span_tuple(decl),
                name_site=name_site,
            )
        )

    for decl in declarations:
        if isinstance(decl, dict):
            visit_decl(decl)
    return tuple(exports), source_decls


def _empty_caller_domain(exp: _ExportedDecl, sites: frozenset[int]) -> int | None:
    if exp.kind not in {"function", "definition", "property"}:
        return None
    for requirement in exp.requires_nodes:
        start, end = _span_tuple(requirement)
        offset = min((site for site in sites if start <= site < end), default=None)
        if offset is not None:
            return offset
    return None


def empty_public_caller_domains(
    package: str, module: str, source: bytes, checked: CheckedElaboration,
) -> dict[str, int]:
    """Locate the first contradictory requirement of each affected public callable."""
    if not checked.empty_caller_domains:
        return {}
    exports, _ = _collect_module_declarations(package, module, source, json.loads(checked.syntax)["ast"])
    return {
        exp.declaration: offset for exp in exports
        if (offset := _empty_caller_domain(exp, checked.empty_caller_domains)) is not None
    }


def _collect_module_imports(ast: dict[str, object]) -> tuple[str, ...]:
    declarations = ast.get("declarations")
    if not isinstance(declarations, list):
        return ()
    imported: list[str] = []
    for decl in declarations:
        if isinstance(decl, dict) and decl.get("kind") == "import":
            name = _node_name(decl.get("name"))
            if name is not None:
                imported.append(name)
    return tuple(imported)


def _collect_name_uses(module: str, ast: dict[str, object]) -> frozenset[tuple[Site, str]]:
    names: set[tuple[Site, str]] = set()
    stack: list[object] = [ast]
    while stack:
        current = stack.pop()
        if isinstance(current, dict):
            kind = current.get("kind")
            if kind == "effects":
                continue
            if kind in {"name", "member", "operator"}:
                ident = current.get("name")
                if isinstance(ident, dict) and (name := _node_name(ident)) is not None:
                    names.add((Site(module, *_span_tuple(ident)), name))
            stack.extend(current.values())
        elif isinstance(current, list):
            stack.extend(current)
    return frozenset(names)


def _declaration_dependencies(
    declarations: Mapping[Site, _SourceDecl],
    navigation: Navigation,
    reachable_mods: Mapping[str, set[str]],
) -> dict[Site, set[Site]]:
    by_name: dict[str, set[Site]] = {}
    for site, declaration in declarations.items():
        by_name.setdefault(declaration.declaration.rsplit(".", 1)[-1], set()).add(site)

    resolved: dict[Site, set[Site]] = {}
    for use, target in navigation.references:
        resolved.setdefault(use, set()).add(target)
    uses_by_module: dict[str, list[Site]] = {}
    for use in sorted(resolved):
        uses_by_module.setdefault(use.module, []).append(use)

    # An interface use can select from the checked implementations in the locked closure.
    implementations: dict[Site, set[Site]] = {}
    for site, declaration in navigation.declarations.items():
        if declaration.implements is not None:
            implementations.setdefault(declaration.implements, set()).add(site)

    dependencies: dict[Site, set[Site]] = {}
    for owner, declaration in declarations.items():
        targets: set[Site] = set()
        start, end = _span_tuple(declaration.syntax)
        uses = uses_by_module.get(owner.module, [])
        first = bisect_left(uses, Site(owner.module, start, start))
        stop = bisect_left(uses, Site(owner.module, end, end), lo=first)
        for use in uses[first:stop]:
            for target in resolved[use]:
                if target in declarations:
                    targets.add(target)
                targets.update(implementations.get(target, ()))
        # Effects clauses bound permitted calls. Follow references in checked implementations and claims.
        # Keep conservative attribution where navigation has no producer for a reference.
        for use, name in _collect_name_uses(owner.module, declaration.syntax):
            if use not in resolved:
                targets.update(site for site in by_name.get(name, ()) if site.module in reachable_mods[owner.module])
        dependencies[owner] = targets & declarations.keys()
    return dependencies


def _foreign_binding(
    item: Mapping[str, object], declarations: Sequence[str], files: Mapping[str, str],
) -> dict[str, str]:
    keys = ("symbol", "abi", "implementation", "clause", "owner")
    if item.keys() != {"name", "kind", "provenance", "declarations", *keys}:
        raise ValueError("expected name, kind, provenance, declarations, symbol, abi, implementation, clause and owner")
    if len(declarations) != 1 or "." not in declarations[0]:
        raise ValueError("requires one fully qualified declaration")
    binding = {key: _require_str(item[key], key) for key in keys}
    implementation = binding["implementation"]
    if implementation not in files or implementation in _ASSUMPTION_INPUT_NAMES:
        raise ValueError("implementation must name a separate locked package input")
    binding["implementation_sha256"] = files[implementation]
    return binding


def _load_package_metadata(
    workspace: Path,
    lock: Mapping[str, object],
) -> tuple[dict[str, str], dict[str, tuple[_DeclaredAssumption, ...]], list[str]]:
    """Read declared package preset hints and external assumptions from locked input files."""
    pkg_presets: dict[str, str] = {}
    pkg_assumptions: dict[str, tuple[_DeclaredAssumption, ...]] = {}
    errors: list[str] = []
    raw_packages = cast("Mapping[str, Mapping[str, object]]", lock["packages"])
    resolved_ws = workspace.resolve(strict=True)
    for pkg_name, entry in sorted(raw_packages.items()):
        revision = str(entry["revision"])
        files_map = cast("Mapping[str, str]", entry["files"])
        declared_list: list[_DeclaredAssumption] = []
        names: set[str] = set()
        base = resolved_ws / pkg_name / revision
        for rel_path in sorted(files_map):
            if rel_path not in _ASSUMPTION_INPUT_NAMES:
                continue
            try:
                raw = packages._read(packages._path(base, rel_path), packages.MAX_INPUT_BYTES)
                if sha256_bytes(raw) != files_map[rel_path]:
                    errors.append(f"package '{pkg_name}' input '{rel_path}': input digest differs from the lock")
                    continue
                source = raw.decode("utf-8")
                data = (tomllib.loads(source) if rel_path.endswith(".toml")
                        else json.loads(source, object_pairs_hook=unique_object))
            except (ValueError, OSError, RecursionError) as error:
                errors.append(f"package '{pkg_name}' input '{rel_path}': {error}")
                continue
            if not isinstance(data, dict):
                errors.append(f"package '{pkg_name}' input '{rel_path}' must be a JSON object")
                continue
            if unknown := set(data) - {"preset", "assumptions"}:
                errors.append(f"package '{pkg_name}' input '{rel_path}' has unsupported fields {sorted(unknown)}")
                continue
            if "preset" in data:
                p_val = data["preset"]
                if not isinstance(p_val, str) or p_val not in _VALID_PRESETS:
                    errors.append(f"package '{pkg_name}' declares invalid preset {p_val!r} in {rel_path}")
                else:
                    pkg_presets[pkg_name] = p_val
            raw_assumptions = data.get("assumptions", [])
            if not isinstance(raw_assumptions, list):
                errors.append(f"package '{pkg_name}' assumptions in {rel_path} must be a list")
                continue
            for item in raw_assumptions:
                if not isinstance(item, dict):
                    errors.append(f"package '{pkg_name}' contains malformed assumption entry in {rel_path}")
                    continue
                name = item.get("name")
                provenance = item.get("provenance")
                kind = item.get("kind", "external")
                decls = item.get("declarations", [])
                if not isinstance(name, str) or not name.strip():
                    errors.append(f"package '{pkg_name}' declares an assumption without a name in {rel_path}")
                    continue
                if not isinstance(provenance, str) or not provenance.strip():
                    errors.append(
                        f"hidden assumption '{name}' in package '{pkg_name}' lacks provenance in {rel_path}"
                    )
                    continue
                if not isinstance(kind, str) or kind not in {*_FOREIGN_KINDS, "environment", "project-axiom"}:
                    errors.append(f"assumption '{name}' in '{pkg_name}' has invalid kind {kind!r}")
                    continue
                if not isinstance(decls, list) or any(not isinstance(d, str) for d in decls):
                    errors.append(f"assumption '{name}' in '{pkg_name}' has invalid declarations filter")
                    continue
                if name in names:
                    errors.append(f"duplicate assumption '{name}' in '{pkg_name}'")
                    continue
                names.add(name)
                binding = None
                if kind in {"native", "callback"}:
                    try:
                        binding = _foreign_binding(item, decls, files_map)
                    except (TypeError, ValueError) as error:
                        errors.append(f"invalid {kind} assumption '{name}' in '{pkg_name}': {error}")
                        continue
                elif set(item) - {"name", "kind", "provenance", "declarations"}:
                    errors.append(f"assumption '{name}' in '{pkg_name}' has unsupported fields")
                    continue
                declared_list.append(
                    _DeclaredAssumption(
                        name=name,
                        provenance=provenance,
                        kind=kind,
                        declarations=tuple(decls),
                        binding=binding,
                    )
                )
        pkg_assumptions[pkg_name] = tuple(declared_list)
    return pkg_presets, pkg_assumptions, errors


def _assumption_selectors(
    module_to_pkg: Mapping[str, str], declarations: Mapping[Site, _SourceDecl],
) -> dict[str, dict[str, set[Site]]]:
    selectors: dict[str, dict[str, set[Site]]] = {}
    for site, declaration in declarations.items():
        name = declaration.declaration
        package_selectors = selectors.setdefault(module_to_pkg[site.module], {})
        for selector in (name, name.rsplit(".", 1)[-1], f"{site.module}.{name}"):
            package_selectors.setdefault(selector, set()).add(site)
    return selectors


def _assumption_sites(
    pkg_name: str, item: _DeclaredAssumption, selectors: Mapping[str, set[Site]],
    declarations: Mapping[Site, _SourceDecl], errors: list[str],
) -> frozenset[Site]:
    sites: set[Site] = set()
    for selector in item.declarations:
        matches = selectors.get(selector)
        if matches is None:
            errors.append(f"assumption '{item.name}' in '{pkg_name}' names unknown declaration '{selector}'")
        elif item.binding is not None and (len(matches) != 1 or any(
            f"{site.module}.{declarations[site].declaration}" != selector
            or declarations[site].syntax.get("kind") not in {"definition", "function"}
            for site in matches
        )):
            errors.append(f"foreign binding '{item.name}' requires one fully qualified callable in '{pkg_name}'")
        else:
            sites.update(matches)
    return frozenset(sites)


def _dependency_paths(
    start_pkg: str,
    target_pkg: str,
    pkg_deps: Mapping[str, Sequence[str]],
) -> tuple[str, ...]:
    return tuple(" -> ".join(route) for route in _routes(start_pkg, target_pkg, pkg_deps))


def _routes(
    start_pkg: str, target_pkg: str, pkg_deps: Mapping[str, Sequence[str]],
) -> tuple[tuple[str, ...], ...]:
    # The [package resolver](packages.py#resolve) rejects cycles. Memoize suffixes so unrelated
    # diamonds cannot multiply the work, and refuse overflow instead of dropping a route.
    @cache
    def visit(node: str) -> tuple[tuple[str, ...], ...]:
        if node == target_pkg:
            return ((node,),)
        paths: list[tuple[str, ...]] = []
        for child in sorted(pkg_deps.get(node, ())):
            suffixes = visit(child)
            if len(paths) + len(suffixes) > _MAX_GRANTS:
                raise ValueError(f"too many dependency paths from {start_pkg} to {target_pkg}")
            paths.extend((node, *suffix) for suffix in suffixes)
        return tuple(paths)

    return visit(start_pkg)


def _is_selected(module_name: str, decl_name: str, selected_claims: tuple[str, ...]) -> bool:
    qualified = f"{module_name}.{decl_name}"
    return any(
        spec in {module_name, qualified} or qualified.startswith(f"{spec}.")
        for spec in selected_claims
    )


def _match_ledger_obligation(
    obligation: solver_ledger.TrustedObligation,
    prefix_to_module: Mapping[str, str],
    exports_by_module: Mapping[str, tuple[_ExportedDecl, ...]],
    source_index: Callable[[str], SourceIndex],
) -> tuple[str, _ExportedDecl | None, str | None]:
    """Identify the owning module and exported declaration (if any) for a ledger axiom."""
    owner_module = ""
    for prefix, mod_name in prefix_to_module.items():
        if obligation.export.startswith(prefix):
            owner_module = mod_name
            break
    if not owner_module:
        return "", None, None
    index = source_index(owner_module)
    tail = obligation.export[len(f"{next(p for p, m in prefix_to_module.items() if m == owner_module)}"):]
    match = re.match(r"d\d+_(.+)$", tail)
    stem = match.group(1) if match is not None else tail
    base_decl = re.sub(r"_(?:ensures_\d+|restores_\d+_[A-Za-z0-9_]+)$", "", stem)
    for exp in exports_by_module.get(owner_module, ()):
        clause_role: str | None = None
        if "_ensures_" in stem and (
            exp.declaration == base_decl
            or exp.declaration.replace(".", "_").replace(":", "_") == base_decl
        ):
            clause_role = "ensures"
        elif "_restores_" in stem and exp.declaration == base_decl:
            clause_role = "restores"
        elif exp.kind in {"theorem", "lemma"} and exp.declaration == base_decl:
            clause_role = exp.kind
        else:
            for c_node in (*exp.ensures_nodes, *exp.restores_nodes, *exp.invariant_nodes):
                start, _ = _span_tuple(c_node)
                if index.line_col(start)[0] == obligation.line:
                    clause_role = str(c_node.get("role", "ensures"))
                    break
            if clause_role is None and exp.kind in {"theorem", "lemma"}:
                d_start, d_end = exp.decl_span
                if index.line_col(d_start)[0] <= obligation.line <= index.line_col(d_end)[0]:
                    clause_role = str(exp.kind)
        if clause_role is not None:
            return owner_module, exp, clause_role
    return owner_module, None, None


def _replay_outputs_in_rocq(
    outputs: Mapping[str, CheckedElaboration],
    *,
    use_cache: bool,
) -> tuple[list[str], dict[str, tuple[solver_ledger.TrustedObligation, ...]]]:
    """Compile each linked unit once, audit exports, then independently check the graph."""
    errors: list[str] = []
    ledgers: dict[str, tuple[solver_ledger.TrustedObligation, ...]] = {}
    batch = rocq_cache.BatchChecker(prefix="holdfast-assurance-replay-")
    try:
        compiler = [*proofenv.rocq_command(), "-q"]
        solver_ledger.check_prover_flags(compiler)
        work_dir = batch.work_dir
        prelude = rocq_cache.prelude_source()
        if solver_ledger.ledger(prelude.decode("utf-8")):
            return ["the shared Gallina prelude has solver-trusted obligations"], ledgers
        rocq_cache.materialize_units(
            work_dir, [(f"{PROOF_PRELUDE}.v", prelude)], compiler=compiler, use_default_cache=use_cache,
        )
        batch.register(PROOF_PRELUDE)
        tasks: dict[str, tuple[str, tuple[str, ...], int]] = {}
        all_allowed_axioms: list[str] = []
        for mod_name, output in outputs.items():
            unit = output.proof_unit
            if unit is None:
                return [f"module '{mod_name}' has no linked proof unit"], ledgers
            ledgers[mod_name] = ledger = solver_ledger.ledger(output.gallina)
            all_allowed_axioms.extend(f"{unit.name}.{unit.module}.{entry.axiom}" for entry in ledger)
            exports = solver_ledger.math_exports(output.gallina)
            unit_text = output.gallina
            if exports:
                unit_text += "\nSet Printing All.\n" + "".join(
                    f"Print Assumptions {unit.module}.{exp}.\n" for exp in exports
                )
            (work_dir / f"{unit.name}.v").write_text(unit_text, encoding="utf-8", newline="\n")
            tasks[mod_name] = (unit.name, unit.dependencies, len(exports))
            batch.register(unit.name)

        def compile_unit(
            mod_name: str, stem: str, parents: tuple[Future[tuple[str, str | None]], ...],
        ) -> tuple[str, str | None]:
            if any(parent.result()[1] is not None for parent in parents):
                return "", f"proof dependency failed for module '{mod_name}'"
            compiled = rocq_cache.compile_cached_unit(
                work_dir,
                f"{stem}.v",
                compiler=compiler,
                timeout=180,
                use_default_cache=use_cache,
            )
            if compiled.returncode != 0:
                detail = (compiled.stderr or compiled.stdout).strip()
                return "", f"Rocq compilation failed for module '{mod_name}': {detail[-1000:]}"
            return compiled.stdout, None

        workers = inner_worker_budget(max(1, len(tasks)))
        compiled_units: dict[str, Future[tuple[str, str | None]]] = {}
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for mod_name, (stem, dependencies, _) in tasks.items():
                compiled_units[mod_name] = pool.submit(
                    compile_unit, mod_name, stem, tuple(compiled_units[dependency] for dependency in dependencies),
                )
        audit_reports: list[tuple[str, int]] = []
        for mod_name, future in compiled_units.items():
            report, error = future.result()
            if error is None:
                audit_reports.append((report, tasks[mod_name][2]))
            else:
                errors.append(error)
        if not errors:
            try:
                solver_ledger.audit_linked(audit_reports, all_allowed_axioms)
                rocq_cache.check_kernel(
                    work_dir,
                    batch.units,
                    timeout=180,
                    allowed_axioms=all_allowed_axioms,
                    use_cache=use_cache,
                )
            except (RuntimeError, ValueError) as err:
                errors.append(f"Rocq proof graph audit failed: {err}")
    except (OSError, RuntimeError, SystemExit, ValueError, subprocess.TimeoutExpired) as err:
        errors.append(f"Rocq proof graph preparation failed: {err}")
    finally:
        batch.close()
    return errors, ledgers


def _check_flag_only_downgrade(
    previous_report: Mapping[str, object],
    policy: AssurancePolicy,
    lock_sha256: str,
    current_contract_sigs: set[tuple[str, str, str]],
) -> list[str]:
    violations: list[str] = []
    prev_preset_raw = previous_report.get("preset")
    if not isinstance(prev_preset_raw, str) or prev_preset_raw not in _PRESET_RANK:
        return violations
    prev_claims_raw = previous_report.get("claims")
    prev_claims = prev_claims_raw if isinstance(prev_claims_raw, list) else []
    prev_contract_claims = [
        c
        for c in prev_claims
        if isinstance(c, Mapping) and c.get("clause_role") in _CONTRACT_CLAUSE_ROLES
    ]
    prev_unestablished = [
        c
        for c in prev_contract_claims
        if c.get("status") == "unestablished"
    ]
    prev_lock = previous_report.get("lock_sha256")
    same_lock = prev_lock == lock_sha256

    if prev_preset_raw in {"complete", "contracted"} and policy.preset == "safe":
        prev_keys = {
            (str(c.get("module", "")), str(c.get("declaration", "")), str(c.get("clause_role", "")))
            for c in prev_contract_claims
        }
        if same_lock or (prev_keys and prev_keys <= current_contract_sigs):
            violations.append(
                f"flag-only downgrade refused: cannot switch from '{prev_preset_raw}' to 'safe' "
                "without an explicit source/lock contract change"
            )
    elif _PRESET_RANK[policy.preset] < _PRESET_RANK[prev_preset_raw] and same_lock:
        violations.append(
            f"flag-only downgrade refused: cannot weaken preset from '{prev_preset_raw}' to "
            f"'{policy.preset}' without changing the locked package sources"
        )
    if prev_unestablished and same_lock and policy.to_dict() != previous_report.get("policy"):
        violations.append(
            "flag-only downgrade refused: cannot weaken or drop an unestablished exported clause "
            "via policy flags alone"
        )
    return violations


def evaluate_package_assurance(
    root: Path,
    workspace: Path,
    lock_path: Path,
    policy: AssurancePolicy,
    *,
    replay: bool = False,
    use_replay_cache: bool = True,
    previous_report: Mapping[str, object] | None = None,
    show: str | None = None,
) -> AssuranceReport:
    """Evaluate a locked HoldFast package closure under the given assurance policy."""
    if show is not None and not replay:
        raise ValueError("statement review requires --replay")
    raw_lock, lock_obj, root_pkg, root_rev = packages.read_lock(lock_path)
    lock_sha256 = sha256_bytes(raw_lock)

    with parser.cached_build(root) as compiled:
        closure = packages.resolve(
            workspace,
            root_pkg,
            root_rev,
            packages._producer(root, compiled),
            locked=lock_obj,
        )
        parsed_asts: dict[str, dict[str, object]] = {}
        parsed_modules: dict[str, Mapping[str, object]] = {}
        for mod_name, source in closure.sources.items():
            parsed = parser.parse_source(compiled, source, surface=True)
            ast_raw = parsed["ast"]
            if not isinstance(ast_raw, dict):
                raise TypeError(f"expected parsed AST table for module '{mod_name}'")
            parsed_modules[mod_name] = parsed
            parsed_asts[mod_name] = dict(ast_raw)

    closure_sha256 = json_digest({
        "root": closure.lock["root"],
        "packages": closure.lock["packages"],
        "producer": closure.lock["producer"],
    })
    raw_packages = cast("Mapping[str, Mapping[str, object]]", closure.lock["packages"])

    module_to_pkg: dict[str, str] = {}
    pkg_deps: dict[str, list[str]] = {}
    dependency_edges: list[dict[str, object]] = []
    for pkg_name, pkg_entry in sorted(raw_packages.items()):
        for mod_name in packages.module_names(pkg_entry):
            module_to_pkg[mod_name] = pkg_name
        deps = cast("Mapping[str, str]", pkg_entry["dependencies"])
        pkg_deps[pkg_name] = sorted(deps)
        for dep_name, dep_rev in sorted(deps.items()):
            dependency_edges.append({
                "from": pkg_name,
                "to": dep_name,
                "revision": dep_rev,
                "kind": "package-dependency",
            })

    exports_by_module: dict[str, tuple[_ExportedDecl, ...]] = {}
    declarations: dict[Site, _SourceDecl] = {}
    mod_imports: dict[str, tuple[str, ...]] = {}
    for mod_name, ast in parsed_asts.items():
        exports, module_declarations = _collect_module_declarations(
            module_to_pkg[mod_name], mod_name, closure.sources[mod_name], ast
        )
        exports_by_module[mod_name] = exports
        declarations.update(module_declarations)
        mod_imports[mod_name] = _collect_module_imports(ast)

    # Package-wide assumptions follow imports, including unused imports.
    reachable_mods: dict[str, set[str]] = {}
    for mod_name in parsed_asts:
        seen: set[str] = {mod_name}
        stack = list(mod_imports[mod_name])
        while stack:
            dep_mod = stack.pop()
            if dep_mod not in seen:
                seen.add(dep_mod)
                stack.extend(mod_imports.get(dep_mod, ()))
        reachable_mods[mod_name] = seen

    pkg_presets, pkg_assumptions, metadata_errors = _load_package_metadata(workspace, closure.lock)
    violations: list[str] = list(metadata_errors)
    endpoint_error = None
    missing_properties: list[str] = []
    if policy.endpoint != "source-verified":
        endpoint_error = (
            f"missing evidence for endpoint '{policy.endpoint}': "
            "locked package assurance supports only 'source-verified' evidence"
        )
        violations.append(endpoint_error)
    else:
        missing_properties = sorted(set(policy.required_properties) - _SOURCE_PROPERTIES)
        violations.extend(f"missing source evidence producer for required property '{prop}'" for prop in missing_properties)

    current_contract_sigs: set[tuple[str, str, str]] = set()
    for mod_exports in exports_by_module.values():
        for exp in mod_exports:
            for node in exp.ensures_nodes:
                current_contract_sigs.add((exp.module, exp.declaration, str(node.get("role", "ensures"))))
            for _node in exp.restores_nodes:
                current_contract_sigs.add((exp.module, exp.declaration, "restores"))
            for _node in exp.invariant_nodes:
                current_contract_sigs.add((exp.module, exp.declaration, "invariant"))
            if exp.kind in {"theorem", "lemma"}:
                current_contract_sigs.add((exp.module, exp.declaration, exp.kind))

    if previous_report is not None:
        violations.extend(
            _check_flag_only_downgrade(previous_report, policy, lock_sha256, current_contract_sigs)
        )

    if policy.preset == "complete" and policy.pending_required_goals != "reject":
        violations.append("complete preset requires pending_required_goals = 'reject'")

    navigation = Navigation()
    outputs: dict[str, CheckedElaboration] = {}
    elaboration_error: str | None = None
    try:
        _, _, outputs = packages.checked_modules(
            root, workspace, lock_path, closure=closure, parsed_modules=parsed_modules, linked_proofs=True,
            navigation=navigation,
        )
    except OpenGoalsError as err:
        elaboration_error = f"open typed hole refuses package acceptance: {err.message}"
        violations.append(elaboration_error)
    except AssertionGoalError as err:
        elaboration_error = (
            f"unresolved assertion goal refuses package acceptance: expected {err.goal.expected}"
        )
        violations.append(elaboration_error)
    except HoldFastError as err:
        elaboration_error = f"elaboration error: {err.message}"
        violations.append(elaboration_error)

    ledgers_by_module: dict[str, tuple[solver_ledger.TrustedObligation, ...]] = {}
    replay_error: str | None = None
    kernel_checked = False
    if outputs:
        if replay:
            replay_errors, ledgers_by_module = _replay_outputs_in_rocq(outputs, use_cache=use_replay_cache)
            violations.extend(replay_errors)
            replay_error = next(iter(replay_errors), None)
            kernel_checked = replay_error is None
        else:
            for mod_name, output in outputs.items():
                try:
                    ledgers_by_module[mod_name] = solver_ledger.ledger(output.gallina)
                except ValueError as err:
                    replay_error = f"Gallina ledger audit failed for '{mod_name}': {err}"
                    violations.append(replay_error)

    prefix_to_module = {
        f"holdfast_m{closure.scopes[m].instance}_{m.encode('ascii').hex()}_": m
        for m in closure.sources
    }

    @cache
    def source_index(module: str) -> SourceIndex:
        return SourceIndex(closure.sources[module])

    # Map every ledgered solver-trust obligation to its owning module and declaration.
    unestablished_clauses: dict[tuple[str, str, str], list[solver_ledger.TrustedObligation]] = {}
    internal_solver_axioms: dict[str, list[solver_ledger.TrustedObligation]] = {}
    for mod_name, entries in ledgers_by_module.items():
        for entry in entries:
            owner_mod, exp, clause_role = _match_ledger_obligation(
                entry, prefix_to_module, exports_by_module, source_index
            )
            if not owner_mod:
                owner_mod = mod_name
            if exp is not None and clause_role is not None:
                key = (owner_mod, exp.declaration, clause_role)
                bucket = unestablished_clauses.setdefault(key, [])
                if entry not in bucket:
                    bucket.append(entry)
            else:
                owner_pkg = module_to_pkg[owner_mod]
                bucket = internal_solver_axioms.setdefault(owner_pkg, [])
                if entry not in bucket:
                    bucket.append(entry)

    for (owner_mod, decl_name, clause_role), entries in sorted(unestablished_clauses.items()):
        axiom_names = ", ".join(entry.axiom for entry in entries)
        violations.append(
            f"unestablished exported {clause_role} on '{owner_mod}.{decl_name}' "
            f"(discharged by untrusted solver axiom {axiom_names}); refused under '{policy.preset}'"
        )

    # Validate package-declared external/environment assumptions and internal solver axioms.
    before_assumption_checks = len(violations)
    selectors = _assumption_selectors(module_to_pkg, declarations)
    declared_by_package: dict[str, list[tuple[str, frozenset[Site]]]] = {}
    remaining_grants = set(policy.foreign_grants)
    foreign_requirements: list[dict[str, object]] = []
    for pkg_name, declared_items in sorted(pkg_assumptions.items()):
        if not declared_items:
            continue
        routes = _routes(root_pkg, pkg_name, pkg_deps)
        path_desc = " -> ".join(routes[0])
        for item in declared_items:
            sites = _assumption_sites(pkg_name, item, selectors.get(pkg_name, {}), declarations, violations)
            in_env = item.name in policy.approved_environment or item.provenance in policy.approved_environment
            in_ext = item.name in policy.external_assumptions or item.provenance in policy.external_assumptions
            if item.kind in _FOREIGN_KINDS:
                if len(foreign_requirements) + len(routes) > _MAX_GRANTS:
                    raise ValueError("too many foreign grant requirements")
                for route in routes:
                    grant = ForeignGrant(route, item.kind, item.name, str(raw_packages[pkg_name]["instance"]))
                    approved = grant in remaining_grants
                    foreign_requirements.append({
                        "grant": grant.to_dict(), "approved": approved, "provenance": item.provenance,
                        "declarations": [f"{site.module}.{declarations[site].declaration}" for site in sorted(sites)],
                        **(item.binding or {}),
                    })
                    if approved:
                        remaining_grants.remove(grant)
                    else:
                        violations.append(f"unapproved {grant.describe()}")
            if item.kind == "project-axiom" or item.provenance == "project-axiom":
                if policy.project_added_axioms == "reject" and not in_env:
                    violations.append(
                        f"project-added axiom '{item.name}' in '{pkg_name}' (path: {path_desc}) "
                        "is rejected by policy"
                    )
                    continue
                if not (in_env or in_ext):
                    violations.append(
                        f"unapproved axiom '{item.name}' in '{pkg_name}' (provenance '{item.provenance}') "
                        f"via {path_desc}"
                    )
                    continue
            elif item.kind not in _FOREIGN_KINDS and not (in_env or in_ext):
                violations.append(
                    f"unapproved external assumption '{item.name}' in '{pkg_name}' "
                    f"(provenance '{item.provenance}') via {path_desc}"
                )
                continue
            if not item.declarations or sites:
                declared_by_package.setdefault(pkg_name, []).append((item.name, sites))

    violations.extend(f"unused or stale grant for {grant.describe()}" for grant in sorted(remaining_grants))

    for owner_pkg, solver_entries in sorted(internal_solver_axioms.items()):
        paths_from_root = _dependency_paths(root_pkg, owner_pkg, pkg_deps)
        path_desc = paths_from_root[0] if paths_from_root else owner_pkg
        for entry in solver_entries:
            in_env = entry.axiom in policy.approved_environment
            in_ext = entry.axiom in policy.external_assumptions
            if policy.preset == "complete" and policy.project_added_axioms == "reject" and not in_env:
                violations.append(
                    f"complete policy rejects solver/project axiom '{entry.axiom}' in '{owner_pkg}' "
                    f"(path: {path_desc})"
                )
                continue
            if policy.project_added_axioms == "reject" and not in_env:
                violations.append(
                    f"policy rejects project-added solver axiom '{entry.axiom}' in '{owner_pkg}' "
                    f"(path: {path_desc})"
                )
                continue
            if not (in_env or in_ext):
                violations.append(
                    f"hidden solver assumption '{entry.axiom}' in '{owner_pkg}' (path: {path_desc}) "
                    "is outside approved_environment and external_assumptions"
                )
                continue
            declared_by_package.setdefault(owner_pkg, []).append((entry.axiom, frozenset()))

    trust_error = next(iter(violations[before_assumption_checks:]), None)
    if metadata_errors:
        trust_error = metadata_errors[0]

    policy_dict = policy.to_dict()
    policy_sha256 = json_digest(policy_dict)

    @cache
    def module_digests(module: str) -> tuple[str, str]:
        output = outputs.get(module)
        if output is None:
            return sha256_bytes(closure.sources[module]), ""
        return output.source_sha256, sha256_bytes(output.gallina.encode("utf-8"))

    def claim_binding(exp: _ExportedDecl, clause_role: str) -> str:
        source_sha, gallina_sha = module_digests(exp.module)
        return json_digest({
            "lock_sha256": lock_sha256,
            "closure_sha256": closure_sha256,
            "package_instance": closure.scopes[exp.module].instance,
            "source_sha256": source_sha,
            "gallina_sha256": gallina_sha,
            "kernel_checked": kernel_checked,
            "engine_sha256": _ENGINE_SHA256,
            "policy_sha256": policy_sha256,
            "endpoint": policy.endpoint,
            "package": exp.package,
            "module": exp.module,
            "declaration": exp.declaration,
            "clause_role": clause_role,
            "signature_sha256": exp.signature_sha256,
        })

    scoped_assumptions = any(item.declarations for items in pkg_assumptions.values() for item in items)
    dependencies = _declaration_dependencies(declarations, navigation, reachable_mods) if scoped_assumptions else {}

    def propagated_assumptions(exp: _ExportedDecl) -> tuple[tuple[str, ...], tuple[str, ...]]:
        found_assumptions: list[str] = []
        found_paths: list[str] = []
        seen: set[Site] = set()
        pending = [exp.name_site]
        while pending:
            site = pending.pop()
            if site in seen:
                continue
            seen.add(site)
            pending.extend(dependencies.get(site, ()))
        imported_packages = {module_to_pkg[m] for m in reachable_mods[exp.module] if m in module_to_pkg}
        for dep_pkg in sorted(imported_packages | {module_to_pkg[site.module] for site in seen}):
            for assumption_name, sites in declared_by_package.get(dep_pkg, ()):
                if sites and seen.isdisjoint(sites):
                    continue
                if assumption_name not in found_assumptions:
                    found_assumptions.append(assumption_name)
                for path_str in _dependency_paths(exp.package, dep_pkg, pkg_deps):
                    if path_str not in found_paths:
                        found_paths.append(path_str)
        return tuple(found_assumptions), tuple(found_paths)

    claims: list[ClaimRecord] = []
    missing_coverage: list[str] = []
    missing_replay = "exported proof requires Rocq and rocqchk replay (--replay)"

    for mod_name in closure.sources:
        output = outputs.get(mod_name)
        empty_domains = output.empty_caller_domains if output is not None and policy.preset == "complete" else frozenset()
        for exp in exports_by_module.get(mod_name, ()):
            clause_roles: list[str] = []
            if exp.kind in {"theorem", "lemma"}:
                clause_roles.append(exp.kind)
            elif exp.ensures_nodes:
                clause_roles.append("ensures")
            if exp.restores_nodes:
                clause_roles.append("restores")
            if exp.invariant_nodes:
                clause_roles.append("invariant")
            assumptions, assumption_paths = propagated_assumptions(exp)

            claim_error = endpoint_error or replay_error or trust_error
            if output is None:
                claim_error = elaboration_error or "checked frontend output is missing"
            if empty_domains and (offset := _empty_caller_domain(exp, empty_domains)) is not None:
                line, _ = source_index(mod_name).line_col(offset)
                claim_error = f"{mod_name}:{line}: public callable '{exp.declaration}' has an empty caller domain"
                violations.append(claim_error)
            if claim_error is not None:
                claims.extend(
                    ClaimRecord(
                        package=exp.package,
                        module=exp.module,
                        declaration=exp.declaration,
                        clause_role=role,
                        status="unestablished",
                        endpoint=policy.endpoint,
                        assumptions=assumptions,
                        assumption_paths=assumption_paths,
                        establishing_outcome=None,
                        binding_sha256=claim_binding(exp, role),
                        reason=claim_error,
                    )
                    for role in clause_roles or ["baseline"]
                )
                continue

            if clause_roles:
                for role in clause_roles:
                    role_binding = claim_binding(exp, role)
                    if (exp.module, exp.declaration, role) in unestablished_clauses:
                        entries = unestablished_clauses[(exp.module, exp.declaration, role)]
                        claims.append(
                            ClaimRecord(
                                package=exp.package,
                                module=exp.module,
                                declaration=exp.declaration,
                                clause_role=role,
                                status="unestablished",
                                endpoint=policy.endpoint,
                                assumptions=tuple(e.axiom for e in entries),
                                assumption_paths=(),
                                establishing_outcome=None,
                                binding_sha256=role_binding,
                                reason=f"unproved exported {role}: {entries[0].reason}",
                            )
                        )
                    elif not kernel_checked:
                        violations.append(missing_replay)
                        claims.append(
                            ClaimRecord(
                                package=exp.package,
                                module=exp.module,
                                declaration=exp.declaration,
                                clause_role=role,
                                status="unestablished",
                                endpoint=policy.endpoint,
                                assumptions=assumptions,
                                assumption_paths=assumption_paths,
                                establishing_outcome=None,
                                binding_sha256=role_binding,
                                reason=missing_replay,
                            )
                        )
                    elif role == "ensures" and exp.validating_outcome is not None:
                        status: ClaimStatus = "conditional" if assumptions else "checked-on-success"
                        claims.append(
                            ClaimRecord(
                                package=exp.package,
                                module=exp.module,
                                declaration=exp.declaration,
                                clause_role=role,
                                status=status,
                                endpoint=policy.endpoint,
                                assumptions=assumptions,
                                assumption_paths=assumption_paths,
                                establishing_outcome=exp.validating_outcome,
                                binding_sha256=role_binding,
                                reason=(
                                    f"validating wrapper proves {exp.validating_outcome} branch; "
                                    "failure branch and effects preserved"
                                ),
                            )
                        )
                    elif assumptions:
                        claims.append(
                            ClaimRecord(
                                package=exp.package,
                                module=exp.module,
                                declaration=exp.declaration,
                                clause_role=role,
                                status="conditional",
                                endpoint=policy.endpoint,
                                assumptions=assumptions,
                                assumption_paths=assumption_paths,
                                establishing_outcome="conditional-proof",
                                binding_sha256=role_binding,
                                reason=f"discharged conditionally on {', '.join(assumptions)}",
                            )
                        )
                    else:
                        claims.append(
                            ClaimRecord(
                                package=exp.package,
                                module=exp.module,
                                declaration=exp.declaration,
                                clause_role=role,
                                status="established",
                                endpoint=policy.endpoint,
                                assumptions=(),
                                assumption_paths=(),
                                establishing_outcome="kernel-proof",
                                binding_sha256=role_binding,
                                reason="discharged by kernel-checked proof",
                            )
                        )
                continue

            # No explicit ensures/invariant/theorem contract: check contracted/complete requirements.
            binding = claim_binding(exp, "baseline")
            is_callable = exp.kind in {"function", "definition"}
            selected_missing = (
                policy.preset == "contracted"
                and is_callable
                and _is_selected(exp.module, exp.declaration, policy.selected_claims)
            )
            functional_missing = is_callable and "functional" in policy.required_properties
            pkg_hint = pkg_presets.get(exp.package)
            mixed_safe_missing = (
                policy.preset == "complete"
                and pkg_hint == "safe"
                and is_callable
                and not assumptions
            )
            if selected_missing or functional_missing or mixed_safe_missing:
                if selected_missing:
                    reason = (
                        f"contracted policy requires explicit contract on selected declaration "
                        f"'{exp.module}.{exp.declaration}'"
                    )
                else:
                    reason = (
                        f"{policy.preset} policy requires functional contract/evidence on reachable "
                        f"declaration '{exp.module}.{exp.declaration}' (package '{exp.package}' "
                        f"preset={pkg_hint or 'uncontracted'})"
                    )
                violations.append(reason)
                missing_coverage.append(f"{exp.module}.{exp.declaration}")
                claims.append(
                    ClaimRecord(
                        package=exp.package,
                        module=exp.module,
                        declaration=exp.declaration,
                        clause_role="baseline",
                        status="unestablished",
                        endpoint=policy.endpoint,
                        assumptions=assumptions,
                        assumption_paths=assumption_paths,
                        establishing_outcome=None,
                        binding_sha256=binding,
                        reason=reason,
                    )
                )
            elif assumptions:
                claims.append(
                    ClaimRecord(
                        package=exp.package,
                        module=exp.module,
                        declaration=exp.declaration,
                        clause_role="baseline",
                        status="conditional",
                        endpoint=policy.endpoint,
                        assumptions=assumptions,
                        assumption_paths=assumption_paths,
                        establishing_outcome="baseline-safety",
                        binding_sha256=binding,
                        reason=f"baseline safety conditional on {', '.join(assumptions)}",
                    )
                )
            else:
                claims.append(
                    ClaimRecord(
                        package=exp.package,
                        module=exp.module,
                        declaration=exp.declaration,
                        clause_role="baseline",
                        status="established",
                        endpoint=policy.endpoint,
                        assumptions=(),
                        assumption_paths=(),
                        establishing_outcome="baseline-safety",
                        binding_sha256=binding,
                        reason="baseline type, ownership, and effect safety established",
                    )
                )

    if policy.preset == "contracted" and policy.selected_claims:
        known_targets = {
            f"{exp.module}.{exp.declaration}"
            for mod_exps in exports_by_module.values()
            for exp in mod_exps
        }
        known_modules = set(closure.sources)
        violations.extend(
            f"selected claim target '{spec}' not found in locked package closure"
            for spec in policy.selected_claims
            if spec not in known_modules and not any(t == spec or t.startswith(f"{spec}.") for t in known_targets)
        )

    # Build coverage matrix summary over reachable modules, dependencies, and assumptions.
    counts: dict[str, int] = {
        "established": 0,
        "checked-on-success": 0,
        "conditional": 0,
        "unestablished": 0,
    }
    all_assumptions: set[str] = set()
    all_paths: set[str] = set()
    per_module: dict[str, dict[str, object]] = {}
    for mod_name in sorted(closure.sources):
        mod_claims = [c for c in claims if c.module == mod_name]
        mod_counts: dict[str, int] = dict.fromkeys(counts, 0)
        mod_assumptions: set[str] = set()
        for c in mod_claims:
            counts[c.status] += 1
            mod_counts[c.status] += 1
            all_assumptions.update(c.assumptions)
            mod_assumptions.update(c.assumptions)
            all_paths.update(c.assumption_paths)
        per_module[mod_name] = {
            "package": module_to_pkg[mod_name],
            "instance": closure.scopes[mod_name].instance,
            "claims_total": len(mod_claims),
            "by_status": mod_counts,
            "assumptions": sorted(mod_assumptions),
            "effects_checked": mod_name in outputs,
        }

    coverage: dict[str, object] = {
        "preset": policy.preset,
        "endpoint": policy.endpoint,
        "required_properties": list(policy.required_properties),
        "missing_property_evidence": missing_properties,
        "kernel_checked": kernel_checked,
        "reachable_packages": sorted(raw_packages),
        "reachable_modules": sorted(closure.sources),
        "claim_counts": counts,
        "assumptions": sorted(all_assumptions),
        "assumption_paths": sorted(all_paths),
        "foreign_requirements": foreign_requirements,
        "modules": per_module,
        "missing_coverage": sorted(set(missing_coverage)),
    }

    if outputs:
        from toolchain import statement_review

        try:
            view = statement_review.inspect(outputs, navigation, show if kernel_checked else None)
        except ValueError as exc:
            violations.append(str(exc))
        else:
            if view is not None:
                view["assumptions"] = sorted({assumption for claim in claims
                                               if f"{claim.module}.{claim.declaration}" == show
                                               for assumption in claim.assumptions})
                coverage["statement_review"] = view
    has_unestablished = any(c.status == "unestablished" for c in claims)
    dedup_violations = tuple(dict.fromkeys(violations))
    status: ReportStatus = "refused" if (dedup_violations or has_unestablished) else "accepted"
    if replay:
        packages.recheck_locked_inputs(root, workspace, lock_path, raw_lock)

    return AssuranceReport(
        status=status,
        preset=policy.preset,
        endpoint=policy.endpoint,
        lock_sha256=lock_sha256,
        closure_sha256=closure_sha256,
        claims=tuple(claims),
        violations=dedup_violations,
        coverage=coverage,
        dependency_edges=tuple(dependency_edges),
        policy=policy_dict,
    )


def verify_evidence_freshness(
    report_dict: Mapping[str, object],
    current_lock_sha256: str,
    current_closure_sha256: str,
    policy: AssurancePolicy,
) -> tuple[bool, str]:
    """Check the retained report's bindings and integrity without reconstructing claims."""
    if report_dict.get("status") != "accepted":
        return False, "stale or unestablished evidence: prior report was not accepted"
    if report_dict.get("engine_sha256") != _ENGINE_SHA256:
        return False, "stale evidence: assurance engine changed"
    if report_dict.get("lock_sha256") != current_lock_sha256:
        return False, "stale evidence: package lock digest changed"
    if report_dict.get("closure_sha256") != current_closure_sha256:
        return False, "stale evidence: dependency closure digest changed"
    if report_dict.get("preset") != policy.preset:
        return False, "stale evidence: assurance preset changed"
    if report_dict.get("endpoint") != policy.endpoint:
        return False, "stale evidence: evidence endpoint changed"
    prior_policy = report_dict.get("policy")
    if not isinstance(prior_policy, Mapping) or dict(prior_policy) != policy.to_dict():
        return False, "stale evidence: assurance policy configuration changed"
    raw_claims = report_dict.get("claims")
    if not isinstance(raw_claims, list) or any(
        not isinstance(item, Mapping) or item.get("status") not in ("established", "checked-on-success", "conditional")
        for item in raw_claims
    ):
        return False, "missing or unestablished claims invalidate evidence freshness"
    if report_dict.get("claims_sha256") != json_digest(raw_claims):
        return False, "stale evidence: claim records changed"
    return True, "evidence is fresh and bound to current lock, closure, policy, and endpoint"


def read_assurance_report(path: Path) -> Mapping[str, object]:
    """Read a bounded assurance publication with unique JSON fields."""
    raw = packages._read(path, packages.MAX_GENERATED_BYTES)
    if exceeds_nesting(raw, 32):
        raise ValueError("package assurance report exceeds the JSON nesting limit")
    return _require_mapping(json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object), "assurance report")


def verify_package_assurance(
    root: Path,
    workspace: Path,
    lock_path: Path,
    policy: AssurancePolicy,
    retained_report: Mapping[str, object],
) -> AssuranceReport:
    """Reconstruct and cold-replay a locked package's published assurance inventory."""
    coverage = retained_report.get("coverage")
    view = coverage.get("statement_review") if isinstance(coverage, dict) else None
    subject = view.get("subject") if isinstance(view, dict) else None
    report = evaluate_package_assurance(root, workspace, lock_path, policy, replay=True, use_replay_cache=False,
                                        show=subject if isinstance(subject, str) else None)
    if report.status != "accepted":
        raise ValueError("package assurance replay refused: " + "; ".join(report.violations))
    fresh, reason = verify_evidence_freshness(retained_report, report.lock_sha256, report.closure_sha256, policy)
    if not fresh:
        raise ValueError(reason)
    if canonical_bytes(dict(retained_report)) != canonical_bytes(report.to_dict()):
        retained_claims = cast("list[Mapping[str, object]]", retained_report["claims"])
        retained_subjects = {
            (str(claim.get("module")), str(claim.get("declaration")), str(claim.get("clause_role")))
            for claim in retained_claims
        }
        for claim in report.claims:
            if (claim.module, claim.declaration, claim.clause_role) not in retained_subjects:
                raise ValueError(
                    f"published package assurance is missing claim '{claim.module}.{claim.declaration}' "
                    f"({claim.clause_role})"
                )
        raise ValueError("published package assurance differs from the cold-replayed report")
    return report


def licenses_optimization(claim: ClaimRecord, current_binding_sha256: str) -> bool:
    """Return True only when an established claim matches the active exact build binding."""
    if not current_binding_sha256:
        return False
    return (
        claim.status == "established"
        and claim.establishing_outcome == "kernel-proof"
        and claim.binding_sha256 == current_binding_sha256
    )


def format_declaration_evidence(claim: ClaimRecord) -> str:
    """Format evidence-beside-declaration comment text for any of the four claim statuses."""
    label = _STATUS_LABEL[claim.status]
    parts = [
        f"// Evidence: {label}",
        f"subject: {claim.module}.{claim.declaration} ({claim.clause_role})",
        f"endpoint: {claim.endpoint}",
        f"build: {claim.binding_sha256[:12]}",
    ]
    if claim.status == "checked-on-success":
        outcome = claim.establishing_outcome or "success"
        parts.append(f"outcome: {outcome}")
        parts.append("assumptions: failure branch and effects remain in interface")
    elif claim.status == "conditional":
        assumptions_text = ", ".join(claim.assumptions) if claim.assumptions else "external"
        parts.append(f"assumptions: {assumptions_text}")
        if claim.assumption_paths:
            parts.append(f"paths: {', '.join(claim.assumption_paths)}")
    elif claim.status == "established":
        assumptions_text = ", ".join(claim.assumptions) if claim.assumptions else "none"
        parts.append(f"assumptions: {assumptions_text}")
    else:
        parts.append(f"reason: {claim.reason}")
    return "; ".join(parts) + "."
