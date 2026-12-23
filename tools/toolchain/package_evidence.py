# SPDX-License-Identifier: Apache-2.0
"""Compare locked HoldFast package closures for contract, assumption, and replay evidence."""

import json
import re
import subprocess
from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from toolchain import (
    assurance_presets,
    contract_diff,
    elaborate,
    packages,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
    theorem_matching,
)
from toolchain.ast import HoldFastError, position
from toolchain.elaborate_types import CheckedElaboration, GallinaOrigin, Node, PackageScope
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.package_navigation import Navigation, Site
from toolchain.parser import Json
from toolchain.surface_syntax import strip_spans

type Object = dict[str, object]

_VALID_ENDPOINTS = ("source-verified",)
_EMISSION_PREFIX_RE = re.compile(r"^holdfast_m[0-9a-f]+(?:_[0-9a-f]+)?_(?:d\d+_)?")
_EMISSION_OWNER_RE = re.compile(r"^holdfast_m(?P<instance>[0-9a-f]+)_(?P<mod_hex>[0-9a-f]+)_")
_MODULE_NAME_RE = re.compile(r"^Module ([^\s.]+)\.$", re.MULTILINE)
_OPAQUE_RE = re.compile(r"^Opaque (\w+)\.$", re.MULTILINE)
_ASSUMPTION_NAME_RE = re.compile(r"^(?P<name>[A-Za-z_][A-Za-z0-9_'.]*) :")
_TEMPLATE_DEF_RE = re.compile(r"\{def:([A-Za-z0-9_]+)\}")
_THEOREM_DEFINITION_RE = re.compile(r"^Definition (\w+) : ([^\n]+) :=$", re.MULTILINE)
_POSTCONDITION_REF_RE = re.compile(r"\b(?P<callable>holdfast_m\w+)_ensures_(?P<index>[0-9]+)\b")
_THEOREM_MATCH_LIMIT = 32

_RETAINED_CONTRACT = """module Reading.Contract;

public definition bool Accepted(bool result) => result;
"""
_RETAINED_CALLER = """module Reading.Caller;

import Reading.Contract as Spec;

public definition bool Observe<Sample>(Fn(Sample value) -> bool read, Sample value) => read(value);

public lemma Forward<Sample>(Fn(Sample value) -> bool read, Sample value, type[Eq<bool>(Spec.Accepted(read(value)), true)] evidence)
    ensures Spec.Accepted(Observe(read, value)) == true
    proof
    {
        assert Spec.Accepted(Observe(read, value)) == true by evidence;
    }
"""
_RETAINED_PROVIDER = """module Reading.Provider;

import Reading.Contract as Spec;

public record Item({fields});

public definition bool Read(Item value) => {read};

public lemma Conforms(Item value)
    ensures {law}
    proof
    {{
        assert {law};
    }}
"""


def _trial_package(
    root: Path, workspace: Path, name: str, revision: str, module: str, source: str, *, contract: str | None = None,
) -> tuple[Path, Path]:
    path = workspace / name / revision
    path.mkdir(parents=True)
    manifest = (
        f'name = "{name}"\nrevision = "{revision}"\nedition = "math-2"\ntarget = "rocq-gallina"\ninputs = []\n'
        f'\n[modules]\n"{module}" = "module.hf"\n\n[dependencies]\n'
    )
    if contract is not None:
        manifest += f'contract = "{contract}"\n'
    (path / packages.MANIFEST).write_text(manifest, encoding="utf-8", newline="\n")
    source_path = path / "module.hf"
    source_path.write_text(source, encoding="utf-8", newline="\n")
    lock_path = workspace / f"{name}-{revision}.lock"
    packages.lock_package(root, workspace, name, revision, lock_path)
    return source_path, lock_path


def _trial_definition(gallina: str, name: str) -> str:
    rendered = _render_rocq_snippet(gallina, "", f"{{def:{name}}}")
    if rendered.startswith("{"):
        raise ValueError(f"retained caller fixture has no unique definition for {name}")
    return rendered


def qualify_retained_caller(root: Path) -> Object:
    """Reuse the same caller Gallina against separately pinned source providers."""
    with TemporaryDirectory(prefix="holdfast-retained-caller-") as temp:
        workspace = Path(temp)
        _trial_package(root, workspace, "contract", "v1", "Reading.Contract", _RETAINED_CONTRACT)
        _trial_package(root, workspace, "contract", "v2", "Reading.Contract",
                       _RETAINED_CONTRACT.replace("=> result", "=> !result"))
        caller_path, caller_lock = _trial_package(
            root, workspace, "caller", "v1", "Reading.Caller", _RETAINED_CALLER, contract="v1",
        )
        caller_lock_bytes, caller_closure, caller_outputs = packages.checked_modules(
            root, workspace, caller_lock, linked_proofs=True,
        )
        caller = caller_outputs["Reading.Caller"]
        caller_unit = caller.proof_unit
        if caller_unit is None:
            raise ValueError("retained caller fixture has no linked proof unit")
        caller_file = f"{caller_unit.name}.v"
        proof_path = workspace / caller_file
        caller_proof = caller.gallina.encode("utf-8")
        proof_path.write_bytes(caller_proof)
        caller_pin = file_sha256(proof_path)
        source_pin = file_sha256(caller_path)
        contract_pin = caller_closure.scopes["Reading.Contract"].instance
        contract_gallina_pin = sha256_bytes(caller_outputs["Reading.Contract"].gallina.encode("utf-8"))
        caller_ref = f"{caller_unit.module}.{_trial_definition(caller.gallina, 'Forward')}"

        law = "Spec.Accepted(Read(value)) == true"
        provider_locks: dict[str, tuple[Path, str]] = {}
        for name, fields, read, claim, contract in (
            ("direct", "Nat Value", "true", law, "v1"),
            ("indexed", "Nat Left, Nat Right", "Spec.Accepted(true)", law, "v1"),
            ("wrong-law", "Nat Value", "false", "true == true", "v1"),
            ("changed-contract", "Nat Value", "false", law, "v2"),
        ):
            _, lock = _trial_package(
                root, workspace, name, "v1", "Reading.Provider",
                _RETAINED_PROVIDER.format(fields=fields, read=read, law=claim), contract=contract,
            )
            provider_locks[name] = (lock, file_sha256(lock))

        def replay(lock: Path, provider_pin: str) -> Object:
            if file_sha256(caller_path) != source_pin:
                raise ValueError("caller source pin differs from the retained subject")
            proof = proof_path.read_bytes()
            if sha256_bytes(proof) != caller_pin:
                raise ValueError("caller proof pin differs from the retained subject")
            if file_sha256(lock) != provider_pin:
                raise ValueError("provider lock pin differs from the approved selection")
            provider_lock_bytes, provider_closure, outputs = packages.checked_modules(
                root, workspace, lock, linked_proofs=True,
            )
            if sha256_bytes(provider_lock_bytes) != provider_pin:
                raise ValueError("provider lock pin differs from the approved selection")
            if (provider_closure.scopes["Reading.Contract"].instance != contract_pin
                    or sha256_bytes(outputs["Reading.Contract"].gallina.encode("utf-8")) != contract_gallina_pin):
                raise ValueError("provider contract differs from the retained caller contract")
            provider = outputs["Reading.Provider"]
            if provider.proof_unit is None:
                raise ValueError("retained caller fixture has no linked provider unit")
            provider_unit = provider.proof_unit
            read = f"{provider_unit.module}.{_trial_definition(provider.gallina, 'Read')}"
            conforms = f"{provider_unit.module}.{_trial_definition(provider.gallina, 'Conforms')}"
            join = (
                f"Require Import {caller_unit.name} {provider_unit.name}.\n"
                f"Local Opaque {read}.\n"
                f"Definition bound_caller := fun value => @{caller_ref} _ {read} value ({conforms} value).\n"
            )
            units = [(name, source.encode("utf-8")) for name, source in packages.proof_sources(outputs).items()]
            units.extend(((caller_file, proof), ("RetainedCallerBinding.v", join.encode("utf-8"))))
            try:
                assumptions, _, _ = rocq_cache.verify_gallina_units(
                    units, audit_imports=(caller_unit.name, provider_unit.name, "RetainedCallerBinding"),
                    theorem_refs=(caller_ref, conforms, "bound_caller"), module_name="RetainedCallerBinding",
                    use_cache=False,
                )
            except subprocess.CalledProcessError as error:
                detail = str(error.stderr or error.stdout).strip()
                raise ValueError(f"Rocq audit of the retained caller failed: {detail}") from error
            return {
                "lock_sha256": provider_pin,
                "provider_instance": provider_closure.scopes["Reading.Provider"].instance,
                "provider_gallina_sha256": sha256_bytes(provider.gallina.encode("utf-8")),
                "caller_gallina_sha256": sha256_bytes(proof),
                "kernel_assumptions": assumptions,
            }

        direct_lock, direct_pin = provider_locks["direct"]
        indexed_lock, indexed_pin = provider_locks["indexed"]
        accepted = {name: replay(*provider_locks[name]) for name in ("direct", "indexed")}
        if accepted["direct"]["provider_instance"] == accepted["indexed"]["provider_instance"]:
            raise ValueError("retained caller fixture requires distinct provider instances")

        refused: dict[str, str] = {}

        def refuse(name: str, expected: str, lock: Path, pin: str) -> None:
            try:
                replay(lock, pin)
            except (ValueError, RuntimeError) as error:
                if expected not in str(error):
                    raise
                refused[name] = str(error).splitlines()[0]
            else:
                raise ValueError(f"retained caller replay accepted refusal control {name}")

        refuse("wrong-law", "Rocq compilation of RetainedCallerBinding.v failed", *provider_locks["wrong-law"])
        refuse("changed-contract", "provider contract differs", *provider_locks["changed-contract"])
        refuse("stale-provider-pin", "provider lock pin differs", indexed_lock, direct_pin)
        proof_path.write_bytes(caller_proof + b"\n")
        refuse("changed-caller-proof", "caller proof pin differs", indexed_lock, indexed_pin)
        proof_path.write_bytes(caller_proof)
        caller_path.write_text(_RETAINED_CALLER + "\n", encoding="utf-8", newline="\n")
        refuse("changed-caller-source", "caller source pin differs", direct_lock, direct_pin)
        return {
            "schema": 1,
            "accepted": True,
            "endpoint": "source-verified",
            "caller": {
                "lock_sha256": sha256_bytes(caller_lock_bytes),
                "gallina_sha256": caller_pin,
                "source_sha256": source_pin,
                "contract_instance": contract_pin,
                "contract_gallina_sha256": contract_gallina_pin,
            },
            "providers": accepted,
            "refusals": refused,
        }


@dataclass(frozen=True)
class DomainWitness:
    """One concrete legal-input probe checked against baseline and candidate preconditions."""

    name: str
    module: str
    declaration: str
    call_args_hf: str
    expected_admitted: bool = True


@dataclass
class _WitnessProbe:
    navigation: Navigation = field(default_factory=Navigation)
    parsed: dict[str, Json] | None = None
    error: HoldFastError | None = None


def _normalize_export_name(export: str) -> str:
    return _EMISSION_PREFIX_RE.sub("", export)


def _normalize_rocq_axiom(axiom: str) -> str:
    _, _, tail = axiom.partition(".")
    if not tail:
        return axiom
    if tail.startswith("holdfast_solver_"):
        return "holdfast_solver_" + _normalize_export_name(tail.removeprefix("holdfast_solver_"))
    return tail


def _package_dependency_paths(closure: packages.Closure) -> dict[str, list[str]]:
    root_name = cast("list[object]", closure.lock["root"])[0]
    if not isinstance(root_name, str):
        return {}
    pkg_table = cast("dict[str, Object]", closure.lock["packages"])
    paths: dict[str, list[str]] = {root_name: [root_name]}
    queue: deque[str] = deque([root_name])
    while queue:
        current = queue.popleft()
        entry = pkg_table.get(current, {})
        deps = entry.get("dependencies", {})
        if not isinstance(deps, dict):
            continue
        for dep in sorted(cast("dict[str, object]", deps)):
            if dep not in paths:
                paths[dep] = [*paths[current], dep]
                queue.append(dep)
    return paths


def _module_owners(closure: packages.Closure) -> dict[str, str]:
    owners: dict[str, str] = {}
    pkg_table = cast("dict[str, Object]", closure.lock["packages"])
    for pkg_name, entry in pkg_table.items():
        for mod_name in packages.module_names(entry):
            owners[mod_name] = pkg_name
    return owners


def public_signatures(
    raw: bytes, closure: packages.Closure, outputs: Mapping[str, CheckedElaboration],
) -> Object:
    """Project the same public syntax as [contract comparison](contract_diff.py) from a checked lock."""
    owners = _module_owners(closure)
    rows = cast("dict[str, Object]", closure.lock["packages"])
    modules: Object = {}
    for module in sorted(closure.sources):
        ast = cast("contract_diff.Node", strip_spans(json.loads(outputs[module].syntax)["ast"]))
        declarations, resolution = contract_diff.public_interface(ast)
        package = owners[module]
        row = rows[package]
        modules[module] = {
            "package": package, "revision": row["revision"], "instance": row["instance"],
            "edition": row["edition"], "target": row["target"],
            "source_sha256": outputs[module].source_sha256,
            "declarations": declarations, "resolution": resolution,
        }
    return {
        "schema": 1, "root": closure.lock["root"], "lock_sha256": sha256_bytes(raw),
        "producer": closure.lock["producer"], "modules": modules,
    }


def _public_declarations_in_ast(ast: contract_diff.Node) -> dict[str, contract_diff.Node]:
    declarations: dict[str, contract_diff.Node] = {}
    for raw_decl in cast("Sequence[contract_diff.Node]", ast["declarations"]):
        modifiers = raw_decl.get("modifiers")
        if not isinstance(modifiers, list) or "public" not in modifiers:
            continue
        name_node = raw_decl.get("name")
        if isinstance(name_node, dict) and isinstance(name_text := name_node.get("text"), str):
            declarations[name_text] = raw_decl
    return declarations


def _effect_item_signature(node: Json) -> tuple[bool, str]:
    if isinstance(node, dict):
        if node.get("kind") == "unary":
            op = node.get("operator")
            if isinstance(op, dict) and op.get("text") == "!":
                inner = node.get("value")
                return True, json.dumps(strip_spans(inner), sort_keys=True, separators=(",", ":"))
        if node.get("kind") == "name":
            name_node = node.get("name")
            if isinstance(name_node, dict) and name_node.get("text") == "none":
                return False, "__none__"
    return False, json.dumps(strip_spans(node), sort_keys=True, separators=(",", ":"))


def _extract_effect_sets(contracts: object) -> tuple[set[str], set[str], bool]:
    positive: set[str] = set()
    prohibited: set[str] = set()
    has_clause = False
    if not isinstance(contracts, list):
        return positive, prohibited, has_clause
    for item in contracts:
        if not isinstance(item, dict) or item.get("kind") != "effects":
            continue
        has_clause = True
        values = item.get("values")
        if not isinstance(values, list):
            continue
        for eff_item in cast("list[Json]", values):
            is_neg, sig = _effect_item_signature(eff_item)
            if is_neg:
                prohibited.add(sig)
            elif sig != "__none__":
                positive.add(sig)
    return positive, prohibited, has_clause


def _analyze_effects_delta(before_contracts: object, after_contracts: object) -> dict[str, bool]:
    b_pos, b_neg, b_has = _extract_effect_sets(before_contracts)
    a_pos, a_neg, a_has = _extract_effect_sets(after_contracts)
    widened = bool(a_pos - b_pos) or (b_has and not a_has)
    prohibition_removed = bool(b_neg - a_neg)
    narrowed = bool(b_pos - a_pos) or bool(a_neg - b_neg)
    return {
        "effects_widened": widened,
        "prohibition_removed": prohibition_removed,
        "effects_narrowed": narrowed and not widened and not prohibition_removed,
    }


def _assumption_subject(
    source: bytes, syntax: bytes, item: solver_ledger.TrustedObligation,
) -> tuple[str, str | None] | None:
    lines = source.splitlines(keepends=True)
    line_index = item.line - 1
    column_index = item.column - 1
    if not 0 <= line_index < len(lines):
        return None
    line = lines[line_index].decode("utf-8")
    if not 0 <= column_index < len(line.rstrip("\r\n")):
        return None
    offset = sum(map(len, lines[:line_index])) + len(line[:column_index].encode("utf-8"))
    tree = cast("contract_diff.Node", json.loads(syntax))
    ast = cast("contract_diff.Node", tree["ast"])
    for declaration in cast("Sequence[contract_diff.Node]", ast["declarations"]):
        start, end = cast("Sequence[int]", declaration["span"])
        if start <= offset < end:
            subject = json.dumps(strip_spans(declaration), sort_keys=True, separators=(",", ":"))
            public_name = None
            modifiers = declaration.get("modifiers")
            name = declaration.get("name")
            if (
                isinstance(modifiers, list) and "public" in modifiers
                and isinstance(name, dict) and isinstance(text := name.get("text"), str)
            ):
                public_name = text
            return sha256_bytes(subject.encode("utf-8")), public_name
    return None


def _collect_assumptions(
    workspace: Path,
    closure: packages.Closure,
    outputs: dict[str, CheckedElaboration],
) -> tuple[list[Object], list[str]]:
    """Collect locked premise declarations and solver obligations from the package closure."""
    owners = _module_owners(closure)
    dep_paths = _package_dependency_paths(closure)
    instance_mod_lookup: dict[tuple[str, str], tuple[str, str]] = {}
    for mod_name, pkg_name in owners.items():
        scope = closure.scopes.get(mod_name)
        if scope is not None:
            instance_mod_lookup[scope.instance, mod_name.encode("ascii").hex()] = (pkg_name, mod_name)

    _, declared, errors = assurance_presets._load_package_metadata(workspace, closure.lock)
    entries: list[Object] = []
    declarations: dict[Site, assurance_presets._SourceDecl] = {}
    public: set[Site] = set()
    for mod_name, pkg_name in owners.items():
        if any(item.declarations for item in declared[pkg_name]):
            exports, module_declarations = assurance_presets._collect_module_declarations(
                pkg_name, mod_name, closure.sources[mod_name], json.loads(outputs[mod_name].syntax)["ast"],
            )
            public.update(exp.name_site for exp in exports)
            declarations.update(module_declarations)
    selectors = assurance_presets._assumption_selectors(owners, declarations)
    root_name = cast("list[str]", closure.lock["root"])[0]
    package_rows = cast("dict[str, Object]", closure.lock["packages"])
    dependencies = {pkg: sorted(cast("dict[str, str]", row["dependencies"])) for pkg, row in package_rows.items()}
    for pkg_name, items in declared.items():
        if not items:
            continue
        routes = assurance_presets._routes(root_name, pkg_name, dependencies)
        for item in items:
            sites = assurance_presets._assumption_sites(pkg_name, item, selectors.get(pkg_name, {}), declarations, errors)
            if item.declarations and not sites:
                continue
            reason = f"{item.kind} assumption '{item.name}' from {item.provenance}"
            if (binding := item.binding) is not None:
                reason += (f" for {binding['symbol']} ({binding['abi']}) owned by {binding['owner']}, "
                           f"{binding['clause']}, {binding['implementation']} at {binding['implementation_sha256']}")
            if len(entries) + len(routes) * max(1, len(sites)) > assurance_presets._MAX_GRANTS:
                raise ValueError("too many declared assumption paths for comparison")
            for site in sorted(sites) or [None]:
                name = declarations[site].declaration if site else None
                entries.extend({
                    "package": pkg_name,
                    "module": site.module if site else None,
                    "export": name,
                    "public_declaration": f"{site.module}.{name}" if site and site in public else None,
                    "kind": item.kind,
                    "name": item.name,
                    "provenance": item.provenance,
                    "reason": reason,
                    "dependency_path": list(route),
                    "binding": item.binding,
                    "instance": package_rows[pkg_name]["instance"],
                } for route in routes)
    seen_axioms: set[str] = set()

    for mod_name in closure.sources:
        gallina = outputs[mod_name].gallina
        try:
            ledger_entries = solver_ledger.ledger(gallina)
        except ValueError as err:
            pkg_name = owners.get(mod_name, "<unknown>")
            path = dep_paths.get(pkg_name, [pkg_name])
            errors.append(f"{pkg_name}/{mod_name}: {err}")
            entries.append({
                "package": pkg_name,
                "module": mod_name,
                "export": "<unledgered>",
                "normalized_export": "<unledgered>",
                "axiom": "<unledgered>",
                "line": 1,
                "column": 1,
                "reason": str(err),
                "subject_sha256": None,
                "public_declaration": None,
                "dependency_path": path,
                "unledgered": True,
            })
            continue

        for item in ledger_entries:
            if item.axiom in seen_axioms:
                continue
            seen_axioms.add(item.axiom)
            owner_pkg = owners.get(mod_name, "<unknown>")
            owner_mod = mod_name
            if (match := _EMISSION_OWNER_RE.match(item.export)) is not None:
                found = instance_mod_lookup.get((match["instance"], match["mod_hex"]))
                if found is not None:
                    owner_pkg, owner_mod = found
            subject = _assumption_subject(closure.sources[owner_mod], outputs[owner_mod].syntax, item)
            if subject is None:
                errors.append(f"{owner_mod}: no source declaration found for {item.axiom} at {item.line}:{item.column}")
                continue
            subject_sha256, public_name = subject
            path = dep_paths.get(owner_pkg, [owner_pkg])
            entries.append({
                "package": owner_pkg,
                "module": owner_mod,
                "export": item.export,
                "normalized_export": _normalize_export_name(item.export),
                "axiom": item.axiom,
                "line": item.line,
                "column": item.column,
                "reason": item.reason,
                "subject_sha256": subject_sha256,
                "public_declaration": f"{owner_mod}.{public_name}" if public_name is not None else None,
                "dependency_path": path,
                "unledgered": False,
            })

    return entries, errors


def _assumption_key(entry: Mapping[str, object], *, package_wide: bool = False) -> tuple[object, ...]:
    if "kind" in entry:
        return ("declared", entry["package"], entry["kind"], entry["name"], entry["provenance"],
                tuple(cast("list[str]", entry["dependency_path"])), json.dumps(entry["binding"], sort_keys=True),
                None if package_wide else entry["module"], None if package_wide else entry["export"])
    return (
        "solver",
        entry.get("package"),
        entry.get("module"),
        entry.get("normalized_export"),
        entry.get("reason"),
        entry.get("subject_sha256"),
        entry.get("unledgered"),
    )


def _new_assumptions(current: Sequence[Object], previous: Sequence[Object]) -> list[Object]:
    previous_keys = {_assumption_key(item) for item in previous}
    added: dict[tuple[object, ...], Object] = {}
    for item in current:
        key = _assumption_key(item)
        if key not in previous_keys and _assumption_key(item, package_wide=True) not in previous_keys:
            added[key] = item
    return list(added.values())


def _parse_print_assumptions(output: str, allowed_raw: set[str]) -> tuple[list[str], list[str]]:
    """Extract all axioms reported by `Print Assumptions` and flag any unledgered ones."""
    reported: set[str] = set()
    unledgered: set[str] = set()
    in_axioms = False
    for raw_line in output.splitlines():
        line = raw_line.rstrip()
        if not line.strip():
            continue
        if line in {"Closed under the global context", "Axioms:"}:
            in_axioms = line == "Axioms:"
            continue
        if line[0].isspace():
            continue
        match = _ASSUMPTION_NAME_RE.match(line)
        if match is not None and in_axioms:
            name = match["name"]
            reported.add(name)
            if name not in allowed_raw:
                unledgered.add(name)
        else:
            in_axioms = False
    return sorted(reported), sorted(unledgered)


def _render_rocq_snippet(gallina: str, module_name: str, snippet: str) -> str:
    rendered = snippet.replace("{module}", module_name)

    def _replace_def(match: re.Match[str]) -> str:
        short = match.group(1)
        candidates = cast("list[str]", re.findall(rf"^Definition (\w+_{re.escape(short)}) :", gallina, re.MULTILINE))
        if len(candidates) == 1:
            return candidates[0]
        return match.group(0)

    return _TEMPLATE_DEF_RE.sub(_replace_def, rendered)


def _replay_gallina_in_rocq(
    gallina: str,
    *,
    stem: str,
    batch: rocq_cache.BatchChecker,
    batch_allowed_axioms: list[str],
    extra_rocq: str | None = None,
) -> tuple[bool, list[str], str | None]:
    """Compile and audit Gallina, then register the unit for the batch kernel check."""
    try:
        ledger_entries = solver_ledger.ledger(gallina)
    except ValueError as err:
        return False, [], f"Gallina ledger/profile check failed: {err}"

    mod_match = _MODULE_NAME_RE.search(gallina)
    if mod_match is None:
        return False, [], "could not locate generated Rocq module name"
    rocq_module = mod_match.group(1)

    extra = ""
    if extra_rocq is not None and extra_rocq.strip():
        extra = "\n" + _render_rocq_snippet(gallina, rocq_module, extra_rocq).rstrip() + "\n"
    if "Print Assumptions" not in extra:
        exports = solver_ledger.math_exports(gallina)
        if exports:
            extra += "\n" + "\n".join(f"Print Assumptions {rocq_module}.{exp}." for exp in exports) + "\n"

    compiler = [*proofenv.rocq_command(), "-q"]
    allowed_raw = {f"{rocq_module}.{entry.axiom}" for entry in ledger_entries}

    try:
        actual_stem, proc, _ = batch.compile_gallina(stem, gallina + extra, compiler=compiler, timeout=180)
    except (OSError, subprocess.TimeoutExpired) as err:
        return False, [], f"Rocq execution failed: {err}"
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        return False, [], f"Rocq compilation failed: {detail[-2000:]}"

    reported, unledgered = _parse_print_assumptions(proc.stdout, allowed_raw)
    if unledgered:
        return False, reported, f"unledgered kernel assumptions reported: {unledgered}"

    batch_allowed_axioms.extend(f"{actual_stem}.{rocq_module}.{entry.axiom}" for entry in ledger_entries)
    batch.register(actual_stem)
    return True, reported, None


def _caller_postcondition_uses(
    caller: CheckedElaboration, navigation: Navigation, origins: Sequence[GallinaOrigin],
) -> dict[str, set[int]]:
    ast = cast("Node", json.loads(caller.syntax)["ast"])
    imports = {
        tuple(cast("list[int]", node["span"]))
        for node in cast("list[Node]", ast["declarations"]) if node["kind"] == "import"
    }
    lines = caller.gallina.split("\n")
    local_terms = "\n".join(
        line for origin in origins if origin.declaration not in imports
        for line in lines[origin.first_line:origin.first_line + origin.line_count]
    )
    opaque = set(_OPAQUE_RE.findall(caller.gallina))
    declarations = {
        decl.emitted: f"{site.module}.{decl.name}"
        for site, decl in navigation.declarations.items() if site.module != caller.module and decl.emitted in opaque
    }
    uses: dict[str, set[int]] = {}
    for match in _POSTCONDITION_REF_RE.finditer(solver_ledger.strip_rocq_comments(local_terms, strip_strings=True)):
        if (declaration := declarations.get(match["callable"])) is not None:
            uses.setdefault(declaration, set()).add(int(match["index"]) + 1)
    return uses


def _elaborate_client_against_closure(
    root: Path,
    closure: packages.Closure,
    outputs: dict[str, CheckedElaboration],
    *,
    client_source: bytes | None,
    client_module: str | None,
    witness_probe: _WitnessProbe | None = None,
    postcondition_uses: dict[str, set[int]] | None = None,
) -> tuple[CheckedElaboration | None, str | None, str | None]:
    """Elaborate a frozen client module against a locked closure with sealed provider bodies."""
    if client_source is None:
        if client_module is None:
            return None, None, "no client_source or client_module specified"
        if client_module not in outputs:
            return None, client_module, f"client module '{client_module}' not found in package closure"
        return outputs[client_module], client_module, None

    try:
        with parser.cached_build(root) as compiled:
            client_parsed = parser.parse_source(compiled, client_source, surface=True)
            if witness_probe is not None:
                witness_probe.parsed = client_parsed
            probe_ast = client_parsed.get("ast")
            name_node = probe_ast.get("name") if isinstance(probe_ast, dict) else None
            parsed_name = name_node.get("text") if isinstance(name_node, dict) else None
            if not isinstance(parsed_name, str):
                return None, client_module, "client source does not declare a module name"
            if client_module is not None and parsed_name != client_module:
                return None, parsed_name, f"client module '{parsed_name}' does not match '{client_module}'"
            target_mod = parsed_name

            locked_source = closure.sources.get(target_mod)
            if locked_source is not None and locked_source != client_source:
                return None, target_mod, f"frozen client module '{target_mod}' has different source bytes from the lock"
            if locked_source is not None and postcondition_uses is None:
                return outputs[target_mod], target_mod, None

            modules: list[tuple[bytes, object]] = [
                (mod_src, client_parsed if mod_name == target_mod else parser.parse_source(compiled, mod_src, surface=True))
                for mod_name, mod_src in closure.sources.items()
            ]
            scopes = dict(closure.scopes)
            if locked_source is None:
                modules.append((client_source, client_parsed))
                scopes[target_mod] = PackageScope(
                    sha256_bytes(b"frozen-client-probe"),
                    frozenset({target_mod, *closure.sources.keys()}),
                    "math-2",
                )
            navigation = witness_probe.navigation if witness_probe is not None else None
            origins: list[GallinaOrigin] = []
            if postcondition_uses is not None:
                navigation = Navigation()
            rebuilt = elaborate.elaborate_package(
                modules,
                scopes=scopes,
                require_word_proofs=True,
                output_limit=packages.MAX_GENERATED_BYTES,
                navigation=navigation,
                inspection_origins={target_mod: origins} if postcondition_uses is not None else None,
            )
            if postcondition_uses is not None and navigation is not None:
                postcondition_uses.update(_caller_postcondition_uses(rebuilt[target_mod], navigation, origins))
            return rebuilt[target_mod], target_mod, None
    except (ValueError, TypeError, HoldFastError, OSError, RuntimeError) as err:
        if witness_probe is not None and isinstance(err, HoldFastError):
            cause = err.__cause__
            witness_probe.error = cause if isinstance(cause, HoldFastError) else err
        return None, client_module, str(err)


def _resolve_witness_target_module(
    witness: DomainWitness,
    outputs: dict[str, CheckedElaboration],
) -> tuple[str | None, str | None]:
    matches: list[str] = []
    for mod_name, checked in outputs.items():
        if witness.module and mod_name != witness.module:
            continue
        tree = cast("contract_diff.Node", json.loads(checked.syntax))
        pub_decls = _public_declarations_in_ast(cast("contract_diff.Node", tree["ast"]))
        if witness.declaration in pub_decls:
            matches.append(mod_name)
    if len(matches) == 1:
        return matches[0], None
    if not matches:
        target = f"{witness.module}.{witness.declaration}" if witness.module else witness.declaration
        return None, f"witness '{witness.name}' declaration '{target}' not found as public export"
    return None, f"witness '{witness.name}' declaration '{witness.declaration}' is ambiguous across {matches}"


def _build_witness_probe_source(witness: DomainWitness, target_mod: str, probe_mod: str) -> bytes:
    short_mod = target_mod.rsplit(".", 1)[-1]
    body = witness.call_args_hf.strip()
    if ";" in body:
        uses_qualified = f"{short_mod}." in body
        import_line = f"import {target_mod};" if uses_qualified else f"import {target_mod} {{ {witness.declaration} }};"
        probe_body = body
    elif body.startswith(f"{short_mod}.{witness.declaration}("):
        import_line = f"import {target_mod};"
        probe_body = f"let _witness = {body};"
    elif body.startswith(f"{witness.declaration}("):
        import_line = f"import {target_mod} {{ {witness.declaration} }};"
        probe_body = f"let _witness = {body};"
    else:
        import_line = f"import {target_mod} {{ {witness.declaration} }};"
        probe_body = f"let _witness = {witness.declaration}({body});"
    text = (
        f"module {probe_mod};\n"
        f"{import_line}\n"
        f"public lemma WitnessAdmission()\n"
        f"    ensures true\n"
        f"    proof\n"
        f"    {{\n"
        f"        {probe_body}\n"
        f"        assert true;\n"
        f"    }}\n"
    )
    return text.encode("utf-8")


def _witness_call_sites(
    tree: contract_diff.Node, navigation: Navigation, probe_mod: str, target_mod: str, declaration: str,
) -> set[tuple[int, int]]:
    target_uses = {
        use for use, target in navigation.references
        if use.module == probe_mod and target.module == target_mod
        and navigation.declarations[target].name == declaration
    }
    ast = cast("contract_diff.Node", tree["ast"])
    probe = _public_declarations_in_ast(ast)["WitnessAdmission"]
    body = cast("contract_diff.Node", probe["body"])
    sites: set[tuple[int, int]] = set()
    for statement in cast("list[Json]", body["statements"]):
        if not isinstance(statement, dict):
            continue
        call = statement.get("value")
        if not isinstance(call, dict) or call.get("kind") != "call":
            continue
        callee = call.get("callee")
        while isinstance(callee, dict) and callee.get("kind") in {"group", "generic_application"}:
            callee = callee.get("value")
        if (
            isinstance(callee, dict) and isinstance(name := callee.get("name"), dict)
            and Site.at(probe_mod, name) in target_uses
        ):
            for node in (call, callee, name):
                site = Site.at(probe_mod, node)
                sites.add((site.start, site.end))
    return sites


def _evaluate_witness(
    root: Path,
    closure: packages.Closure,
    outputs: dict[str, CheckedElaboration],
    witness: DomainWitness,
    *,
    index: int,
    batch: rocq_cache.BatchChecker | None,
    batch_allowed_axioms: list[str],
) -> tuple[bool | None, str | None, str | None]:
    target_mod, target_err = _resolve_witness_target_module(witness, outputs)
    if target_mod is None:
        return None, target_err, None
    probe_mod = f"HoldFastWitnessProbe{index}"
    probe_src = _build_witness_probe_source(witness, target_mod, probe_mod)
    probe = _WitnessProbe()
    checked, _, err = _elaborate_client_against_closure(
        root,
        closure,
        outputs,
        client_source=probe_src,
        client_module=probe_mod,
        witness_probe=probe,
    )
    if probe.parsed is None:
        return None, err, target_mod
    sites = _witness_call_sites(probe.parsed, probe.navigation, probe_mod, target_mod, witness.declaration)
    if checked is None:
        rejected = (
            probe.error is not None
            and probe.error.kind == "type"
            and probe.error.source_bytes == probe_src
            and probe.error.message.startswith("call precondition ('requires' clause)")
            and probe.error.source_span in sites
        )
        return False if rejected else None, err, target_mod
    if not sites:
        return None, f"probe does not directly call '{target_mod}.{witness.declaration}'", target_mod
    if batch is not None:
        replayed, _, replay_err = _replay_gallina_in_rocq(
            checked.gallina,
            stem=f"WitnessProbe{index}",
            batch=batch,
            batch_allowed_axioms=batch_allowed_axioms,
        )
        if not replayed:
            return None, replay_err, target_mod
    return True, None, target_mod


def _detect_vacuous_domains(
    closure: packages.Closure,
    outputs: dict[str, CheckedElaboration],
    side: str,
) -> list[Object]:
    findings: list[Object] = []
    owners = _module_owners(closure)
    for mod_name, checked in outputs.items():
        source = closure.sources[mod_name]
        package = owners[mod_name]
        empty_domains = assurance_presets.empty_public_caller_domains(package, mod_name, source, checked)
        for declaration, offset in empty_domains.items():
            site = position(source[:offset].decode("utf-8"))
            findings.append({
                "side": side,
                "package": package,
                "module": mod_name,
                "declaration": declaration,
                "code": "HOLDFAST116",
                "line": site.line,
                "column": site.column,
                "message": f"this requirement makes the caller domain empty for '{declaration}'",
            })
    return findings


def _load_checked_closure(
    root: Path,
    workspace: Path,
    lock_path: Path,
) -> tuple[bytes, packages.Closure, dict[str, CheckedElaboration]] | str:
    try:
        return packages.checked_modules(root, workspace, lock_path)
    except (ValueError, TypeError, HoldFastError, OSError) as err:
        return str(err)


def _refusal_report(
    refusal_reasons: list[str],
    *,
    baseline_error: str | None = None,
    candidate_error: str | None = None,
) -> Object:
    return {
        "schema": 1,
        "endpoint": "source-verified",
        "verdict": "refused-stale-or-invalid",
        "refusal_reasons": refusal_reasons,
        "breaking_reasons": [],
        "incomplete_reasons": [],
        "kernel_replayed": False,
        "trust_violations": [],
        "risk_flags": ["stale-or-invalid-input"],
        "baseline_error": baseline_error,
        "candidate_error": candidate_error,
        "baseline_lock_sha256": None,
        "candidate_lock_sha256": None,
        "baseline_root": None,
        "candidate_root": None,
        "contract_diff": {
            "shared_modules": [],
            "added_modules": [],
            "removed_modules": [],
            "modules": {},
            "added_public": {},
            "removed_public": {},
            "changed_public": {},
            "type_changes": [],
            "requires_changes": [],
            "ensures_changes": [],
            "changed_prior_postconditions": {},
            "named_clauses": [],
            "restores_changes": [],
            "effects_changes": [],
            "resolution_changes": {},
            "effects_widened": False,
            "prohibition_removed": False,
            "public_contract_changed": False,
        },
        "assumption_ledger": {
            "baseline": [],
            "candidate": [],
            "added_assumptions": [],
            "removed_assumptions": [],
            "unchanged_signature_trust_expanded": False,
        },
        "client_replay": {
            "requested": False,
            "client_module": None,
            "client_source_sha256": None,
            "client_rocq_check_sha256": None,
            "baseline_client_replayed": None,
            "candidate_client_replayed": None,
            "baseline_client_error": None,
            "candidate_client_error": None,
            "baseline_postconditions_used": {},
            "candidate_postconditions_used": {},
            "uncovered_prior_postconditions": {},
            "baseline_opaque_definitions": [],
            "candidate_opaque_definitions": [],
            "baseline_kernel_assumptions": [],
            "candidate_kernel_assumptions": [],
            "added_kernel_assumptions": [],
            "removed_kernel_assumptions": [],
        },
        "domain_checks": {
            "vacuous_domain": False,
            "vacuous_domain_findings": [],
            "witnesses": [],
            "dropped_witnesses": [],
        },
    }


def _aggregate_contract_diffs(
    baseline_closure: packages.Closure,
    baseline_outputs: dict[str, CheckedElaboration],
    candidate_closure: packages.Closure,
    candidate_outputs: dict[str, CheckedElaboration],
    *, semantic: bool,
) -> tuple[Object, set[str], list[str]]:
    b_mods = set(baseline_closure.sources)
    c_mods = set(candidate_closure.sources)
    shared_modules = sorted(b_mods & c_mods)
    added_modules = sorted(c_mods - b_mods)
    removed_modules = sorted(b_mods - c_mods)

    module_diffs: dict[str, Object] = {}
    added_public: dict[str, object] = {}
    removed_public: dict[str, object] = {}
    changed_public: dict[str, object] = {}
    resolution_changes: dict[str, object] = {}
    type_changes: list[str] = []
    requires_changes: list[str] = []
    ensures_changes: list[str] = []
    changed_prior_postconditions: dict[str, list[int]] = {}
    named_clauses: list[Object] = []
    restores_changes: list[str] = []
    effects_changes: list[str] = []
    risk_flags: set[str] = set()
    breaking_reasons: list[str] = []
    effects_widened = False
    prohibition_removed = False

    def record_names(module: str, clauses: list[Object]) -> None:
        named_clauses.extend({**clause, "declaration": f"{module}.{clause['declaration']}"} for clause in clauses)

    for mod in shared_modules:
        b_tree = cast("contract_diff.Node", json.loads(baseline_outputs[mod].syntax))
        c_tree = cast("contract_diff.Node", json.loads(candidate_outputs[mod].syntax))
        mod_diff = contract_diff.compare(
            baseline_closure.sources[mod],
            b_tree,
            candidate_closure.sources[mod],
            c_tree,
            semantic=semantic,
        )
        module_diffs[mod] = mod_diff
        record_names(mod, cast("list[Object]", mod_diff["named_clauses"]))
        summary = cast("Object", mod_diff.get("review_summary", {}))
        mod_flags = cast("list[str]", summary.get("risk_flags", []))
        risk_flags.update(mod_flags)

        for name, decl in cast("dict[str, object]", mod_diff.get("added", {})).items():
            added_public[f"{mod}.{name}"] = decl
        for name, decl in cast("dict[str, object]", mod_diff.get("removed", {})).items():
            qname = f"{mod}.{name}"
            removed_public[qname] = decl
            breaking_reasons.append(f"public declaration '{qname}' was removed")
        if mod_diff.get("resolution"):
            resolution_changes[mod] = mod_diff["resolution"]

        for name, delta in cast("dict[str, contract_diff.Changes]", mod_diff.get("changed", {})).items():
            qname = f"{mod}.{name}"
            changed_public[qname] = delta
            if "contracts" in delta:
                b_contracts = delta["contracts"].get("before")
                c_contracts = delta["contracts"].get("after")
                b_roles = contract_diff._contract_roles(b_contracts)
                c_roles = contract_diff._contract_roles(c_contracts)
                if b_roles.get("requires", []) != c_roles.get("requires", []):
                    requires_changes.append(qname)
                old_ensures = b_roles.get("ensures", [])
                new_ensures = c_roles.get("ensures", [])
                if old_ensures != new_ensures:
                    ensures_changes.append(qname)
                    changed = [i for i, clause in enumerate(old_ensures, 1) if clause not in new_ensures]
                    if changed:
                        changed_prior_postconditions[qname] = changed
                if b_roles.get("restores", []) != c_roles.get("restores", []):
                    restores_changes.append(qname)
                    breaking_reasons.append(f"restores clause changed on '{qname}'")
                if b_roles.get("effects", []) != c_roles.get("effects", []):
                    effects_changes.append(qname)
                    eff_delta = _analyze_effects_delta(b_contracts, c_contracts)
                    if eff_delta["effects_widened"]:
                        effects_widened = True
                        risk_flags.add("effects-widened")
                        breaking_reasons.append(f"effects widened on '{qname}'")
                    if eff_delta["prohibition_removed"]:
                        prohibition_removed = True
                        risk_flags.add("prohibition-removed")
                        breaking_reasons.append(f"effect prohibition ('!') removed on '{qname}'")
            remaining = set(delta) - {"contracts"}
            if name in cast("list[str]", summary["changed_effect_sets"]):
                remaining -= {"value", "canceled_by"}
                effects_changes.append(qname)
                effects_widened = True
                risk_flags.add("effect-set-changed")
                breaking_reasons.append(f"effect set '{qname}' changed")
            if remaining:
                type_changes.append(qname)
                breaking_reasons.append(f"public signature/type changed on '{qname}': {', '.join(sorted(remaining))}")

    for mod in added_modules:
        tree = cast("contract_diff.Node", json.loads(candidate_outputs[mod].syntax))
        pub_decls, _ = contract_diff.public_interface(cast("contract_diff.Node", tree["ast"]))
        record_names(mod, contract_diff.label_changes({}, pub_decls))
        for name, decl in pub_decls.items():
            added_public[f"{mod}.{name}"] = strip_spans(decl)

    for mod in removed_modules:
        tree = cast("contract_diff.Node", json.loads(baseline_outputs[mod].syntax))
        pub_decls, _ = contract_diff.public_interface(cast("contract_diff.Node", tree["ast"]))
        record_names(mod, contract_diff.label_changes(pub_decls, {}))
        for name, decl in pub_decls.items():
            qname = f"{mod}.{name}"
            removed_public[qname] = strip_spans(decl)
            risk_flags.add("public-declaration-removed")
            breaking_reasons.append(f"public module '{mod}' (export '{name}') was removed")

    public_contract_changed = bool(added_public or removed_public or changed_public)
    diff_summary: Object = {
        "shared_modules": shared_modules,
        "added_modules": added_modules,
        "removed_modules": removed_modules,
        "modules": module_diffs,
        "added_public": added_public,
        "removed_public": removed_public,
        "changed_public": changed_public,
        "type_changes": sorted(set(type_changes)),
        "requires_changes": sorted(set(requires_changes)),
        "ensures_changes": sorted(set(ensures_changes)),
        "changed_prior_postconditions": changed_prior_postconditions,
        "named_clauses": named_clauses,
        "restores_changes": sorted(set(restores_changes)),
        "effects_changes": sorted(set(effects_changes)),
        "resolution_changes": resolution_changes,
        "effects_widened": effects_widened,
        "prohibition_removed": prohibition_removed,
        "public_contract_changed": public_contract_changed,
    }
    return diff_summary, risk_flags, breaking_reasons


def _theorem_candidates(
    output: CheckedElaboration, names: set[str],
) -> dict[str, theorem_matching.EqualityStatement]:
    tree = cast("contract_diff.Node", json.loads(output.syntax))
    eligible = {
        name for name, declaration in _public_declarations_in_ast(cast("contract_diff.Node", tree["ast"])).items()
        if name in names and declaration.get("kind") in {"lemma", "theorem"}
    }
    exports = set(solver_ledger.math_exports(output.gallina))
    candidates: dict[str, theorem_matching.EqualityStatement] = {}
    duplicate_names: set[str] = set()
    for match in _THEOREM_DEFINITION_RE.finditer(output.gallina):
        emitted, statement = match.groups()
        name = _normalize_export_name(emitted)
        if emitted not in exports or name not in eligible:
            continue
        if name in candidates:
            duplicate_names.add(name)
        if (typed := theorem_matching.fingerprint(statement)) is not None:
            candidates[name] = typed
    return {name: value for name, value in candidates.items() if name not in duplicate_names}


def _compare_theorems(
    modules: Mapping[str, Object], baseline: dict[str, CheckedElaboration],
    candidate: dict[str, CheckedElaboration], *, replay: bool,
) -> Object:
    matches: list[Object] = []
    proof_units: list[str] = []
    truncated = False
    for module, diff in modules.items():
        changed = set(cast("Mapping[str, object]", diff["changed"]))
        removed = set(cast("Mapping[str, object]", diff["removed"]))
        added = set(cast("Mapping[str, object]", diff["added"]))
        before = _theorem_candidates(baseline[module], changed | removed)
        after = _theorem_candidates(candidate[module], changed | added)
        buckets: dict[str, list[tuple[str, theorem_matching.EqualityStatement]]] = {}
        for name, theorem in after.items():
            buckets.setdefault(theorem.fingerprint, []).append((name, theorem))
        for old_name, old in before.items():
            for new_name, new in buckets.get(old.fingerprint, []):
                if old_name != new_name and (old_name not in removed or new_name not in added):
                    continue
                if len(matches) == _THEOREM_MATCH_LIMIT:
                    truncated = True
                    break
                proof_name = f"statement_match_{len(matches)}"
                proof_units.append(theorem_matching.equivalence(proof_name, old, new))
                matches.append({
                    "baseline": f"{module}.{old_name}",
                    "candidate": f"{module}.{new_name}",
                    "fingerprint": old.fingerprint,
                    "baseline_statement_sha256": sha256_bytes(old.source.encode("utf-8")),
                    "candidate_statement_sha256": sha256_bytes(new.source.encode("utf-8")),
                    "baseline_gallina_sha256": sha256_bytes(baseline[module].gallina.encode("utf-8")),
                    "candidate_gallina_sha256": sha256_bytes(candidate[module].gallina.encode("utf-8")),
                    "proof": proof_name,
                })
            if truncated:
                break
        if truncated:
            break

    report: Object = {"status": "candidates" if matches else "no-candidates", "matches": matches, "truncated": truncated}
    if replay and matches:
        source = "Require Corelib.Init.Logic Corelib.Init.Nat.\n\n" + "\n".join(proof_units)
        try:
            solver_ledger.check_kernel_profile(source)
            rocq_cache.verify_gallina_units(
                [("StatementMatches.v", source.encode("utf-8"))],
                audit_imports=("StatementMatches",),
                theorem_refs=[str(item["proof"]) for item in matches],
                module_name="StatementMatches",
            )
        except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as error:
            report.update(status="replay-failed", error=str(error))
        else:
            report.update(status="replayed", proof_sha256=sha256_bytes(source.encode("utf-8")))
    return report


def compare_locked_packages(
    root: Path,
    baseline_ws: Path,
    baseline_lock: Path,
    candidate_ws: Path,
    candidate_lock: Path,
    *,
    client_source: bytes | None = None,
    client_module: str | None = None,
    client_rocq_check: str | None = None,
    domain_witnesses: Sequence[DomainWitness] = (),
    replay_rocq: bool = True,
    match_theorems: bool = False,
    review_api: bool = False,
) -> Object:
    """Compare two locked HoldFast package closures at the `source-verified` endpoint."""
    b_loaded = _load_checked_closure(root, baseline_ws, baseline_lock)
    c_loaded = _load_checked_closure(root, candidate_ws, candidate_lock)
    if isinstance(b_loaded, str) or isinstance(c_loaded, str):
        reasons: list[str] = []
        b_err = b_loaded if isinstance(b_loaded, str) else None
        c_err = c_loaded if isinstance(c_loaded, str) else None
        if b_err is not None:
            reasons.append(f"baseline lock/elaboration failed: {b_err}")
        if c_err is not None:
            reasons.append(f"candidate lock/elaboration failed: {c_err}")
        return _refusal_report(reasons, baseline_error=b_err, candidate_error=c_err)

    b_raw, b_closure, b_outputs = b_loaded
    c_raw, c_closure, c_outputs = c_loaded

    diff_summary, risk_flags, breaking_reasons = _aggregate_contract_diffs(
        b_closure, b_outputs, c_closure, c_outputs, semantic=review_api and replay_rocq,
    )
    changed_prior_postconditions = cast("dict[str, list[int]]", diff_summary["changed_prior_postconditions"])
    if match_theorems:
        diff_summary["theorem_matches"] = _compare_theorems(
            cast("Mapping[str, Object]", diff_summary["modules"]), b_outputs, c_outputs, replay=replay_rocq,
        )

    b_assumptions, b_ledger_errs = _collect_assumptions(baseline_ws, b_closure, b_outputs)
    c_assumptions, c_ledger_errs = _collect_assumptions(candidate_ws, c_closure, c_outputs)
    added_assumptions = _new_assumptions(c_assumptions, b_assumptions)
    removed_assumptions = _new_assumptions(b_assumptions, c_assumptions)
    added_or_changed_public = {
        *cast("Mapping[str, object]", diff_summary["added_public"]),
        *cast("Mapping[str, object]", diff_summary["changed_public"]),
    }
    unchanged_signature_trust_expanded = bool(added_assumptions) and (
        not diff_summary["public_contract_changed"] or any(
            isinstance(declaration := item["public_declaration"], str) and declaration not in added_or_changed_public
            for item in added_assumptions
        )
    )

    trust_violations: list[Object] = []
    for item in added_assumptions:
        path_str = " -> ".join(cast("list[str]", item["dependency_path"]))
        owner = f"package '{item['package']}'"
        if item.get("module") is not None:
            owner += f" ({item['module']}.{item.get('normalized_export', item['export'])})"
        trust_violations.append({
            **item,
            "summary": f"{owner} introduced assumption via {path_str}: {item['reason']}",
        })
    if added_assumptions:
        risk_flags.add("trust-expanded")
    if unchanged_signature_trust_expanded:
        risk_flags.add("unchanged-signature-trust-expanded")

    refusal_reasons = [f"baseline assumption ledger: {err}" for err in b_ledger_errs]
    refusal_reasons.extend(f"candidate assumption ledger: {err}" for err in c_ledger_errs)

    client_requested = client_source is not None or client_module is not None or client_rocq_check is not None
    if client_requested and client_source is None:
        if client_module is None:
            refusal_reasons.append("frozen Rocq check requires a client source or locked client module")
        else:
            baseline_client = b_closure.sources.get(client_module)
            candidate_client = c_closure.sources.get(client_module)
            if baseline_client is None or candidate_client is None:
                refusal_reasons.append(f"frozen client module '{client_module}' must be present in both locks")
            elif baseline_client != candidate_client:
                refusal_reasons.append(f"frozen client module '{client_module}' has different source bytes in the two locks")
            else:
                client_source = baseline_client
    client_source_sha256 = sha256_bytes(client_source) if client_source is not None else None

    # Frozen opaque-client replay and witness replay share a rocqchk batch.
    b_client_replayed: bool | None = None
    c_client_replayed: bool | None = None
    b_client_err: str | None = None
    c_client_err: str | None = None
    b_opaque: list[str] = []
    c_opaque: list[str] = []
    b_kernel_ax: list[str] = []
    c_kernel_ax: list[str] = []
    b_postcondition_uses: dict[str, set[int]] = {}
    c_postcondition_uses: dict[str, set[int]] = {}
    resolved_client_mod = client_module

    batch = (
        rocq_cache.BatchChecker(prefix="holdfast-pkg-evidence-")
        if replay_rocq and (client_source is not None or domain_witnesses)
        else None
    )
    batch_allowed_axioms: list[str] = []
    witness_results: list[Object] = []
    witnessed_requires: set[str] = set()
    dropped_witnesses: list[str] = []
    vacuous_findings: list[Object] = []
    kernel_replayed = False
    try:
        if client_source is not None:
            b_checked, b_mod, b_elab_err = _elaborate_client_against_closure(
                root, b_closure, b_outputs, client_source=client_source, client_module=client_module,
                postcondition_uses=b_postcondition_uses if changed_prior_postconditions else None,
            )
            c_checked, c_mod, c_elab_err = _elaborate_client_against_closure(
                root, c_closure, c_outputs, client_source=client_source, client_module=client_module,
                postcondition_uses=c_postcondition_uses if changed_prior_postconditions else None,
            )
            resolved_client_mod = b_mod or c_mod or client_module
            if b_checked is None:
                b_client_replayed = False
                b_client_err = b_elab_err
                refusal_reasons.append(f"baseline frozen client elaboration failed: {b_elab_err}")
            else:
                b_opaque = sorted(_OPAQUE_RE.findall(b_checked.gallina))
                if batch is not None:
                    b_client_replayed, b_kernel_ax, b_client_err = _replay_gallina_in_rocq(
                        b_checked.gallina,
                        stem="BaselineClient",
                        extra_rocq=client_rocq_check,
                        batch=batch,
                        batch_allowed_axioms=batch_allowed_axioms,
                    )
                    if not b_client_replayed:
                        refusal_reasons.append(f"baseline frozen client Rocq replay failed: {b_client_err}")

            if c_checked is None:
                c_client_replayed = False
                c_client_err = c_elab_err
                locked_candidate_source = c_closure.sources.get(c_mod) if c_mod is not None else None
                if locked_candidate_source is not None and locked_candidate_source != client_source:
                    refusal_reasons.append(f"candidate frozen client does not match the lock: {c_elab_err}")
                else:
                    breaking_reasons.append(f"frozen client elaboration failed on candidate: {c_elab_err}")
            else:
                c_opaque = sorted(_OPAQUE_RE.findall(c_checked.gallina))
                if batch is not None:
                    c_client_replayed, c_kernel_ax, c_client_err = _replay_gallina_in_rocq(
                        c_checked.gallina,
                        stem="CandidateClient",
                        extra_rocq=client_rocq_check,
                        batch=batch,
                        batch_allowed_axioms=batch_allowed_axioms,
                    )
                    if not c_client_replayed:
                        breaking_reasons.append(f"frozen opaque client proof failed on candidate: {c_client_err}")

        b_norm_ax = {_normalize_rocq_axiom(ax) for ax in b_kernel_ax}
        c_norm_ax = {_normalize_rocq_axiom(ax) for ax in c_kernel_ax}
        added_kernel_ax = sorted(c_norm_ax - b_norm_ax)
        removed_kernel_ax = sorted(b_norm_ax - c_norm_ax)

        # Caller-domain vacuity and witness checks.
        vacuous_findings = [
            *_detect_vacuous_domains(b_closure, b_outputs, "baseline"),
            *_detect_vacuous_domains(c_closure, c_outputs, "candidate"),
        ]
        vacuous_domain = bool(vacuous_findings)
        if vacuous_domain:
            risk_flags.add("vacuous-domain")
            refusal_reasons.extend(
                f"{finding['side']} {finding['module']}:{finding['line']}:{finding['column']} "
                f"({finding['code']}): {finding['message']}"
                for finding in vacuous_findings
            )

        for idx, witness in enumerate(domain_witnesses):
            b_ok, b_w_err, b_target = _evaluate_witness(
                root,
                b_closure,
                b_outputs,
                witness,
                index=idx,
                batch=batch,
                batch_allowed_axioms=batch_allowed_axioms,
            )
            c_ok, c_w_err, c_target = _evaluate_witness(
                root,
                c_closure,
                c_outputs,
                witness,
                index=idx,
                batch=batch,
                batch_allowed_axioms=batch_allowed_axioms,
            )
            dropped = b_ok is True and c_ok is False and witness.expected_admitted
            if dropped:
                dropped_witnesses.append(witness.name)
                risk_flags.add("witness-dropped")
                breaking_reasons.append(
                    f"domain witness '{witness.name}' admitted by baseline was rejected by candidate: {c_w_err}"
                )
            elif witness.expected_admitted and b_ok is False:
                refusal_reasons.append(
                    f"expected legal baseline witness '{witness.name}' was rejected: {b_w_err}"
                )
            elif not witness.expected_admitted and b_ok is False and c_ok is True:
                risk_flags.add("negative-witness-admitted")
                breaking_reasons.append(
                    f"negative witness '{witness.name}' was unexpectedly admitted by candidate"
                )
            if not witness.expected_admitted and b_ok is True:
                refusal_reasons.append(
                    f"negative witness '{witness.name}' was unexpectedly admitted by baseline"
                )
            for side, admitted, error in (("baseline", b_ok, b_w_err), ("candidate", c_ok, c_w_err)):
                if admitted is None:
                    refusal_reasons.append(f"{side} witness '{witness.name}' could not be evaluated: {error}")
            if b_ok is True and c_ok is True and witness.expected_admitted and b_target == c_target:
                witnessed_requires.add(f"{b_target}.{witness.declaration}")
            witness_results.append({
                "name": witness.name,
                "module": witness.module,
                "declaration": witness.declaration,
                "baseline_module": b_target,
                "candidate_module": c_target,
                "expected_admitted": witness.expected_admitted,
                "baseline_admitted": b_ok,
                "candidate_admitted": c_ok,
                "baseline_error": b_w_err,
                "candidate_error": c_w_err,
                "dropped": dropped,
            })

        if batch is not None and batch.units:
            try:
                batch.verify_all(allowed_axioms=batch_allowed_axioms)
                kernel_replayed = True
            except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired) as err:
                refusal_reasons.append(f"rocqchk verification failed: {err}")
    finally:
        if batch is not None:
            batch.close()

    unwitnessed_requires = sorted(set(cast("list[str]", diff_summary["requires_changes"])) - witnessed_requires)
    if unwitnessed_requires and not vacuous_domain:
        breaking_reasons.append(
            "precondition changed on " + ", ".join(unwitnessed_requires)
            + " without domain witnesses confirming compatibility"
        )
    uncovered_postconditions = {
        declaration: sorted(set(clauses) - b_postcondition_uses.get(declaration, set()))
        if kernel_replayed and b_client_replayed is True and c_client_replayed is True and declaration in c_postcondition_uses
        else clauses
        for declaration, clauses in changed_prior_postconditions.items()
    }
    uncovered_postconditions = {declaration: clauses for declaration, clauses in uncovered_postconditions.items() if clauses}

    incomplete_reasons: list[str] = []
    if review_api and replay_rocq:
        for module, delta in cast("dict[str, Object]", diff_summary["modules"]).items():
            directions = cast("Object", delta["semantic"])
            for row in cast("list[Object]", directions["clauses"]):
                # Only the conjunction decides compatibility when clauses move.
                if row["index"] is not None:
                    continue
                finding = f"{module}.{row['declaration']} {row['role']} {row['verdict']}"
                if row["verdict"] in ("breaking-weakening", "breaking-strengthening"):
                    breaking_reasons.append(finding)
                elif row["verdict"] not in ("equivalent", "compatible-refinement"):
                    incomplete_reasons.append(finding)
    if uncovered_postconditions:
        incomplete_reasons.append(
            "changed prior postconditions lack declaration-bound frozen caller replay on "
            + ", ".join(sorted(uncovered_postconditions))
        )
    if not replay_rocq:
        incomplete_reasons.append("Rocq replay was disabled")
    elif not client_requested and not domain_witnesses:
        incomplete_reasons.append("source verification requires a frozen caller or caller-domain witnesses")
    elif not kernel_replayed:
        incomplete_reasons.append("no unit completed Rocq and rocqchk replay")

    if refusal_reasons:
        verdict = "refused-stale-or-invalid"
    elif breaking_reasons:
        verdict = "breaking-contract-change"
    elif trust_violations or added_kernel_ax:
        verdict = "trust-policy-violation"
    elif incomplete_reasons:
        verdict = "review-incomplete"
    else:
        verdict = "compatible-source-verified"

    report: Object = {
        "schema": 1,
        "endpoint": "source-verified",
        "verdict": verdict,
        "refusal_reasons": refusal_reasons,
        "breaking_reasons": breaking_reasons,
        "incomplete_reasons": incomplete_reasons,
        "kernel_replayed": kernel_replayed,
        "trust_violations": trust_violations,
        "risk_flags": sorted(risk_flags),
        "baseline_lock_sha256": packages._sha(b_raw),
        "candidate_lock_sha256": packages._sha(c_raw),
        "baseline_root": b_closure.lock["root"],
        "candidate_root": c_closure.lock["root"],
        "contract_diff": diff_summary,
        "assumption_ledger": {
            "baseline": b_assumptions,
            "candidate": c_assumptions,
            "added_assumptions": added_assumptions,
            "removed_assumptions": removed_assumptions,
            "unchanged_signature_trust_expanded": unchanged_signature_trust_expanded,
        },
        "client_replay": {
            "requested": client_requested,
            "client_module": resolved_client_mod,
            "client_source_sha256": client_source_sha256,
            "client_rocq_check_sha256": (
                sha256_bytes(client_rocq_check.encode("utf-8")) if client_rocq_check is not None else None
            ),
            "baseline_client_replayed": b_client_replayed,
            "candidate_client_replayed": c_client_replayed,
            "baseline_client_error": b_client_err,
            "candidate_client_error": c_client_err,
            "baseline_postconditions_used": {name: sorted(uses) for name, uses in sorted(b_postcondition_uses.items())},
            "candidate_postconditions_used": {name: sorted(uses) for name, uses in sorted(c_postcondition_uses.items())},
            "uncovered_prior_postconditions": uncovered_postconditions,
            "baseline_opaque_definitions": b_opaque,
            "candidate_opaque_definitions": c_opaque,
            "baseline_kernel_assumptions": b_kernel_ax,
            "candidate_kernel_assumptions": c_kernel_ax,
            "added_kernel_assumptions": added_kernel_ax,
            "removed_kernel_assumptions": removed_kernel_ax,
        },
        "domain_checks": {
            "vacuous_domain": vacuous_domain,
            "vacuous_domain_findings": vacuous_findings,
            "witnesses": witness_results,
            "dropped_witnesses": dropped_witnesses,
        },
    }
    if review_api:
        report["api_signatures"] = {
            "baseline": public_signatures(b_raw, b_closure, b_outputs),
            "candidate": public_signatures(c_raw, c_closure, c_outputs),
        }
        packages.recheck_locked_inputs(root, baseline_ws, baseline_lock, b_raw)
        packages.recheck_locked_inputs(root, candidate_ws, candidate_lock, c_raw)
    return report


def format_human(report: Mapping[str, object]) -> str:
    """Render a concise maintenance review summary from `compare_locked_packages` output."""
    verdict = report.get("verdict", "unknown")
    endpoint = report.get("endpoint", "source-verified")
    flags = cast("list[str]", report.get("risk_flags", []))
    diff = cast("Mapping[str, object]", report.get("contract_diff", {}))
    ledger = cast("Mapping[str, object]", report.get("assumption_ledger", {}))
    replay = cast("Mapping[str, object]", report.get("client_replay", {}))
    domain = cast("Mapping[str, object]", report.get("domain_checks", {}))

    lines = [
        f"Package evidence review ({endpoint})",
        f"  verdict  : {verdict}",
        f"  baseline : {report.get('baseline_root')} ({report.get('baseline_lock_sha256')})",
        f"  candidate: {report.get('candidate_root')} ({report.get('candidate_lock_sha256')})",
        "  risks    : " + (", ".join(flags) if flags else "none detected"),
    ]

    refusals = cast("list[str]", report.get("refusal_reasons", []))
    if refusals:
        lines.append("Refusals:")
        lines.extend(f"  - {item}" for item in refusals)

    breaking = cast("list[str]", report.get("breaking_reasons", []))
    if breaking:
        lines.append("Breaking changes:")
        lines.extend(f"  - {item}" for item in breaking)
    incomplete = cast("list[str]", report.get("incomplete_reasons", []))
    if incomplete:
        lines.append("Pending evidence:")
        lines.extend(f"  - {item}" for item in incomplete)

    trust = cast("list[Mapping[str, object]]", report.get("trust_violations", []))
    removed = cast("list[Mapping[str, object]]", ledger.get("removed_assumptions", []))
    trust_heading = "Trust policy violations"
    if ledger.get("unchanged_signature_trust_expanded"):
        trust_heading += " (unchanged signature trust expanded)"
    for heading, items in ((trust_heading, trust), ("Removed assumptions", removed)):
        if items:
            lines.append(heading + ":")
        for item in items:
            path = " -> ".join(cast("list[str]", item.get("dependency_path", [])))
            owner = str(item["package"])
            if item.get("module") is not None:
                owner += f"/{item['module']}.{item['export']}"
            lines.append(f"  - {owner} via [{path}]: {item.get('reason')}")

    if diff.get("shared_modules") or diff.get("added_modules") or diff.get("removed_modules"):
        lines.append(
            f"Modules: shared={len(cast('list[object]', diff.get('shared_modules', [])))}, "
            f"added={cast('list[str]', diff.get('added_modules', []))}, "
            f"removed={cast('list[str]', diff.get('removed_modules', []))}"
        )
    theorem_matches = cast("Mapping[str, object]", diff.get("theorem_matches", {}))
    if theorem_matches:
        matches = cast("list[Mapping[str, object]]", theorem_matches["matches"])
        lines.append(f"Theorem statement matching ({theorem_matches['status']}):")
        lines.extend(f"  - {item['baseline']} -> {item['candidate']}" for item in matches)
        if theorem_matches["truncated"]:
            lines.append("  ... match limit reached")

    if replay.get("requested"):
        lines.append(
            f"Opaque client replay ({replay.get('client_module')}): "
            f"baseline={replay.get('baseline_client_replayed')}, "
            f"candidate={replay.get('candidate_client_replayed')}"
        )

    lines.extend(contract_diff.format_labels(cast("list[Object]", diff.get("named_clauses", []))))
    witnesses = cast("list[Mapping[str, object]]", domain.get("witnesses", []))
    if witnesses or domain.get("vacuous_domain"):
        dropped = cast("list[str]", domain.get("dropped_witnesses", []))
        lines.append(
            f"Domain checks: vacuous={domain.get('vacuous_domain')}, "
            f"witnesses={len(witnesses)}, dropped={dropped}"
        )

    return "\n".join(lines)
