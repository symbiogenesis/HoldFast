# SPDX-License-Identifier: Apache-2.0
"""Q25fg separate-package opaque loan interface trial and Rocq replay driver.

Checks borrow origins and client exports in locked HoldFast packages
and compares independent and joint summaries on checked paired views.
Separate finite fixtures exercise larger cleanup alphabets.

Contract owners:
- [Opaque loan interfaces](../../docs/language/loan-analysis.md#opaque-loan-interfaces)
- [Loan disclosure](../../docs/language/loan-disclosure.md)
- [Q25fg](../../docs/assurance/completion-log.md#q25fg-evaluate-opaque-loan-interfaces-in-separate-checked-packages)
- [Rocq trial](../rocq/opaque_loan_trial.v)
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, dataclass, replace
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Final, cast

from toolchain import (
    borrow_origins,
    loan_disclosure,
    loan_pair_routes,
    loans,
    mathematical_authoring,
    packages,
    parser,
    rocq_cache,
    solver_ledger,
)
from toolchain.hashing import file_sha256, sha256_bytes

OPAQUE_LOAN_TRIAL_V: Final = Path("tools/rocq/opaque_loan_trial.v")

OPAQUE_LOAN_THEOREMS: Final[tuple[str, ...]] = (
    "safe_close_order_accepted_all_routes",
    "unsafe_close_order_refused",
    "swapped_routes_require_outcome_tag",
    "forwarded_opaque_composition_sound",
    "aliased_actuals_merge_backing_events",
    "private_branch_preserves_origins_violates_joint_bound",
    "downward_closure_maximal_subsets_exact",
)

SCENARIO_NAMES: Final[tuple[str, ...]] = (
    "safe_close_order",
    "unsafe_close_order",
    "swapped_routes_hidden_vs_represented",
    "coincident_aliased_actuals",
    "forwarded_view_second_opaque_call",
    "private_branch_joint_bound_violation",
)

_VIEWS_HF: Final = """module LoanTrial.Views;

public record ByteView<region 'owner>(in<'owner> Span<byte> Bytes);

public Result<ByteView<'owner>, bool> InspectOrReset<region 'owner>(ref<'owner> Span<byte> values, usize i)
    ~> writes(values)
    requires values.CanRead && values.CanWrite
    requires values.Length == 4usize
{
    if (i < 4usize) {
        let selected = values.Slice(i, 1usize).ReadOnly();
        return Ok(ByteView(in selected));
    }
    values[0usize] = 8u8;
    return Err(false);
}

public Result<ByteView<'owner>, bool> SelectView<region 'owner>(
    in<'owner> Span<byte> left, in<'owner> Span<byte> right, bool swap
)
    ~> reads(left, right)
    requires left.CanRead && right.CanRead
    requires left.Length >= 1usize && right.Length >= 1usize
{
    if (swap) {
        let s = right.Slice(0usize, 1usize);
        return Ok(ByteView(in s));
    }
    let s = left.Slice(0usize, 1usize);
    return Ok(ByteView(in s));
}

public byte ReadViewOrZero<region 'owner>(ByteView<'owner> bv)
{
    if (bv.Bytes.CanRead && 0usize < bv.Bytes.Length) {
        return bv.Bytes[0usize];
    }
    return 0u8;
}
"""

_VIEWS_ALT_HF: Final = _VIEWS_HF.replace(
    "let s = left.Slice(0usize, 1usize);",
    "let first = left.Slice(0usize, 1usize);\n    let s = first;",
)

_FORWARD_HF: Final = """module LoanTrial.Forward;

import LoanTrial.Views as Views;

public Result<Views.ByteView<'owner>, bool> ForwardView<region 'owner>(
    in<'owner> Span<byte> primary, in<'owner> Span<byte> backup, bool swap
)
    ~> reads(primary, backup), calls(Views.SelectView)
    requires primary.CanRead && backup.CanRead
    requires primary.Length >= 1usize && backup.Length >= 1usize
{
    return Views.SelectView(in primary, in backup, swap);
}
"""

_CLIENT_HF: Final = """module LoanTrial.Client;

import LoanTrial.Views as Views;
import LoanTrial.Forward as Forward;

public byte ObserveSwapped<region 'owner>(in<'owner> Span<byte> a, in<'owner> Span<byte> b, bool swap)
    ~> reads(a, b), calls(Forward.ForwardView, Views.ReadViewOrZero)
    requires a.CanRead && b.CanRead
    requires a.Length >= 1usize && b.Length >= 1usize
{
    let res = Forward.ForwardView(in a, in b, swap);
    return match (res) {
        Ok(v) => Views.ReadViewOrZero(v),
        Err(_) => 0u8,
    };
}

public byte ObserveAliased<region 'owner>(in<'owner> Span<byte> shared, bool swap)
    ~> reads(shared), calls(Forward.ForwardView, Views.ReadViewOrZero)
    requires shared.CanRead && shared.Length >= 1usize
{
    let res = Forward.ForwardView(in shared, in shared, swap);
    return match (res) {
        Ok(v) => Views.ReadViewOrZero(v),
        Err(_) => 0u8,
    };
}
"""


@dataclass(frozen=True)
class RouteSpec:
    """One private execution route in an opaque loan interface."""

    name: str
    outcome: int
    close_edges: tuple[tuple[str, str], ...]
    backing_handles: dict[str, tuple[str, ...]]
    handle_events: dict[str, int]


@dataclass(frozen=True)
class OriginSummarySpec:
    """Per-handle origin facts and the union of prerequisites for one public outcome."""

    public_handles: tuple[str, ...]
    close_prereqs: dict[str, tuple[str, ...]]
    possible_origins: dict[str, dict[str, bool]]
    required_origins: dict[str, dict[str, bool]]
    handle_max_events: dict[str, int]


@dataclass(frozen=True)
class JointSummarySpec:
    """Outcome-indexed joint route summary retaining correlated handle sets."""

    public_handles: tuple[str, ...]
    routes: tuple[RouteSpec, ...]


def _json_bytes(value: object) -> int:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return len(encoded)


def _canonical_sha256(value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return sha256_bytes(encoded)


def derive_origin_summary(
    public_handles: tuple[str, ...],
    owners: tuple[str, ...],
    routes: tuple[RouteSpec, ...],
) -> OriginSummarySpec:
    """Project private routes onto an independent-origin summary."""
    prereqs: dict[str, set[str]] = {h: set() for h in public_handles}
    possible: dict[str, dict[str, bool]] = {o: dict.fromkeys(public_handles, False) for o in owners}
    required: dict[str, dict[str, bool]] = {o: dict.fromkeys(public_handles, bool(routes)) for o in owners}
    max_events: dict[str, int] = dict.fromkeys(public_handles, 0)

    for route in routes:
        for child, parent in route.close_edges:
            if parent in prereqs:
                prereqs[parent].add(child)
        for owner in owners:
            owned = set(route.backing_handles.get(owner, ()))
            for handle in public_handles:
                if handle in owned:
                    possible[owner][handle] = True
                else:
                    required[owner][handle] = False
        for handle in public_handles:
            max_events[handle] = max(max_events[handle], route.handle_events.get(handle, 0))

    return OriginSummarySpec(
        public_handles=public_handles,
        close_prereqs={h: tuple(sorted(prereqs[h])) for h in public_handles},
        possible_origins=possible,
        required_origins=required,
        handle_max_events=max_events,
    )


def _origins_by_outcome(
    handles: tuple[str, ...], owners: tuple[str, ...], routes: tuple[RouteSpec, ...],
) -> dict[int, OriginSummarySpec]:
    """Keep public outcome distinctions while discarding private correlations."""
    by_tag: dict[int, list[RouteSpec]] = {}
    for route in routes:
        by_tag.setdefault(route.outcome, []).append(route)
    return {tag: derive_origin_summary(handles, owners, tuple(group)) for tag, group in by_tag.items()}


def derive_joint_summary(public_handles: tuple[str, ...], routes: tuple[RouteSpec, ...]) -> JointSummarySpec:
    """Construct the outcome-indexed joint route summary."""
    return JointSummarySpec(public_handles=public_handles, routes=routes)


def _check_prereqs_script(
    public_handles: tuple[str, ...],
    prereqs: Mapping[str, Sequence[str]],
    script: Sequence[str],
) -> bool:
    inventory = set(public_handles)
    closed: set[str] = set()
    for handle in script:
        if handle not in inventory or handle in closed:
            return False
        if any(dep not in closed for dep in prereqs.get(handle, ())):
            return False
        closed.add(handle)
    return True


def check_close_origin(summary: OriginSummarySpec, script: Sequence[str]) -> bool:
    """Check a caller close script against an independent-origin summary."""
    return _check_prereqs_script(summary.public_handles, summary.close_prereqs, script)


def check_close_joint(summary: JointSummarySpec, tag: int, script: Sequence[str]) -> bool:
    """Check a caller close script against all routes sharing public outcome `tag`."""
    tagged = [route for route in summary.routes if route.outcome == tag]
    if not tagged:
        return False
    prereqs: dict[str, set[str]] = {h: set() for h in summary.public_handles}
    for route in tagged:
        for child, parent in route.close_edges:
            if parent in prereqs:
                prereqs[parent].add(child)
    return _check_prereqs_script(summary.public_handles, {k: tuple(v) for k, v in prereqs.items()}, script)


def max_backing_events_origin(summary: OriginSummarySpec, owner: str) -> int:
    """Conservative per-backing source-event bound from an independent-origin summary."""
    return _origin_bound(summary, (owner,))


def _origin_bound(summary: OriginSummarySpec, owners: tuple[str, ...]) -> int:
    """Count each handle at most once across all formal inputs bound to the same actual."""
    return sum(
        summary.handle_max_events[handle]
        for handle in summary.public_handles
        if any(summary.possible_origins[owner][handle] for owner in owners)
    )


def max_backing_events_joint(summary: JointSummarySpec, owner: str) -> int:
    """Tight per-backing source-event bound across joint feasible routes."""
    if not summary.routes:
        return 0
    best = 0
    inventory = set(summary.public_handles)
    for route in summary.routes:
        handles = {h for h in route.backing_handles.get(owner, ()) if h in inventory}
        total = sum(route.handle_events.get(h, 0) for h in handles)
        best = max(best, total)
    return best


def _compose_origins(
    first: Mapping[int, OriginSummarySpec], second: Mapping[int, OriginSummarySpec],
) -> dict[int, OriginSummarySpec]:
    """Forward per-handle facts through two calls with independently feasible public outcomes."""
    def forward(
        inputs: dict[str, dict[str, bool]], outputs: dict[str, dict[str, bool]], handles: tuple[str, ...],
    ) -> dict[str, dict[str, bool]]:
        return {
            owner: {
                handle: any(present and outputs[mid][handle] for mid, present in mids.items())
                for handle in handles
            }
            for owner, mids in inputs.items()
        }

    stride = 1 + max(second, default=0)
    composed: dict[int, OriginSummarySpec] = {}
    for left_tag, left in first.items():
        for right_tag, right in second.items():
            composed[left_tag * stride + right_tag] = OriginSummarySpec(
                right.public_handles,
                right.close_prereqs,
                forward(left.possible_origins, right.possible_origins, right.public_handles),
                forward(left.required_origins, right.required_origins, right.public_handles),
                right.handle_max_events,
            )
    return composed


def compose_joint_summaries(first: JointSummarySpec, second: JointSummarySpec) -> JointSummarySpec:
    """Compose two independent opaque summaries through forwarding (`OpaqueLoanTrial.compose_opaque_summaries`)."""
    stride = 1 + max((r.outcome for r in second.routes), default=0)
    composed_routes: list[RouteSpec] = []
    for r1 in first.routes:
        for r2 in second.routes:
            composed_backings: dict[str, tuple[str, ...]] = {}
            for owner, mid_handles in r1.backing_handles.items():
                seen: set[str] = set()
                ordered: list[str] = []
                for mid in mid_handles:
                    for out_h in r2.backing_handles.get(mid, ()):
                        if out_h not in seen:
                            seen.add(out_h)
                            ordered.append(out_h)
                composed_backings[owner] = tuple(ordered)
            composed_routes.append(
                RouteSpec(
                    name=f"{r1.name}>>{r2.name}",
                    outcome=r1.outcome * stride + r2.outcome,
                    close_edges=r2.close_edges,
                    backing_handles=composed_backings,
                    handle_events=dict(r2.handle_events),
                )
            )
    return JointSummarySpec(public_handles=second.public_handles, routes=tuple(composed_routes))


def alias_joint_owners(
    summary: JointSummarySpec,
    alias_map: Mapping[str, str],
    formal_owners: tuple[str, ...],
) -> JointSummarySpec:
    """Bind formal borrowed parameters to potentially coincident actual backings."""
    aliased_routes: list[RouteSpec] = []
    for route in summary.routes:
        merged: dict[str, list[str]] = {}
        for formal in formal_owners:
            actual = alias_map.get(formal, formal)
            bucket = merged.setdefault(actual, [])
            for handle in route.backing_handles.get(formal, ()):
                if handle not in bucket:
                    bucket.append(handle)
        aliased_routes.append(
            RouteSpec(
                name=route.name,
                outcome=route.outcome,
                close_edges=route.close_edges,
                backing_handles={k: tuple(v) for k, v in merged.items()},
                handle_events=dict(route.handle_events),
            )
        )
    return JointSummarySpec(public_handles=summary.public_handles, routes=tuple(aliased_routes))


def maximal_subsets(masks: Sequence[tuple[bool, ...]]) -> tuple[tuple[bool, ...], ...]:
    """Retain the inclusion-maximal handle masks (`OpaqueLoanTrial.maximal_subsets`)."""

    def included(smaller: tuple[bool, ...], larger: tuple[bool, ...]) -> bool:
        return all((not s_bit) or l_bit for s_bit, l_bit in zip(smaller, larger, strict=True))

    kept: list[tuple[bool, ...]] = []
    for candidate in masks:
        if any(included(candidate, other) and not included(other, candidate) for other in masks):
            continue
        if candidate not in kept:
            kept.append(candidate)
    return tuple(kept)


def _write_trial_package(
    root: Path,
    workspace: Path,
    name: str,
    revision: str,
    module: str,
    source: str,
    deps: Mapping[str, str],
    compiled: parser.Build,
) -> tuple[Path, Path]:
    pkg_dir = workspace / name / revision
    pkg_dir.mkdir(parents=True, exist_ok=True)
    manifest = (
        f'name = "{name}"\nrevision = "{revision}"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
        f'inputs = []\n\n[modules]\n"{module}" = "module.hf"\n\n[dependencies]\n'
        + "".join(f'{dep} = "{ver}"\n' for dep, ver in sorted(deps.items()))
    )
    (pkg_dir / packages.MANIFEST).write_text(manifest, encoding="utf-8", newline="\n")
    formatted = mathematical_authoring.format_syntax(compiled, source.encode("utf-8"))
    source_path = pkg_dir / "module.hf"
    source_path.write_bytes(formatted)
    lock_path = workspace / f"{name}-{revision}.lock"
    packages.lock_package(root, workspace, name, revision, lock_path)
    return source_path, lock_path


def _normalized_origins(
    origins: Sequence[borrow_origins.ReturnOrigins],
) -> dict[str, set[tuple[object, tuple[str, ...]]]]:
    return {
        item.callable: {(path.outcome, path.observed_inputs) for path in item.paths}
        for item in origins
    }


def _extract_source_loans(
    outputs: Mapping[str, packages.CheckedElaboration],
    closure: packages.Closure,
    compiled: parser.Build,
) -> dict[str, object]:
    """Derive source-level borrow-origin and lowered loan CFG evidence per module."""
    evidence: dict[str, object] = {}
    for module_name, output in outputs.items():
        source_bytes = closure.sources[module_name]
        parsed = parser.parse_source(compiled, source_bytes, surface=True)
        ast = parsed["ast"]
        fn_reports: dict[str, object] = {}
        try:
            lowered_fns = loans.lower_module(ast)
        except loans.AnalysisRefusalError:
            lowered_fns = ()
        for lowered in lowered_fns:
            report = loans.analyze(lowered.owners, lowered.graph)
            fn_reports[lowered.name] = {
                "owners": [o.name for o in lowered.owners],
                "paths": len(report.paths),
                "issues": sum(len(path.issues) for path in report.paths),
                "obligations": [ob.kind for path in report.paths for ob in path.obligations],
            }
        evidence[module_name] = {
            "instance": closure.scopes[module_name].instance,
            "source_sha256": output.source_sha256,
            "borrow_origins": borrow_origins.report(output.borrow_origins),
            "lowered_loans": fn_reports,
        }
    return evidence


def _verify_separate_packages(root: Path, *, replay_rocq: bool) -> dict[str, object]:
    """Build and verify locked `loan-views`, `loan-forward`, and `loan-client` packages."""
    t_start = time.perf_counter_ns()
    with TemporaryDirectory(prefix="holdfast-q25fg-pkg-") as tmp:
        ws = Path(tmp)
        with parser.cached_build(root) as compiled:
            views_src, views_lock = _write_trial_package(
                root, ws, "loan-views", "v1", "LoanTrial.Views", _VIEWS_HF, {}, compiled,
            )
            _, forward_lock = _write_trial_package(
                root, ws, "loan-forward", "v1", "LoanTrial.Forward", _FORWARD_HF, {"loan-views": "v1"}, compiled,
            )
            client_src, client_lock = _write_trial_package(
                root,
                ws,
                "loan-client",
                "v1",
                "LoanTrial.Client",
                _CLIENT_HF,
                {"loan-views": "v1", "loan-forward": "v1"},
                compiled,
            )
            lock_bytes, closure, outputs = packages.checked_modules(
                root, ws, client_lock, observe_borrow_origins=True, linked_proofs=True, compiled=compiled,
            )
            source_evidence = _extract_source_loans(outputs, closure, compiled)

            # Recheck the same client source against a refactored provider.
            alt_ws = ws / "alt"
            alt_ws.mkdir()
            _write_trial_package(
                root, alt_ws, "loan-views", "v1", "LoanTrial.Views", _VIEWS_ALT_HF, {}, compiled,
            )
            _write_trial_package(
                root, alt_ws, "loan-forward", "v1", "LoanTrial.Forward", _FORWARD_HF, {"loan-views": "v1"}, compiled,
            )
            _, alt_client_lock = _write_trial_package(
                root,
                alt_ws,
                "loan-client",
                "v1",
                "LoanTrial.Client",
                _CLIENT_HF,
                {"loan-views": "v1", "loan-forward": "v1"},
                compiled,
            )
            _, alt_closure, alt_outputs = packages.checked_modules(
                root, alt_ws, alt_client_lock, observe_borrow_origins=True, linked_proofs=True, compiled=compiled,
            )

        # Negative refusal control: editing callee source invalidates the locked build.
        original_views = views_src.read_bytes()
        views_src.write_bytes(original_views + b"\n")
        stale_refused = False
        try:
            packages.checked_modules(root, ws, client_lock, observe_borrow_origins=True)
        except ValueError as err:
            stale_refused = "stale package lock" in str(err)
        finally:
            views_src.write_bytes(original_views)

        # Public-contract-only Rocq unit check: retain client unit against `Local Opaque` provider definitions.
        client_unit = outputs["LoanTrial.Client"].proof_unit
        views_unit = outputs["LoanTrial.Views"].proof_unit
        forward_unit = outputs["LoanTrial.Forward"].proof_unit
        if client_unit is None or views_unit is None or forward_unit is None:
            raise ValueError("linked proof units required for separate-package trial")

        rocq_package_audit: dict[str, object] = {
            "replayed": False,
            "reported_axioms": None,
            "zero_axioms": None,
        }
        if replay_rocq:
            units = [(name, src.encode("utf-8")) for name, src in packages.proof_sources(outputs).items()]
            client_exports = [
                f"{client_unit.module}.{name}"
                for name in solver_ledger.math_exports(outputs["LoanTrial.Client"].gallina)
            ]
            axioms, compile_ns, chk_ns = rocq_cache.verify_gallina_units(
                units,
                audit_imports=(views_unit.name, forward_unit.name, client_unit.name),
                theorem_refs=client_exports,
                module_name=client_unit.module,
                allowed_axioms=(),
                audit_filename="AuditPackageClient.v",
                prefix="holdfast-q25fg-pkg-rocq-",
            )
            rocq_package_audit = {
                "replayed": True,
                "reported_axioms": axioms,
                "zero_axioms": len(axioms) == 0,
                "client_exports_audited": len(client_exports),
                "compile_seconds": compile_ns / 1e9,
                "rocqchk_seconds": chk_ns / 1e9,
                "units": [name for name, _ in units],
            }

        client_source_sha256 = file_sha256(client_src)
        client_origins = borrow_origins.report(outputs["LoanTrial.Client"].borrow_origins)
        alt_views_origins = _normalized_origins(alt_outputs["LoanTrial.Views"].borrow_origins)
        base_views_origins = _normalized_origins(outputs["LoanTrial.Views"].borrow_origins)
        views_lock_name = views_lock.name
        forward_lock_name = forward_lock.name

    elapsed_ns = time.perf_counter_ns() - t_start
    return {
        "packages": sorted(cast("dict[str, object]", closure.lock["packages"])),
        "client_lock_sha256": sha256_bytes(lock_bytes),
        "views_instance": closure.scopes["LoanTrial.Views"].instance,
        "alt_views_instance": alt_closure.scopes["LoanTrial.Views"].instance,
        "private_refactor_distinct_instance": (
            closure.scopes["LoanTrial.Views"].instance != alt_closure.scopes["LoanTrial.Views"].instance
        ),
        "private_refactor_preserves_origins": base_views_origins == alt_views_origins,
        "stale_lock_refused": stale_refused,
        "client_source_sha256": client_source_sha256,
        "views_lock_present": views_lock_name,
        "forward_lock_present": forward_lock_name,
        "client_borrow_origins": client_origins,
        "modules": source_evidence,
        "rocq_package_audit": rocq_package_audit,
        "checking_ns": elapsed_ns,
    }


def _paired_packages(root: Path, compiled: parser.Build, ws: Path, *, changed: bool) -> tuple[
    bytes, packages.Closure, dict[str, packages.CheckedElaboration],
]:
    fixtures = root / "tools/tests/fixtures"
    for package, module, deps in (
        ("pairs", "Pairs", ()), ("relay", "Relay", ("pairs",)), ("observer", "Observer", ("pairs", "relay")),
    ):
        source = (fixtures / f"loan-{package}.hf").read_text(encoding="utf-8")
        if changed and package == "pairs":
            source = source.replace("    if (swap)", "    if (extra) { return Pair(in a, in a, false); }\n    if (swap)", 1)
        _, lock = _write_trial_package(
            root, ws, f"loan-{package}", "v1", f"LoanTrial.{module}", source,
            {f"loan-{dep}": "v1" for dep in deps}, compiled,
        )
    return packages.checked_modules(
        root, ws, lock, observe_borrow_origins=True, linked_proofs=True, compiled=compiled,
    )


def _compare_packages(root: Path, *, replay_rocq: bool) -> tuple[dict[str, object], dict[str, dict[str, object]]]:
    start = time.perf_counter_ns()
    with TemporaryDirectory(prefix="holdfast-pair-packages-") as tmp, parser.cached_build(root) as compiled:
        baseline, old, original = _paired_packages(root, compiled, Path(tmp) / "baseline", changed=False)
        candidate, new, revised = _paired_packages(root, compiled, Path(tmp) / "candidate", changed=True)
        if baseline == candidate or any(old.sources[m] != new.sources[m] for m in ("LoanTrial.Observer", "LoanTrial.Relay")):
            raise ValueError("expected different locks with a fixed relay and observer")
        base = loan_pair_routes.project(original)
        changed = loan_pair_routes.project(revised)
        if base["Forward"] != changed["Forward"]:
            raise ValueError("relay routes changed")
        sites = loan_pair_routes.read_sites(original["LoanTrial.Observer"])
        if sites != loan_pair_routes.read_sites(revised["LoanTrial.Observer"]):
            raise ValueError("source events changed")
        disclosure = loan_pair_routes.cleanup(base)
        if disclosure != loan_pair_routes.cleanup(changed):
            raise ValueError("incompatible cleanup contracts")
        paired: dict[str, object] = {
            "baseline_lock_sha256": sha256_bytes(baseline), "candidate_lock_sha256": sha256_bytes(candidate),
            "source_event": "successful Sample byte index", "source_read_spans": sites,
            "baseline": loan_pair_routes.replay(original, base, replay_rocq=replay_rocq),
            "candidate": loan_pair_routes.replay(revised, changed, replay_rocq=replay_rocq),
            "cleanup": asdict(disclosure), "minimum_tags": len(disclosure.schedules),
            "native": loan_pair_routes.native_probe(root, base, changed, disclosure),
            "checking_ns": time.perf_counter_ns() - start,
        }
        scenarios = _compare_six_scenarios(base, changed, dict.fromkeys(sites, 1))
        paired["comparison_passed"] = True
    return paired, scenarios


def _evaluate_disclosure_and_abi() -> dict[str, object]:
    """Solve fixture topologies and illustrate their tag costs with an assumed layout."""
    swapped_handles = ("v0", "v1")
    swapped_routes = {"r_01": (("v0", "v1"),), "r_10": (("v1", "v0"),)}
    swapped_disc = loan_disclosure.synthesize(swapped_handles, swapped_routes)
    loan_disclosure.replay(swapped_handles, swapped_routes, swapped_disc)

    ring_handles = ("v0", "v1", "v2")
    ring_routes = {"ab": (("v0", "v1"),), "bc": (("v1", "v2"),), "ca": (("v2", "v0"),)}
    ring_disc = loan_disclosure.synthesize(ring_handles, ring_routes)
    loan_disclosure.replay(ring_handles, ring_routes, ring_disc)

    batch_3 = loan_disclosure.batch_report([4, 0, 2, 0])
    batch_7 = loan_disclosure.batch_report([8, 0, 1, 2, 3, 4, 5, 6])
    cut_3 = loan_disclosure.ring_batch_tag(4, (0, 2, 0))
    order_3 = list(loan_disclosure.ring_close_order(4, cut_3))

    swapped_bits = (len(swapped_disc.schedules) - 1).bit_length()
    ring_bits = (len(ring_disc.schedules) - 1).bit_length()
    # Assume two 16-byte slots, two single-byte fields and six padding bytes.
    fixed_abi_descriptor_bytes = 2 * 16 + 2 + 6
    return {
        "swapped_pair": {
            "handles": list(swapped_handles),
            "minimum_tags": len(swapped_disc.schedules),
            "cleanup_tag_bits": swapped_bits,
            "tags": swapped_disc.tags,
            "schedules": [list(s) for s in swapped_disc.schedules],
            "obstructions": [list(o) for o in swapped_disc.obstructions],
            "disclosure_bytes": _json_bytes(asdict(swapped_disc)),
        },
        "three_handle_ring": {
            "handles": list(ring_handles),
            "minimum_tags": len(ring_disc.schedules),
            "cleanup_tag_bits": ring_bits,
            "tags": ring_disc.tags,
            "schedules": [list(s) for s in ring_disc.schedules],
            "obstructions": [list(o) for o in ring_disc.obstructions],
            "disclosure_bytes": _json_bytes(asdict(ring_disc)),
        },
        "forwarding_batch_3_rings": {
            **batch_3,
            "selected_cut": cut_3,
            "close_order": order_3,
        },
        "forwarding_batch_7_rings": batch_7,
        "physical_descriptor": {
            "layout_source": "assumed-model",
            "measured_in_trial": False,
            "descriptor_bytes": fixed_abi_descriptor_bytes,
            "descriptor_bits": fixed_abi_descriptor_bytes * 8,
            "handle_slots": 2,
            "handle_slot_bytes": 16,
            "outcome_tag_bits": 8,
            "cleanup_tag_field_bits": 8,
            "active_cleanup_tag_bits_swapped": swapped_bits,
            "active_cleanup_tag_bits_7_rings_joint": batch_7["joint_tag_bits"],
            "active_cleanup_tag_bits_7_rings_after_local_erasure": batch_7["bits_after_local_tagging"],
            "q25fk_source": "prior-linux-arm64-three-ring-counter-fixture",
            "q25fk_native_descriptor_bytes": 104,
            "q25fk_native_tag_offset": 96,
        },
    }


def _time_check[T](fn: Callable[[], T]) -> tuple[T, int]:
    t0 = time.perf_counter_ns()
    res = fn()
    return res, time.perf_counter_ns() - t0


def _routes(
    paths: tuple[loan_pair_routes.RouteCase, ...], owners: tuple[str, ...], reads: dict[str, int],
) -> tuple[RouteSpec, ...]:
    """Expose unique feasible alternatives without private flags, code locations or path multiplicity."""
    handles = loan_pair_routes.HANDLES
    routes: dict[tuple[tuple[int, int], int | None, int], RouteSpec] = {}
    for path in paths:
        key = (path.roots, path.child, path.tag)
        if key in routes:
            continue
        edges = () if path.child is None else ((handles[path.child], handles[1 - path.child]),)
        backings = {owner: tuple(handle for handle, root in zip(handles, path.roots, strict=True) if i == root)
                    for i, owner in enumerate(owners)}
        routes[key] = RouteSpec(f"r{len(routes)}", path.tag, edges, backings, reads)
    return tuple(routes.values())


def _compare_six_scenarios(
    base: loan_pair_routes.Paths, changed: loan_pair_routes.Paths, reads: dict[str, int],
) -> dict[str, dict[str, object]]:
    """Run both checkers with identical public outcomes and demands."""
    handles = loan_pair_routes.HANDLES
    owners = ("o0", "o1")
    results: dict[str, dict[str, object]] = {}
    represented_routes = _routes(base["Nest"], owners, reads)
    safe_routes = tuple(r for r in represented_routes if r.outcome == 0)
    safe_os = derive_origin_summary(handles, owners, safe_routes)
    safe_js = derive_joint_summary(handles, safe_routes)
    safe_orig_ok, safe_orig_ns = _time_check(lambda: check_close_origin(safe_os, handles))
    safe_joint_ok, safe_joint_ns = _time_check(lambda: check_close_joint(safe_js, 0, handles))
    results["safe_close_order"] = {
        "script": list(handles),
        "independent_origin": {"accepted": safe_orig_ok, "summary_bytes": _json_bytes(asdict(safe_os)), "check_ns": safe_orig_ns},
        "joint_route": {"accepted": safe_joint_ok, "summary_bytes": _json_bytes(asdict(safe_js)), "check_ns": safe_joint_ns},
        "both_accept": safe_orig_ok is True and safe_joint_ok is True,
    }

    # 2. unsafe_close_order
    unsafe_orig_ok, unsafe_orig_ns = _time_check(lambda: check_close_origin(safe_os, handles[::-1]))
    unsafe_joint_ok, unsafe_joint_ns = _time_check(lambda: check_close_joint(safe_js, 0, handles[::-1]))
    results["unsafe_close_order"] = {
        "script": list(handles[::-1]),
        "independent_origin": {"accepted": unsafe_orig_ok, "summary_bytes": _json_bytes(asdict(safe_os)), "check_ns": unsafe_orig_ns},
        "joint_route": {"accepted": unsafe_joint_ok, "summary_bytes": _json_bytes(asdict(safe_js)), "check_ns": unsafe_joint_ns},
        "both_refuse": unsafe_orig_ok is False and unsafe_joint_ok is False,
    }

    # 3. swapped_routes_hidden_vs_represented
    hidden_routes = tuple(replace(route, outcome=0) for route in represented_routes)
    hidden_os = derive_origin_summary(handles, owners, hidden_routes)
    hidden_js = derive_joint_summary(handles, hidden_routes)
    repr_os = _origins_by_outcome(handles, owners, represented_routes)
    repr_js = derive_joint_summary(handles, represented_routes)
    perms = tuple(permutations(handles))
    hidden_orig_any, hidden_orig_ns = _time_check(lambda: any(check_close_origin(hidden_os, p) for p in perms))
    hidden_joint_any, hidden_joint_ns = _time_check(lambda: any(check_close_joint(hidden_js, 0, p) for p in perms))
    repr_orig_ok, repr_orig_ns = _time_check(
        lambda: check_close_origin(repr_os[0], handles) and check_close_origin(repr_os[1], handles[::-1])
    )
    repr_joint_ok, repr_joint_ns = _time_check(
        lambda: check_close_joint(repr_js, 0, handles) and check_close_joint(repr_js, 1, handles[::-1])
    )
    results["swapped_routes_hidden_vs_represented"] = {
        "hidden_outcome_tag_bits": 0,
        "represented_outcome_tag_bits": 1,
        "independent_origin": {
            "hidden_any_order_accepted": hidden_orig_any,
            "represented_recovers_order": repr_orig_ok,
            "summary_bytes": _json_bytes({tag: asdict(summary) for tag, summary in repr_os.items()}),
            "hidden_summary_bytes": _json_bytes(asdict(hidden_os)),
            "check_ns": hidden_orig_ns + repr_orig_ns,
        },
        "joint_route": {
            "hidden_any_order_accepted": hidden_joint_any,
            "represented_recovers_order": repr_joint_ok,
            "summary_bytes": _json_bytes(asdict(repr_js)),
            "hidden_summary_bytes": _json_bytes(asdict(hidden_js)),
            "check_ns": hidden_joint_ns + repr_joint_ns,
        },
        "joint_recovers_when_represented": (hidden_orig_any is False and hidden_joint_any is False and repr_joint_ok is True),
    }

    # 4. coincident_aliased_actuals (crossed/swapped vs grouped across 4 formals aliased to 2 actuals)
    formals = ("f0", "f1", "f2", "f3")
    alias_map = {"f0": "shared", "f1": "shared", "f2": "other", "f3": "other"}
    crossed_routes = _routes(base["Cross"], formals, reads)
    grouped_routes = _routes(base["Group"], formals, reads)
    crossed_js = derive_joint_summary(handles, crossed_routes)
    grouped_js = derive_joint_summary(handles, grouped_routes)
    crossed_os = derive_origin_summary(handles, formals, crossed_routes)
    grouped_os = derive_origin_summary(handles, formals, grouped_routes)

    (aliased_swapped, aliased_grouped), joint_alias_ns = _time_check(
        lambda: (
            max_backing_events_joint(alias_joint_owners(crossed_js, alias_map, formals), "shared"),
            max_backing_events_joint(alias_joint_owners(grouped_js, alias_map, formals), "shared"),
        )
    )
    shared = tuple(formal for formal in formals if alias_map[formal] == "shared")
    (orig_bound_swapped, orig_bound_grouped), orig_alias_ns = _time_check(
        lambda: (_origin_bound(crossed_os, shared), _origin_bound(grouped_os, shared))
    )
    results["coincident_aliased_actuals"] = {
        "budget": 1,
        "independent_origin": {
            "swapped_aliased_bound": orig_bound_swapped,
            "grouped_aliased_bound": orig_bound_grouped,
            "distinguishes_swapped_from_grouped": orig_bound_swapped != orig_bound_grouped,
            "summary_bytes": _json_bytes(asdict(crossed_os)),
            "grouped_summary_bytes": _json_bytes(asdict(grouped_os)),
            "check_ns": orig_alias_ns,
        },
        "joint_route": {
            "swapped_aliased_bound": aliased_swapped,
            "grouped_aliased_bound": aliased_grouped,
            "distinguishes_swapped_from_grouped": aliased_swapped != aliased_grouped,
            "summary_bytes": _json_bytes(asdict(crossed_js)),
            "grouped_summary_bytes": _json_bytes(asdict(grouped_js)),
            "check_ns": joint_alias_ns,
        },
    }

    # 5. forwarded_view_second_opaque_call
    baseline_routes = _routes(base["Choose"], owners, reads)
    branch_routes = _routes(changed["Choose"], owners, reads)
    first_call = derive_joint_summary(handles, baseline_routes)
    second_call = derive_joint_summary(handles, _routes(base["Forward"], handles, reads))
    first_os = _origins_by_outcome(first_call.public_handles, owners, first_call.routes)
    second_os = _origins_by_outcome(handles, first_call.public_handles, second_call.routes)
    scripts = {0: handles, 1: handles[::-1]}
    forwarded, orig_compose_ns = _time_check(lambda: _compose_origins(first_os, second_os))
    composed, joint_compose_ns = _time_check(lambda: compose_joint_summaries(first_call, second_call))
    (orig_bound, orig_scripts_ok), orig_fwd_ns = _time_check(
        lambda: (
            max(max_backing_events_origin(summary, "o0") for summary in forwarded.values()),
            all(check_close_origin(forwarded[tag], order) for tag, order in scripts.items()),
        )
    )
    (composed_bound_o0, composed_scripts_ok), joint_fwd_ns = _time_check(
        lambda: (
            max_backing_events_joint(composed, "o0"),
            all(check_close_joint(composed, tag, order) for tag, order in scripts.items()),
        )
    )
    results["forwarded_view_second_opaque_call"] = {
        "independent_origin": {
            "composed_outcome_count": len(forwarded),
            "max_backing_bound_o0": orig_bound,
            "preserves_tag_correlated_close_orders": orig_scripts_ok,
            "summary_bytes": _json_bytes({tag: asdict(summary) for tag, summary in forwarded.items()}),
            "check_ns": orig_compose_ns + orig_fwd_ns,
        },
        "joint_route": {
            "composed_route_count": len(composed.routes),
            "max_backing_bound_o0": composed_bound_o0,
            "all_composed_tags_close_safely": composed_scripts_ok,
            "summary_bytes": _json_bytes(asdict(composed)),
            "check_ns": joint_compose_ns + joint_fwd_ns,
        },
    }

    # 6. private_branch_joint_bound_violation
    budget = 1
    base_os = derive_origin_summary(handles, owners, baseline_routes)
    branch_os = derive_origin_summary(handles, owners, branch_routes)
    base_js = derive_joint_summary(handles, baseline_routes)
    branch_js = derive_joint_summary(handles, branch_routes)

    (base_orig_bound, branch_orig_bound), p_orig_ns = _time_check(
        lambda: (max_backing_events_origin(base_os, "o0"), max_backing_events_origin(branch_os, "o0"))
    )
    (base_joint_bound, branch_joint_bound), p_joint_ns = _time_check(
        lambda: (max_backing_events_joint(base_js, "o0"), max_backing_events_joint(branch_js, "o0"))
    )
    origin_identical = asdict(base_os) == asdict(branch_os)

    # Also verify downward-closure maximal subset reduction removes redundant subsets cleanly.
    masks = tuple(tuple(h in route.backing_handles["o0"] for h in handles) for route in baseline_routes)
    max_masks = maximal_subsets(masks)
    results["private_branch_joint_bound_violation"] = {
        "budget": budget,
        "origin_summary_unchanged": origin_identical,
        "baseline_origin_sha256": _canonical_sha256(asdict(base_os)),
        "branch_origin_sha256": _canonical_sha256(asdict(branch_os)),
        "independent_origin": {
            "baseline_bound_o0": base_orig_bound,
            "branch_bound_o0": branch_orig_bound,
            "baseline_within_budget": base_orig_bound <= budget,
            "branch_within_budget": branch_orig_bound <= budget,
            "detected_regression": base_orig_bound <= budget < branch_orig_bound,
            "baseline_summary_bytes": _json_bytes(asdict(base_os)),
            "summary_bytes": _json_bytes(asdict(branch_os)),
            "check_ns": p_orig_ns,
        },
        "joint_route": {
            "baseline_bound_o0": base_joint_bound,
            "branch_bound_o0": branch_joint_bound,
            "baseline_within_budget": base_joint_bound <= budget,
            "branch_within_budget": branch_joint_bound <= budget,
            "detected_regression": base_joint_bound <= budget < branch_joint_bound,
            "baseline_summary_bytes": _json_bytes(asdict(base_js)),
            "summary_bytes": _json_bytes(asdict(branch_js)),
            "check_ns": p_joint_ns,
        },
        "maximal_subsets_retained": [list(m) for m in max_masks],
    }
    if not (safe_orig_ok and safe_joint_ok and not unsafe_orig_ok and not unsafe_joint_ok
            and not hidden_orig_any and not hidden_joint_any and repr_orig_ok and repr_joint_ok
            and orig_bound_swapped == orig_bound_grouped == 2 and (aliased_swapped, aliased_grouped) == (1, 2)
            and orig_scripts_ok and composed_scripts_ok and set(forwarded) == set(scripts)
            and len(composed.routes) == 4 and (orig_bound, composed_bound_o0) == (2, 1)
            and origin_identical and base_orig_bound == branch_orig_bound == 2
            and (base_joint_bound, branch_joint_bound) == (1, 2)):
        raise ValueError("checked package summaries disagree with the six frozen client expectations")
    return results


def _replay_rocq_trial(root: Path) -> dict[str, object]:
    """Verify `tools/rocq/opaque_loan_trial.v` under Rocq 9.3.0 + `Print Assumptions` + `rocqchk`."""
    v_path = root / OPAQUE_LOAN_TRIAL_V
    source_text = v_path.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(source_text)
    ledger_entries = solver_ledger.ledger(source_text)
    if ledger_entries:
        raise ValueError(f"opaque_loan_trial.v must declare zero solver axioms: {ledger_entries}")
    theorem_refs = [f"OpaqueLoanTrial.{name}" for name in OPAQUE_LOAN_THEOREMS]
    axioms, compile_ns, chk_ns = rocq_cache.verify_gallina_units(
        [(v_path.name, source_text.encode("utf-8"))],
        audit_imports=("opaque_loan_trial",),
        theorem_refs=theorem_refs,
        module_name="OpaqueLoanTrial",
        allowed_axioms=(),
        audit_filename="AuditOpaqueLoanTrial.v",
        prefix="holdfast-opaque-loan-trial-",
    )
    return {
        "replayed": True,
        "source_path": str(OPAQUE_LOAN_TRIAL_V).replace("\\", "/"),
        "source_sha256": file_sha256(v_path),
        "kernel_profile_ok": True,
        "theorem_count": len(OPAQUE_LOAN_THEOREMS),
        "theorems": list(OPAQUE_LOAN_THEOREMS),
        "reported_axioms": axioms,
        "zero_axioms": len(axioms) == 0,
        "compile_seconds": compile_ns / 1e9,
        "rocqchk_seconds": chk_ns / 1e9,
    }


def qualify_opaque_loan_trial(root: Path, *, replay_rocq: bool = True) -> dict[str, object]:
    """Run the Q25fg separate-package opaque loan interface trial and return its qualification record."""
    resolved_root = root.resolve()
    t_total = time.perf_counter_ns()
    paired, scenarios = _compare_packages(resolved_root, replay_rocq=replay_rocq)
    package_evidence = _verify_separate_packages(resolved_root, replay_rocq=replay_rocq)
    disclosure_evidence = _evaluate_disclosure_and_abi()

    if replay_rocq:
        rocq_replay = _replay_rocq_trial(resolved_root)
    else:
        v_path = resolved_root / OPAQUE_LOAN_TRIAL_V
        source_text = v_path.read_text(encoding="utf-8")
        solver_ledger.check_kernel_profile(source_text)
        rocq_replay = {
            "replayed": False,
            "source_path": str(OPAQUE_LOAN_TRIAL_V).replace("\\", "/"),
            "source_sha256": file_sha256(v_path),
            "kernel_profile_ok": not solver_ledger.ledger(source_text),
            "theorem_count": len(OPAQUE_LOAN_THEOREMS),
            "theorems": list(OPAQUE_LOAN_THEOREMS),
            "reported_axioms": None,
            "zero_axioms": None,
        }

    total_ns = time.perf_counter_ns() - t_total
    return {
        "schema": 2,
        "trial": "Q25fg",
        "production_admission": False,
        "decision": "compare-independent-origins-and-joint-routes-on-locked-pairs",
        "evidence_scope": {
            "package_trial": "locked-source-borrow-origins-and-client-exports",
            "scenarios": "checked-paired-returns-and-guarded-source-reads",
            "disclosure_and_abi": "explicit-cleanup-fixtures-and-assumed-layout",
            "routes_derived_from_packages": True,
            "summary_bytes": "compact-json",
            "check_ns": "single-sample-query-time-including-composition-for-forwarding",
        },
        "open_dependencies": [
            "Q25aq: target-ABI purecap linking and capability-bound proof correspondence",
        ],
        "package_trial": package_evidence,
        "paired_packages": paired,
        "disclosure_and_abi": disclosure_evidence,
        "scenarios": scenarios,
        "rocq_replay": rocq_replay,
        "sufficiency_boundaries": {
            "where_independent_origin_insufficient": [
                "coincident_aliased_actuals: marginal origin sets over-approximate swapped routes as aliased (bound 2 vs tight 1)",
                "private_branch_joint_bound_violation: adding a correlated multi-handle branch preserves all possible/required origin booleans while breaching the joint per-backing budget",
            ],
            "within_assumed_tag_field": [
                "seven rings need seven bits after local tagging and three with joint tagging, both within the assumed byte",
            ],
            "where_fixed_abi_insufficient": [
                "hidden route-dependent cleanup order without a represented public cleanup-tag bit",
                "unbounded dynamic view inventories exceeding the fixed descriptor handle-slot count",
            ],
        },
        "total_seconds": total_ns / 1e9,
    }


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for the Q25fg opaque loan interface trial."""
    argp = argparse.ArgumentParser(description="Run the Q25fg separate-package opaque loan interface trial.")
    argp.add_argument("--no-rocq", dest="replay_rocq", action="store_false", help="Skip Rocq 9.3.0 + rocqchk replay.")
    argp.add_argument("--output", type=Path, help="Optional JSON output file path.")
    args = argp.parse_args(argv)

    root = Path(__file__).resolve().parents[2]
    report = qualify_opaque_loan_trial(root, replay_rocq=args.replay_rocq)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output is not None:
        args.output.write_text(rendered, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
