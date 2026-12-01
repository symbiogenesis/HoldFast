# SPDX-License-Identifier: Apache-2.0
"""Compare fixed and natural grade checks on a locked print-preview client."""

import hashlib
import json
import re
import tempfile
import time
import tomllib
from pathlib import Path
from typing import Literal, cast

from tests.graded_certificate import verify_source_certificate
from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded_client import _fmt, _parser_command
from tests.test_holdfast_packages import _write
from toolchain import proofenv, rocq_cache

_FIXTURES = TOOLS / "tests" / "fixtures"
_DOMAIN = re.compile(r" @ Nat(?:Exact|Bound)\(\d+(?:, \d+)?\)")
Domain = Literal["NatExact", "NatBound"]
Edit = Literal["computation", "dependency", "same_value"]
_READ_TRACE = """
Inductive charge_expr :=
| Mark
| Lit (n : nat)
| Add (l r : charge_expr)
| Mul (l r : charge_expr).

Fixpoint charge_eval (marks : nat) (e : charge_expr) : nat * nat :=
  match e with
  | Mark => (marks, 1)
  | Lit n => (n, 0)
  | Add l r =>
      let '(a, left_reads) := charge_eval marks l in
      let '(b, right_reads) := charge_eval marks r in
      (a + b, left_reads + right_reads)
  | Mul l r =>
      let '(a, left_reads) := charge_eval marks l in
      let '(b, right_reads) := charge_eval marks r in
      (a * b, left_reads + right_reads)
  end.
"""


def _replace(source: str, old: str, new: str, expected: int = 1) -> str:
    edited, count = re.subn(re.escape(old), lambda _: new, source)
    ensure(count == expected, f"expected {expected} occurrences of {old!r}, got {count}")
    return edited


def _grades(source: str, domain: Domain) -> str:
    for old, new, count in (
        ("Nat marks", f"Nat marks @ {domain}(3)", 1),
        ("Nat columns", f"Nat columns @ {domain}(0)", 1),
        ("Nat inkColumns", f"Nat inkColumns @ {domain}(0, 1)", source.count("Nat inkColumns")),
        ("> printable,", f"> printable @ {domain}(1),", 1),
        ("> ink\n", f"> ink @ {domain}(0)\n", 1),
    ):
        source = _replace(source, old, new, count)
    return source


def _charge_trace(source: Path, expected_digest: str) -> str:
    status, output, error = _parser_command(["parse", "--surface", str(source)])
    ensure(status == 0, error)
    report = json.loads(output)
    ensure(report["source_sha256"] == expected_digest, "read trace source differs from locked provider")
    [body] = [decl["value"] for decl in report["ast"]["declarations"] if decl["name"]["text"] == "PlateCharge"]

    def render(term: dict[str, object]) -> str:
        match term:
            case {"kind": "name", "name": {"text": "marks"}}:
                return "Mark"
            case {"kind": "nat", "value": int() | str() as value}:
                return f"(Lit {int(value)})"
            case {"kind": "binary", "operator": {"text": "+" | "*" as op}, "left": dict() as lhs, "right": dict() as rhs}:
                constructor = "Add" if op == "+" else "Mul"
                return f"({constructor} {render(lhs)} {render(rhs)})"
            case _:
                raise AssertionError(f"unexpected expression in charge trace: {term}")

    return render(body)


def _replay(gallina: str, label: str, trace: str, refusal: Edit | None = None) -> int:
    [namespace] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)

    def definition(name: str) -> str:
        [symbol] = re.findall(rf"^Definition (\w+_{name}) :", gallina, re.MULTILINE)
        return str(symbol)

    charge = definition("Charge")
    deliver = definition("Deliver")
    preview = definition("Preview")
    charges = "Fail " if refusal == "computation" else ""
    reads = "Fail " if refusal in {"computation", "same_value"} else ""
    interface = "Fail " if refusal == "dependency" else ""
    value_proof = "fun marks => eq_refl" if refusal != "same_value" else """ltac:(
    intro marks; rewrite <- charge_trace_matches_emitted_value; cbn [charge_eval fst];
    rewrite !HoldFastNat.mul_succ_r, HoldFastNat.mul_0_r; reflexivity)"""
    audit = ["preview_returns_panels", "charge_trace_matches_emitted_value"]
    if not reads:
        audit.append("plate_reads_three_marks")
    if refusal != "computation":
        audit.append("plate_has_three_impressions")
    if refusal != "dependency":
        audit.append("preview_extent_ignores_ink_columns")
    rocq_cache.replay_gallina(label, gallina, f"""
Import {namespace}.
{_READ_TRACE}
Theorem charge_trace_matches_emitted_value :
  forall marks, fst (charge_eval marks {trace}) = {charge} marks.
Proof. reflexivity. Qed.
{reads}Definition plate_reads_three_marks :
  forall marks, snd (charge_eval marks {trace}) = 3 := fun marks => eq_refl.
{charges}Definition plate_has_three_impressions :
  forall marks, {charge} marks = marks + marks + marks := {value_proof}.
{interface}Definition preview_extent_ignores_ink_columns :
  forall columns inkColumns,
    @holdfast_Vec nat (columns + columns) -> @holdfast_Vec nat inkColumns ->
    @holdfast_Vec nat (columns + columns) := {deliver}.
Theorem preview_returns_panels :
  forall columns (panels : @holdfast_Vec nat (columns + columns))
    (ink : @holdfast_Vec nat columns),
    {preview} columns panels ink = panels.
Proof. reflexivity. Qed.
""" + "".join(f"Print Assumptions {name}.\n" for name in audit),
        expected_reports=len(audit), audit_module=label)
    return len(audit)


def _check_demands(workspace: Path, layout: Path, domain: Domain) -> None:
    identity = hashlib.sha256(layout.read_bytes()).hexdigest()
    status, output, error = _parser_command(["check-grades", str(layout), "Deliver", "--domain", domain])
    ensure(status == 0, error)
    report = json.loads(output)
    ensure(report["source_sha256"] == identity, "stale provider grade evidence")
    binders = report["binders"]
    observed = [(binder["name"], binder["computation"], binder["type"]) for binder in binders]
    ensure(observed == [("columns", 0, 4), ("inkColumns", 0, 1), ("printable", 1, 0), ("ink", 0, 0)],
           f"{domain} provider demand: {observed}")
    columns = {"name": "columns", "span": binders[0]["span"], "uses": 2}
    ink_columns = {"name": "inkColumns", "span": binders[1]["span"], "uses": 1}
    ensure(binders[2]["annotation_type_uses"] == report["result_type_uses"] == [columns]
           and binders[3]["annotation_type_uses"] == [ink_columns],
           f"{domain} output type depends on the wrong index")
    verify_source_certificate(workspace, report["kernel_sha256"], report["gallina"], "source_check_core_sound")

    status, output, error = _parser_command(["check-grades", str(layout), "PlateCharge", "--domain", domain])
    ensure(status == 0, error)
    report = json.loads(output)
    ensure(report["source_sha256"] == identity, "stale impression grade evidence")
    [marks] = report["binders"]
    ensure((marks["name"], marks["computation"], marks["type"]) == ("marks", 3, 0),
           f"{domain} impression demand: {marks}")
    verify_source_certificate(workspace, report["kernel_sha256"], report["gallina"], "source_check_core_sound")


def _compare_domain(
    workspace: Path,
    layout_source: str,
    preview_source: str,
    edits: tuple[tuple[Edit, str, str, int, str, str], ...],
    domain: Domain | None,
) -> dict[str, float | int]:
    label = domain or "Fixed"
    provider = _write(workspace, "layout", "v1", {}, "PrintLayout") / "module.hf"
    client = _write(workspace, "preview", "v1", {"layout": "v1"}, "PrintPreview") / "module.hf"
    lock = workspace / "preview.lock.json"
    bundle = workspace / "preview.json"
    timings: dict[str, float | int] = {}

    def command(name: str, arguments: list[str], reason: str = "", binder: str = "") -> None:
        started = time.perf_counter()
        result, output, error = _parser_command(arguments)
        timings[name] = time.perf_counter() - started
        if reason:
            ensure(result == 1 and not output and reason in error and binder in error, error)
            if binder:
                location = re.search(r":(\d+):(\d+): grade: module 'PrintLayout':", error)
                if location is None:
                    raise AssertionError(error)
                lines = provider.read_text(encoding="utf-8").splitlines()
                ensure(binder in lines[int(location[1]) - 1], error)
        else:
            ensure(result == 0, error)

    def write(path: Path, text: str) -> None:
        path.write_text(text, encoding="utf-8")
        _fmt(path)

    def relock(phase: str) -> None:
        command(f"{phase}_lock_s", ["lock-package", str(workspace), "preview", "v1", "--output", str(lock)])

    def build(phase: str, reason: str = "", binder: str = "") -> None:
        command(f"{phase}_build_s", ["build-package", str(workspace), str(lock), "--output", str(bundle)], reason, binder)

    def replay(phase: str, refusal: Edit | None = None) -> None:
        result = json.loads(bundle.read_bytes())
        exact_lock = lock.read_bytes()
        ensure(result["lock_sha256"] == hashlib.sha256(exact_lock).hexdigest(), "replay did not use the trial lock")
        bound_source = json.loads(exact_lock)["packages"]["layout"]["files"]["module.hf"]
        trace_started = time.perf_counter()
        trace = _charge_trace(provider, bound_source)
        timings[f"{phase}_trace_projection_s"] = time.perf_counter() - trace_started
        modules = result["modules"]
        if domain is not None:
            for module, name in (("PrintLayout", "PlateCharge"), ("PrintLayout", "Deliver"),
                                 ("PrintPreview", "Charge"), ("PrintPreview", "Preview")):
                ensure(f"Graded replay {name} {domain}: SHA256" in modules[module],
                       f"locked source did not retain {domain} evidence for {name}")
        started = time.perf_counter()
        declarations = _replay(modules["PrintPreview"], label + phase.title(), trace, refusal)
        timings[f"{phase}_replay_s"] = time.perf_counter() - started
        if phase == "initial":
            timings["contract_declarations"] = declarations

    candidate_layout = _grades(layout_source, domain) if domain else layout_source
    candidate_preview = _grades(preview_source, domain) if domain else preview_source
    ensure(_DOMAIN.sub("", candidate_layout) == layout_source and _DOMAIN.sub("", candidate_preview) == preview_source,
           "comparison changed the implementation or interface")
    timings["annotations"] = len(_DOMAIN.findall(candidate_layout + candidate_preview))
    write(provider, candidate_layout)
    write(client, candidate_preview)
    relock("initial")
    build("initial")
    replay("initial")
    if domain:
        started = time.perf_counter()
        _check_demands(workspace, provider, domain)
        timings["certificate_replay_s"] = time.perf_counter() - started
    initial = bundle.read_bytes()
    source_refusals = 0
    repair_edits = 0
    for edit, old, new, occurrences, reason, binder in edits:
        write(provider, _replace(candidate_layout, old, new, occurrences))
        build(f"{edit}_stale", "stale")
        ensure(bundle.read_bytes() == initial, "stale source replaced the accepted bundle")
        relock(edit)
        if domain:
            build(edit, reason, binder)
            ensure(bundle.read_bytes() == initial, "invalid graded source replaced the accepted bundle")
            source_refusals += 1
        else:
            build(edit)
            replay(edit, edit)
        write(provider, candidate_layout)
        relock(f"{edit}_repair")
        build(f"{edit}_repair")
        ensure(bundle.read_bytes() == initial, "restored source did not restore the accepted bundle")
        replay(f"{edit}_repair")
        repair_edits += occurrences
    if domain is None:
        write(provider, _replace(layout_source, edits[0][1], "marks * 3"))
        relock("same_value")
        build("same_value")
        replay("same_value", "same_value")
    timings["source_refusals"] = source_refusals
    timings["repair_edits"] = repair_edits
    return timings


def _print_preview_grading() -> None:
    config = tomllib.loads((_FIXTURES / "print-preview-trial.toml").read_text(encoding="utf-8"))
    thresholds = config["thresholds"]
    controls = cast("dict[str, str]", config["controls"])
    layout = (_FIXTURES / "fixed-print-layout.hf").read_text(encoding="utf-8")
    preview = (_FIXTURES / "fixed-print-preview.hf").read_text(encoding="utf-8")
    edits: tuple[tuple[Edit, str, str, int, str, str], ...] = (
        ("computation", controls["computation_old"], controls["computation_new"], 1, "computation demand", "marks"),
        ("dependency", controls["dependency_old"], controls["dependency_new"], 2, "type-use demand", "inkColumns"),
    )
    metrics: dict[str, dict[str, float | int]] = {}
    domains: tuple[Domain, ...] = ("NatExact", "NatBound")
    ensure(list(domains) == config["domains"], "trial changed the frozen grade domains")
    ensure(config["locked_prover"] == proofenv.ROCQ_VERSION, "trial changed the frozen prover")
    with tempfile.TemporaryDirectory(prefix="holdfast-print-preview-") as temporary:
        for domain in (None, *domains):
            label = domain or "Fixed"
            metrics[label] = _compare_domain(Path(temporary) / label, layout, preview, edits, domain)
    for domain in domains:
        observed = metrics[domain]
        ensure(observed["annotations"] <= metrics["Fixed"]["annotations"] + thresholds["additional_annotations"],
               f"{domain} exceeds the frozen annotation budget")
        ensure(observed["source_refusals"] == thresholds["source_refusals_per_domain"],
               f"{domain} missed the frozen source-refusal benefit")
        ensure(observed["contract_declarations"] <= metrics["Fixed"]["contract_declarations"]
               + thresholds["additional_contract_declarations"], f"{domain} requires additional contract proofs")
        ensure(observed["repair_edits"] <= metrics["Fixed"]["repair_edits"] + thresholds["additional_repair_edits"],
               f"{domain} requires additional repair edits")
    print(json.dumps(metrics, sort_keys=True))


def cases() -> list[Case]:
    return [Case("locked print preview compares natural grades against fixed modes",
                 _print_preview_grading, lane="toolchain")]
