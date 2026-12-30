# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for assurance presets, mixed-assurance linking, and policy refusals."""

import json
import re
import tomllib
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    assurance_presets,
    mathematical_authoring,
    package_evidence,
    packages,
    parser,
    rocq_cache,
    solver_ledger,
)
from toolchain.ast import HoldFastError
from toolchain.cli import holdfast_parser
from toolchain.jsonutil import json_digest

INDEPENDENT_CASES = True

ROOT = TOOLS.parent


def _write_pkg(
    workspace: Path,
    name: str,
    revision: str,
    deps: dict[str, str],
    modules: dict[str, str],
    *,
    extra_inputs: dict[str, bytes] | None = None,
) -> Path:
    base = workspace / name / revision
    base.mkdir(parents=True, exist_ok=True)
    mod_entries: list[str] = []
    for index, (mod_name, source_text) in enumerate(modules.items()):
        rel = f"mod_{index}.hf"
        (base / rel).write_text(source_text, encoding="utf-8")
        mod_entries.append(f'"{mod_name}" = "{rel}"\n')
    input_names: list[str] = []
    if extra_inputs is not None:
        for rel, content in sorted(extra_inputs.items()):
            (base / rel).write_bytes(content)
            input_names.append(rel)
    inputs_toml = ", ".join(f'"{item}"' for item in input_names)
    deps_toml = "".join(f'{dep} = "{rev}"\n' for dep, rev in sorted(deps.items()))
    manifest = (
        f'name = "{name}"\n'
        f'revision = "{revision}"\n'
        f'edition = "math-2"\n'
        f'target = "rocq-gallina"\n'
        f"inputs = [{inputs_toml}]\n"
        f"[modules]\n"
        + "".join(mod_entries)
        + f"[dependencies]\n{deps_toml}"
    )
    (base / packages.MANIFEST).write_text(manifest, encoding="utf-8")
    return base


def _lock_root(workspace: Path, root_pkg: str, root_rev: str, lock_path: Path, *, format_root: bool = True) -> None:
    if format_root:
        manifest = tomllib.loads((workspace / root_pkg / root_rev / packages.MANIFEST).read_text(encoding="utf-8"))
        with parser.cached_build(ROOT) as compiled:
            for rel in manifest["modules"].values():
                path = workspace / root_pkg / root_rev / rel
                path.write_bytes(mathematical_authoring.format_syntax(compiled, path.read_bytes()))
    packages.lock_package(ROOT, workspace, root_pkg, root_rev, lock_path)


def _find_claim(report: assurance_presets.AssuranceReport, module: str, declaration: str, clause_role: str | None = None) -> assurance_presets.ClaimRecord:
    for claim in report.claims:
        if claim.module == module and claim.declaration == declaration and (
            clause_role is None or claim.clause_role == clause_role
        ):
            return claim
    raise AssertionError(f"missing claim for {module}.{declaration} ({clause_role})")


def _grant(lock: Path, path: list[str], name: str, kind: str = "external") -> dict[str, object]:
    owner = json.loads(lock.read_bytes())["packages"][path[-1]]
    return {"path": path, "name": name, "kind": kind, "instance": owner["instance"]}


def _ordinary_service_trial() -> None:
    # Each request occupies two fields. Reserve a status slot for every
    # request and payload slots only for the two declared opcodes.
    expected = {
        (2, 0): 2,
        (2, 1): 3,
        (2, 2): 1,
        (2, 255): 1,
        (0, 1): 1,
        (1, 1): 1,
        (3, 1): 1,
    }
    service = """module Replies.Service;
import Replies.Request as Request;
import Replies.Queue as Queue;
public Nat ReplyCount(Nat fields, Nat opcode, Nat item, Nat spare)
{
    let request = Request.Parse(fields, opcode);
    let pending = Queue.Collect(request, item, spare);
    let count = Queue.PayloadCount(pending);
    return 1 + count;
}
"""
    with TemporaryDirectory() as temporary:
        workspace = Path(temporary)
        request = _write_pkg(workspace, "reply-request", "v1", {}, {
            "Replies.Request": """module Replies.Request;
public union Request { Invalid; PrimaryOnly; WithBackup; }
public definition Request Parse(Nat fields, Nat opcode) =>
    if (fields != 2) Invalid
    else if (opcode == 0) PrimaryOnly
    else if (opcode == 1) WithBackup
    else Invalid;
""",
        })
        queue = _write_pkg(workspace, "reply-queue", "v1", {"reply-request": "v1"}, {
            "Replies.Queue": """module Replies.Queue;
import Replies.Request as Request;
public union Batch { Empty; Single(Nat Item); Pair(Nat Item, Nat Spare); }
public definition Batch Collect(Request.Request request, Nat item, Nat spare) => match (request) {
    Request.Invalid => Empty,
    Request.PrimaryOnly => Single(item),
    Request.WithBackup => Pair(item, spare),
};
public definition Nat PayloadCount(Batch pending) => match (pending) {
    Empty => 0,
    Single(_) => 1,
    Pair(_, _) => 2,
};
""",
        })
        provider = _write_pkg(
            workspace, "replies", "v1", {"reply-request": "v1", "reply-queue": "v1"},
            {"Replies.Service": service},
        )
        client = _write_pkg(workspace, "reservation", "v1", {"replies": "v1"}, {
            "Reservation": """module Reservation;
import Replies.Service as Service;
public Nat RequiredSlots(Nat fields, Nat opcode) => Service.ReplyCount(fields, opcode, 17, 29);
""",
        }) / "mod_0.hf"
        proof = _write_pkg(workspace, "reply-proof", "v1", {"replies": "v1"}, {
            "ReplyProof": """module ReplyProof;
import Replies.Service as Service;
public lemma ReplyHasSlot(Nat fields, Nat opcode, Nat item, Nat spare)
    ensures Service.ReplyCount(fields, opcode, item, spare) >= 1
    proof { assert Service.ReplyCount(fields, opcode, item, spare) >= 1; }
""",
        }) / "mod_0.hf"
        provider_lock = workspace / "provider.json"
        client_lock = workspace / "client.json"
        proof_lock = workspace / "proof.json"
        safe_policy = assurance_presets.parse_policy({"preset": "safe"})
        contracted_policy = assurance_presets.parse_policy({
            "preset": "contracted", "selected_claims": ["Replies.Service.ReplyCount"],
        })
        _lock_root(workspace, "reply-request", "v1", workspace / "request.json")
        _lock_root(workspace, "reply-queue", "v1", workspace / "queue.json")
        _lock_root(workspace, "replies", "v1", provider_lock)
        _lock_root(workspace, "reservation", "v1", client_lock)
        _lock_root(workspace, "reply-proof", "v1", proof_lock)
        unchanged_paths = (client, proof, request / "mod_0.hf", queue / "mod_0.hf")
        unchanged_sources = {path: path.read_bytes() for path in unchanged_paths}

        safe = assurance_presets.evaluate_package_assurance(ROOT, workspace, client_lock, safe_policy, replay=True)
        ensure(safe.status == "accepted", f"Safe refused: {safe.violations}")
        baseline = _find_claim(safe, "Replies.Service", "ReplyCount", "baseline")
        ensure(baseline.status == "established" and baseline.endpoint == "source-verified", f"{baseline}")
        ensure(not any(claim.declaration == "ReplyCount" and claim.clause_role == "ensures" for claim in safe.claims),
               "Safe exported a functional guarantee absent from the service")
        _, _, safe_outputs = packages.checked_modules(ROOT, workspace, client_lock)
        try:
            packages.checked_modules(ROOT, workspace, proof_lock)
        except HoldFastError as error:
            ensure("assertion could not be established" in str(error) and "ReplyProof" in str(error), str(error))
        else:
            raise AssertionError("the caller proof used an unpublished Safe guarantee")

        service_path = provider / "mod_0.hf"
        service_path.write_text(service.replace(
            "Nat spare)\n{", "Nat spare)\n    ensures result >= 1\n{",
        ).replace("    return 1 + count;", "    assert 1 + count >= 1;\n    return 1 + count;"), encoding="utf-8")
        _lock_root(workspace, "replies", "v1", provider_lock)
        _lock_root(workspace, "reservation", "v1", client_lock, format_root=False)
        _lock_root(workspace, "reply-proof", "v1", proof_lock, format_root=False)
        for path, source in unchanged_sources.items():
            ensure(path.read_bytes() == source, f"promotion changed {path.relative_to(workspace)}")
        contracted = assurance_presets.evaluate_package_assurance(
            ROOT, workspace, client_lock, contracted_policy, replay=True,
        )
        ensure(contracted.status == "accepted", f"Contracted refused: {contracted.violations}")
        claim = _find_claim(contracted, "Replies.Service", "ReplyCount", "ensures")
        ensure(claim.status == "established" and claim.endpoint == "source-verified" and not claim.assumptions,
               f"{claim}")
        evidence = assurance_presets.format_declaration_evidence(claim)
        ensure("subject: Replies.Service.ReplyCount (ensures)" in evidence and "endpoint: source-verified" in evidence,
               evidence)
        _, _, contracted_outputs = packages.checked_modules(ROOT, workspace, client_lock)
        _, _, proof_outputs = packages.checked_modules(ROOT, workspace, proof_lock)

        batch = rocq_cache.BatchChecker(prefix="holdfast-ordinary-service-")
        service_operations: dict[str, str] = {}
        client_operations: dict[str, str] = {}
        try:
            for stem, outputs in (("Safe", safe_outputs), ("Contracted", contracted_outputs)):
                gallina = outputs["Reservation"].gallina
                [module] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
                [operation] = re.findall(r"^Definition (\w+_RequiredSlots) :", gallina, re.MULTILINE)
                [reply_count] = re.findall(r"^Definition (\w+_ReplyCount) :", gallina, re.MULTILINE)
                checks = "".join(
                    f"Example slots_{fields}_{opcode} : {module}.{operation} {fields} {opcode} = {slots} := eq_refl.\n"
                    for (fields, opcode), slots in expected.items()
                )
                unit, result, _ = batch.compile_gallina(stem, f"{gallina}\n{checks}")
                ensure(result.returncode == 0, result.stdout + result.stderr)
                batch.register(unit)
                service_operations[stem] = f"{unit}.{module}.{reply_count}"
                client_operations[stem] = f"{unit}.{module}.{operation}"

            unit, result, _ = batch.compile_gallina("SameComputation", f"""Require Safe Contracted.
Example same_service : forall fields opcode item spare,
  {service_operations['Safe']} fields opcode item spare = {service_operations['Contracted']} fields opcode item spare
  := fun _ _ _ _ => eq_refl.
Example same_caller : forall fields opcode,
  {client_operations['Safe']} fields opcode = {client_operations['Contracted']} fields opcode := fun _ _ => eq_refl.
""")
            ensure(result.returncode == 0, result.stdout + result.stderr)
            batch.register(unit)

            gallina = proof_outputs["ReplyProof"].gallina
            [module] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
            [operation] = re.findall(r"^Definition (\w+_ReplyCount) :", gallina, re.MULTILINE)
            [lemma] = re.findall(r"^Definition (\w+_ReplyHasSlot) :", gallina, re.MULTILINE)
            unit, result, _ = batch.compile_gallina("OpaqueCaller", f"""{gallina}
Import {module}.
Opaque {operation}.
Example promised_slot : forall fields opcode item spare, Nat.leb 1 ({operation} fields opcode item spare) = true := {lemma}.
Print Assumptions promised_slot.
""")
            ensure(result.returncode == 0, result.stdout + result.stderr)
            solver_ledger.audit(result.stdout + result.stderr, 1, module, ())
            batch.register(unit)
            batch.verify_all()
        finally:
            batch.close()


def _policy_parsing_and_validation() -> None:
    safe = assurance_presets.parse_policy({"preset": "safe"})
    ensure(safe.preset == "safe" and safe.endpoint == "source-verified", f"unexpected safe policy: {safe}")
    toml_policy = tomllib.loads("""
[assurance]
preset = "complete"
scope = "release-implementation-closure"
required_properties = ["memory-safety", "functional"]
pending_required_goals = "reject"
project_added_axioms = "reject"
approved_environment = ["spec/environment-assumptions"]

[evidence]
endpoint = "production-qualified-image"
""")
    complete = assurance_presets.parse_policy(toml_policy)
    ensure(
        complete.preset == "complete"
        and complete.endpoint == "production-qualified-image"
        and complete.approved_environment == ("spec/environment-assumptions",),
        f"unexpected sectioned policy parse: {complete}",
    )
    for bad_value in (
        {"preset": "strict"},
        {"preset": "safe", "endpoint": "unqualified-bytes"},
        {"preset": "safe", "pending_required_goals": "ignore"},
        {"preset": "safe", "project_added_axioms": "trust-all"},
        {"preset": "safe", "unknown_key": 1},
        {"scope": "baseline"},
    ):
        with raises(ValueError, msg=f"accepted invalid policy value {bad_value!r}"):
            assurance_presets.parse_policy(bad_value)
    for bad_type in (
        {"preset": 123},
        {"preset": "safe", "required_properties": "functional"},
        {"preset": "safe", "approved_environment": [1]},
        {"preset": "safe", "selected_claims": "Main.Fn"},
    ):
        with raises(TypeError, msg=f"accepted invalid policy type {bad_type!r}"):
            assurance_presets.parse_policy(bad_type)


def _presets_safe_contracted_complete_with_replay() -> None:
    with TemporaryDirectory() as tmp:
        ws = Path(tmp)
        _write_pkg(
            ws,
            "verified-core",
            "v1",
            {},
            {
                "Core.Math": """module Core.Math;
public definition u32 Identity(u32 x)
    ~> none
    ensures result == x
    => x;
public definition u32 Helper(u32 x) ~> none => x;
""",
            },
        )
        _write_pkg(
            ws,
            "app",
            "v1",
            {"verified-core": "v1"},
            {
                "App": """module App;
import Core.Math as Core;
public u32 UseCore(u32 x)
    ~> calls(Core.Identity)
    ensures result == x
{
    let r = Core.Identity(x);
    return r;
}
public u32 Ordinary(u32 x)
    ~> calls(Core.Helper)
    => Core.Helper(x);
""",
            },
        )
        lock = ws / "lock.json"
        _lock_root(ws, "app", "v1", lock)

        # Safe accepts both uncontracted Ordinary and proved UseCore.
        safe_pol = assurance_presets.parse_policy({"preset": "safe"})
        safe_rep = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, safe_pol, replay=True)
        ensure(safe_rep.status == "accepted", f"safe policy refused valid closure: {safe_rep.violations}")
        ensure(_find_claim(safe_rep, "App", "Ordinary", "baseline").status == "established",
               "ordinary function under safe should have established baseline")
        ensure(_find_claim(safe_rep, "App", "UseCore", "ensures").status == "established",
               "proved contract under safe should be established")
        ordinary = _find_claim(safe_rep, "App", "Ordinary", "baseline")
        ensure(not assurance_presets.licenses_optimization(ordinary, ordinary.binding_sha256),
               "baseline language checking licensed a proof-dependent optimization")

        # Contracted needs a proved App.UseCore contract. Unselected App.Ordinary keeps its baseline interface.
        contracted_ok = assurance_presets.parse_policy({
            "preset": "contracted",
            "selected_claims": ["App.UseCore", "Core.Math.Identity"],
        })
        contracted_rep = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, contracted_ok, replay=True)
        ensure(contracted_rep.status == "accepted", f"contracted refused valid selection: {contracted_rep.violations}")

        # Contracted refuses when an uncontracted function is placed in selected_claims.
        contracted_bad = assurance_presets.parse_policy({
            "preset": "contracted",
            "selected_claims": ["App.Ordinary"],
        })
        contracted_bad_rep = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, contracted_bad)
        ensure(contracted_bad_rep.status == "refused", "contracted accepted uncontracted selected claim")
        ensure(_find_claim(contracted_bad_rep, "App", "Ordinary").status == "unestablished",
               "selected uncontracted claim was not marked unestablished")

        # Complete refuses because Core.Math.Helper and App.Ordinary lack functional contracts.
        complete_pol = assurance_presets.parse_policy({"preset": "complete"})
        complete_bad = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol)
        ensure(complete_bad.status == "refused", "complete accepted missing functional coverage")
        ensure(bool(complete_bad.coverage["missing_coverage"]), "complete report omitted missing coverage")

        # Upgrading Core.Math.Helper and App.Ordinary to proved contracts passes Complete + Rocq + rocqchk.
        _write_pkg(
            ws,
            "verified-core",
            "v1",
            {},
            {
                "Core.Math": """module Core.Math;
public definition u32 Identity(u32 x)
    ~> none
    ensures result == x
    => x;
public definition u32 Helper(u32 x)
    ~> none
    ensures result == x
    => x;
""",
            },
        )
        _write_pkg(
            ws,
            "app",
            "v1",
            {"verified-core": "v1"},
            {
                "App": """module App;
import Core.Math as Core;
public u32 UseCore(u32 x)
    ~> calls(Core.Identity)
    ensures result == x
{
    let r = Core.Identity(x);
    return r;
}
public u32 Ordinary(u32 x)
    ~> calls(Core.Helper)
    ensures result == x
{
    let r = Core.Helper(x);
    return r;
}
""",
            },
        )
        _lock_root(ws, "app", "v1", lock)
        complete_ok = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol, replay=True)
        ensure(complete_ok.status == "accepted", f"complete refused fully proved closure: {complete_ok.violations}")
        ensure(complete_ok.coverage["claim_counts"] == {
            "established": 4,
            "checked-on-success": 0,
            "conditional": 0,
            "unestablished": 0,
        }, f"unexpected complete claim counts: {complete_ok.coverage}")
        encoded = json.dumps(complete_ok.to_dict())
        ensure('"status": "accepted"' in encoded, "AssuranceReport.to_dict() was not clean JSON")


def _complete_refuses_empty_public_caller_domain() -> None:
    source = """module Domains;
definition Nat Private(Nat n)
    requires n < 4
    requires n >= 4
    => n;
public definition Nat Identity(Nat n)
    ~> none
    requires n >= 4
    ensures result == n
    ensures n < 2 ==> result == n
    => n;
"""
    complete = assurance_presets.parse_policy({"preset": "complete"})
    safe = assurance_presets.parse_policy({"preset": "safe"})
    with TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        lock = workspace / "lock.json"
        _write_pkg(workspace, "domains", "v1", {}, {"Domains": source})
        _lock_root(workspace, "domains", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(ROOT, workspace, lock, complete, replay=True)
        ensure(report.status == "accepted", f"guard vacuity or a private requirement blocked release: {report.violations}")

        contradictory = source.replace("    ~> none\n", "    ~> none\n    requires n < 4\n")
        _write_pkg(workspace, "domains", "v2", {}, {"Domains": contradictory})
        _lock_root(workspace, "domains", "v2", lock)
        report = assurance_presets.evaluate_package_assurance(ROOT, workspace, lock, safe, replay=True)
        ensure(report.status == "accepted", f"ordinary assurance refused an advisory finding: {report.violations}")

        report = assurance_presets.evaluate_package_assurance(ROOT, workspace, lock, complete)
        ensure(report.status == "refused", "complete accepted a proven empty public caller domain")
        claim = _find_claim(report, "Domains", "Identity", "ensures")
        ensure(claim.status == "unestablished" and "empty caller domain" in claim.reason
               and claim.reason in report.violations, f"missing located refusal for the public export: {report.violations}")
        ensure(not assurance_presets.licenses_optimization(claim, claim.binding_sha256),
               "an empty-domain claim cannot license optimization")
        module = workspace / "domains/v2/mod_0.hf"
        module.write_bytes(module.read_bytes().replace(b"\n", b"\r"))
        _lock_root(workspace, "domains", "v2", lock, format_root=False)
        with_cr = assurance_presets.evaluate_package_assurance(ROOT, workspace, lock, complete)
        ensure(_find_claim(with_cr, "Domains", "Identity", "ensures").reason == claim.reason,
               "bare CR changed the location of the contradictory requirement")


def _all_four_statuses_and_evidence_formatting() -> None:
    with TemporaryDirectory() as tmp:
        ws = Path(tmp)
        hal_assumptions = json.dumps({
            "assumptions": [
                {
                    "name": "BoundedClockTick",
                    "provenance": "spec/environment-assumptions",
                    "kind": "environment",
                    "declarations": ["ReadClock"],
                }
            ]
        }).encode("utf-8")
        _write_pkg(
            ws,
            "hal",
            "v1",
            {},
            {
                "Hal": """module Hal;
public definition u32 ReadClock(u32 seed)
    ~> none
    ensures result == seed
    => seed;
""",
            },
            extra_inputs={"assumptions.json": hal_assumptions},
        )
        _write_pkg(
            ws,
            "svc",
            "v1",
            {"hal": "v1"},
            {
                "Svc": """module Svc;
import Hal as H;
public u32 PureId(u32 x)
    ~> none
    ensures result == x
    => x;
public Result<u32, bool> ValidatePos(u32 x)
    ~> none
    ensures match (result) { Ok(v) => v > 0u32, Err(_) => true, }
{
    if (x > 0u32) {
        return Ok(x);
    }
    return Err(false);
}
public u32 SampleClock(u32 x)
    ~> calls(H.ReadClock)
    ensures result == x
{
    let r = H.ReadClock(x);
    return r;
}
""",
            },
        )
        lock = ws / "lock.json"
        _lock_root(ws, "svc", "v1", lock)
        pol = assurance_presets.parse_policy({
            "preset": "complete",
            "approved_environment": ["spec/environment-assumptions"],
        })
        rep = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, pol, replay=True)
        ensure(rep.status == "accepted", f"expected accepted report with approved env assumption: {rep.violations}")

        c_est = _find_claim(rep, "Svc", "PureId", "ensures")
        c_chk = _find_claim(rep, "Svc", "ValidatePos", "ensures")
        c_cond = _find_claim(rep, "Svc", "SampleClock", "ensures")
        ensure(c_est.status == "established", f"expected established, got {c_est}")
        ensure(c_chk.status == "checked-on-success" and c_chk.establishing_outcome == "Ok",
               f"expected checked-on-success (Ok), got {c_chk}")
        ensure(c_cond.status == "conditional" and "BoundedClockTick" in c_cond.assumptions,
               f"expected conditional with BoundedClockTick, got {c_cond}")
        ensure("svc -> hal" in c_cond.assumption_paths,
               f"missing dependency path svc -> hal in {c_cond.assumption_paths}")

        # Produce an unestablished claim via solver-trusted exported ensures.
        _write_pkg(
            ws,
            "svc",
            "v1",
            {"hal": "v1"},
            {
                "Svc": """module Svc;
public u32 SolverOnly(u32 a, u32 b)
    requires a <= 10u32
    requires b <= 10u32
    ensures result <= 20u32
    => a + b;
""",
            },
        )
        _lock_root(ws, "svc", "v1", lock)
        refused = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, pol)
        c_unest = _find_claim(refused, "Svc", "SolverOnly", "ensures")
        ensure(c_unest.status == "unestablished", f"expected unestablished, got {c_unest}")

        t_est = assurance_presets.format_declaration_evidence(c_est)
        t_chk = assurance_presets.format_declaration_evidence(c_chk)
        t_cond = assurance_presets.format_declaration_evidence(c_cond)
        t_unest = assurance_presets.format_declaration_evidence(c_unest)
        ensure("Evidence: Established" in t_est and "endpoint: source-verified" in t_est, t_est)
        ensure("Evidence: Checked on success" in t_chk and "outcome: Ok" in t_chk, t_chk)
        ensure("Evidence: Conditional" in t_cond and "BoundedClockTick" in t_cond and "svc -> hal" in t_cond, t_cond)
        ensure("Evidence: Unestablished" in t_unest and "reason:" in t_unest, t_unest)


def _q25bq_refusals_and_downgrade_and_freshness() -> None:
    with TemporaryDirectory() as tmp:
        ws = Path(tmp)
        # 1. Unproved/solver-trusted exported ensures refused under ALL presets, including safe.
        _write_pkg(
            ws,
            "solverpkg",
            "v1",
            {},
            {
                "SolverMod": """module SolverMod;
public u32 BoundedSum(u32 a, u32 b)
    requires a <= 10u32
    requires b <= 10u32
    ensures result <= 20u32
    => a + b;
""",
            },
        )
        lock = ws / "lock.json"
        _lock_root(ws, "solverpkg", "v1", lock)
        for preset_name in ("safe", "contracted", "complete"):
            pol = assurance_presets.parse_policy({"preset": preset_name})
            rep = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, pol, replay=True)
            ensure(rep.status == "refused", f"preset {preset_name} accepted solver-trusted exported ensures")
            ensure(
                len(rep.violations) == 1
                and rep.violations[0].startswith("unestablished exported ensures on 'SolverMod.BoundedSum'"),
                f"expected policy refusal after successful Rocq replay, got {rep.violations}",
            )
            claim = _find_claim(rep, "SolverMod", "BoundedSum", "ensures")
            ensure(claim.status == "unestablished", f"wrong status under {preset_name}: {claim}")
            ensure(not assurance_presets.licenses_optimization(claim, claim.binding_sha256),
                   "unestablished claim must never license optimization")

        # 2. Flag-only downgrade refusal vs explicit source/lock contract change.
        _write_pkg(
            ws,
            "contractpkg",
            "v1",
            {},
            {
                "ContractMod": """module ContractMod;
public definition u32 Id(u32 x)
    ~> none
    ensures result == x
    => x;
""",
            },
        )
        _lock_root(ws, "contractpkg", "v1", lock)
        complete_pol = assurance_presets.parse_policy({"preset": "complete"})
        safe_pol = assurance_presets.parse_policy({"preset": "safe"})
        prev_complete = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol, replay=True)
        ensure(prev_complete.status == "accepted", f"expected accepted complete baseline: {prev_complete.violations}")

        downgraded = assurance_presets.evaluate_package_assurance(
            ROOT, ws, lock, safe_pol, previous_report=prev_complete.to_dict()
        )
        ensure(downgraded.status == "refused", "flag-only downgrade from complete to safe was accepted")
        ensure(any("flag-only downgrade" in v for v in downgraded.violations),
               f"missing downgrade violation: {downgraded.violations}")

        # Explicit source + lock change removing the exported contract succeeds under safe.
        _write_pkg(
            ws,
            "contractpkg",
            "v1",
            {},
            {"ContractMod": "module ContractMod;\npublic u32 Id(u32 x) ~> none => x;\n"},
        )
        _lock_root(ws, "contractpkg", "v1", lock)
        explicit_safe = assurance_presets.evaluate_package_assurance(
            ROOT, ws, lock, safe_pol, previous_report=prev_complete.to_dict()
        )
        ensure(explicit_safe.status == "accepted", f"explicit source contract removal refused: {explicit_safe.violations}")

        # 3. Open goals cannot establish public claims, even with allow-scratch.
        _write_pkg(
            ws,
            "holepkg",
            "v1",
            {},
            {
                "HoleMod": """module HoleMod;
public u32 WithHole(u32 x)
    ~> none
    ensures result == x
    => ?missing;
""",
            },
        )
        _lock_root(ws, "holepkg", "v1", lock, format_root=False)
        for pending in ("reject", "allow-scratch"):
            pol = assurance_presets.parse_policy({"preset": "safe", "pending_required_goals": pending})
            rep = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, pol)
            ensure(rep.status == "refused", f"open typed hole accepted with pending={pending}")
            ensure(_find_claim(rep, "HoleMod", "WithHole").status == "unestablished",
                   "open hole claim not marked unestablished")

        _write_pkg(
            ws,
            "assertpkg",
            "v1",
            {},
            {
                "AssertMod": """module AssertMod;
public u32 BadAssert(u32 x)
    ~> none
    ensures result != x
{
    assert x != x;
    return x;
}
""",
            },
        )
        _lock_root(ws, "assertpkg", "v1", lock)
        scratch = assurance_presets.parse_policy({"preset": "safe", "pending_required_goals": "allow-scratch"})
        rep_assert = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, scratch)
        ensure(rep_assert.status == "refused"
               and any("assertion could not be established" in reason for reason in rep_assert.violations),
               f"proof goal escaped scratch as a contract fact: {rep_assert.violations}")
        ensure(_find_claim(rep_assert, "AssertMod", "BadAssert", "ensures").status == "unestablished",
               "unresolved assertion established an exported postcondition")

        _write_pkg(
            ws,
            "safetypkg",
            "v1",
            {},
            {"Safety": "module Safety;\npublic u8 Add(u8 a, u8 b) ~> none => a + b;\n"},
        )
        _lock_root(ws, "safetypkg", "v1", lock)
        rep_safety = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, scratch)
        ensure(rep_safety.status == "refused" and any("overflow" in reason for reason in rep_safety.violations),
               f"unresolved operation safety did not refuse at the overflow check: {rep_safety.violations}")
        ensure(_find_claim(rep_safety, "Safety", "Add").status == "unestablished",
               "unresolved overflow still established baseline safety")

        # 4. Unapproved transitive internal solver axiom & hidden external assumption.
        _write_pkg(
            ws,
            "leaf-axiom",
            "v1",
            {},
            {
                "LeafAx": """module LeafAx;
internal u32 InternalSolver(u32 a, u32 b)
    requires a <= 10u32
    requires b <= 10u32
    ensures result <= 20u32
    => a + b;
public definition u32 Id(u32 x)
    ~> none
    ensures result == x
    => x;
""",
            },
        )
        _write_pkg(
            ws,
            "top-axiom",
            "v1",
            {"leaf-axiom": "v1"},
            {
                "TopAx": """module TopAx;
import LeafAx as L;
public u32 Run(u32 x)
    ~> calls(L.Id)
    ensures result == x
    => L.Id(x);
""",
            },
        )
        _lock_root(ws, "top-axiom", "v1", lock)
        rep_ax = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol)
        ensure(rep_ax.status == "refused", "complete accepted transitive project/solver axiom")
        ensure(any("leaf-axiom" in v and "axiom" in v.lower() for v in rep_ax.violations),
               f"missing transitive axiom violation: {rep_ax.violations}")

        # Hidden assumption (no provenance / unapproved provenance) rejected.
        hidden_input = json.dumps({
            "assumptions": [{"name": "SecretHardwareQuirk", "provenance": ""}]
        }).encode("utf-8")
        _write_pkg(
            ws,
            "hiddenpkg",
            "v1",
            {},
            {"Hidden": "module Hidden;\npublic u32 F(u32 x) ~> none ensures result == x => x;\n"},
            extra_inputs={"assumptions.json": hidden_input},
        )
        _lock_root(ws, "hiddenpkg", "v1", lock)
        rep_hidden = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, safe_pol)
        ensure(rep_hidden.status == "refused", "hidden assumption without provenance was accepted")

        # 5. Stale evidence freshness & licenses_optimization after proof removal / changes.
        _write_pkg(
            ws,
            "optpkg",
            "v1",
            {},
            {
                "OptMod": """module OptMod;
public u32 Fast(u32 x)
    ~> none
    ensures result == x
    => x;
""",
            },
        )
        _lock_root(ws, "optpkg", "v1", lock)
        rep_opt = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol, replay=True)
        ensure(rep_opt.status == "accepted", f"expected accepted optpkg: {rep_opt.violations}")
        claim_opt = _find_claim(rep_opt, "OptMod", "Fast", "ensures")
        ensure(assurance_presets.licenses_optimization(claim_opt, claim_opt.binding_sha256),
               "established current claim should license optimization")
        preview = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol)
        unchecked = _find_claim(preview, "OptMod", "Fast", "ensures")
        ensure(preview.status == "refused" and unchecked.status == "unestablished"
               and "requires Rocq and rocqchk replay" in unchecked.reason, f"unexpected preview: {preview.violations}")
        ensure(not assurance_presets.licenses_optimization(claim_opt, unchecked.binding_sha256),
               "prior proof licensed optimization in a build with replay disabled")

        with patch.object(assurance_presets, "_replay_outputs_in_rocq", return_value=(["kernel rejected fixture"], {})):
            failed = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol, replay=True)
        failed_claim = _find_claim(failed, "OptMod", "Fast", "ensures")
        ensure(failed.status == "refused" and failed_claim.status == "unestablished"
               and failed_claim.reason == "kernel rejected fixture", f"unexpected failed replay: {failed.violations}")
        ensure(not assurance_presets.licenses_optimization(claim_opt, failed_claim.binding_sha256),
               "prior proof licensed optimization after replay failed")

        full_policy = assurance_presets.parse_policy({
            "preset": "complete", "required_properties": ["functional", "bounded-memory"],
        })
        missing = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, full_policy, replay=True)
        ensure(missing.status == "refused" and missing.coverage["missing_property_evidence"] == ["bounded-memory"],
               f"Complete accepted a bound with no evidence producer: {missing.violations}")
        fresh_ok, _ = assurance_presets.verify_evidence_freshness(
            rep_opt.to_dict(), rep_opt.lock_sha256, rep_opt.closure_sha256, complete_pol
        )
        ensure(fresh_ok, "current report should verify fresh")
        for field in ("policy", "claims"):
            incomplete = rep_opt.to_dict()
            del incomplete[field]
            fresh, reason = assurance_presets.verify_evidence_freshness(
                incomplete, rep_opt.lock_sha256, rep_opt.closure_sha256, complete_pol,
            )
            ensure(not fresh, f"report missing {field} passed freshness: {reason}")
        altered = rep_opt.to_dict()
        altered["claims"] = []
        fresh, reason = assurance_presets.verify_evidence_freshness(
            altered, rep_opt.lock_sha256, rep_opt.closure_sha256, complete_pol,
        )
        ensure(not fresh, f"report with removed claims passed freshness: {reason}")

        for label, args in (
            ("lock change", ("0" * 64, rep_opt.closure_sha256, complete_pol)),
            ("closure change", (rep_opt.lock_sha256, "1" * 64, complete_pol)),
            ("preset change", (rep_opt.lock_sha256, rep_opt.closure_sha256, safe_pol)),
            (
                "endpoint change",
                (
                    rep_opt.lock_sha256,
                    rep_opt.closure_sha256,
                    assurance_presets.parse_policy({"preset": "complete", "endpoint": "artifact-connected"}),
                ),
            ),
        ):
            is_fresh, reason = assurance_presets.verify_evidence_freshness(rep_opt.to_dict(), *args)
            ensure(not is_fresh, f"freshness check passed despite {label}: {reason}")

        # Removing proof invalidates optimization licensing.
        _write_pkg(
            ws,
            "optpkg",
            "v1",
            {},
            {"OptMod": "module OptMod;\npublic u32 Fast(u32 x) ~> none => x;\n"},
        )
        _lock_root(ws, "optpkg", "v1", lock)
        rep_after = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, safe_pol)
        claim_after = _find_claim(rep_after, "OptMod", "Fast")
        ensure(not assurance_presets.licenses_optimization(claim_opt, claim_after.binding_sha256),
               "stale optimization license survived proof removal")


def _q25bq_invariant_and_evidence_endpoint_refusals() -> None:
    with TemporaryDirectory() as tmp:
        ws = Path(tmp)
        lock = ws / "lock.json"
        source = """module Handles;
public record Handle(Nat Id, bool Open) invariant Open;

public Handle OpenHandle(Nat id) ~> none => Handle(id, true);
"""
        _write_pkg(ws, "handles", "v1", {}, {"Handles": source})
        _lock_root(ws, "handles", "v1", lock)
        safe = assurance_presets.parse_policy({"preset": "safe"})
        report = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, safe, replay=True)
        ensure(report.status == "accepted", f"supported invariant did not replay: {report.violations}")
        for endpoint in ("artifact-connected", "production-qualified", "production-qualified-image"):
            requested = assurance_presets.parse_policy({"preset": "safe", "endpoint": endpoint})
            report = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, requested)
            ensure(report.status == "refused" and report.violations[0].startswith(f"missing evidence for endpoint '{endpoint}'"),
                   f"source-only evidence accepted at {endpoint}: {report.violations}")
            claim = _find_claim(report, "Handles", "OpenHandle")
            ensure(claim.status == "unestablished" and claim.establishing_outcome is None,
                   f"claim was promoted to {endpoint}: {claim}")
            ensure(not assurance_presets.licenses_optimization(claim, claim.binding_sha256),
                   f"unsupported evidence at {endpoint} licensed optimization")

        invented = source.replace("Handle(id, true)", "Handle(id, false)")
        _write_pkg(ws, "handles", "v1", {}, {"Handles": invented})
        _lock_root(ws, "handles", "v1", lock)
        report = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, safe)
        ensure(report.status == "refused" and any("record 'Handle' invariant" in reason for reason in report.violations),
               f"invented invariant did not refuse at its proof obligation: {report.violations}")
        claim = _find_claim(report, "Handles", "OpenHandle")
        ensure(claim.status == "unestablished", f"unsupported invariant yielded an established claim: {claim}")


def _q25bp_mixed_assurance_linking() -> None:
    with TemporaryDirectory() as tmp:
        ws = Path(tmp)
        # 1. Safe caller -> Complete provider with precondition discharge + Validating wrapper.
        _write_pkg(
            ws,
            "verified-lib",
            "v1",
            {},
            {
                "Lib": """module Lib;
public u32 GuardedCopy(u32 x)
    ~> none
    requires x > 0u32
    ensures result == x
    => x;
public Result<u32, bool> ValidateNonZero(u32 x)
    ~> none
    ensures match (result) { Ok(v) => v > 0u32, Err(_) => true, }
{
    if (x > 0u32) {
        return Ok(x);
    }
    return Err(false);
}
""",
            },
        )
        _write_pkg(
            ws,
            "safe-caller",
            "v1",
            {"verified-lib": "v1"},
            {
                "Caller": """module Caller;
import Lib as L;
public u32 CallValidated(u32 x) ~> calls(L.ValidateNonZero, L.GuardedCopy) {
    match (L.ValidateNonZero(x)) {
        Ok(v) => {
            if (v > 0u32) {
                return L.GuardedCopy(v);
            }
            return 0u32;
        },
        Err(_) => {
            return 0u32;
        },
    }
}
""",
            },
        )
        lock = ws / "lock.json"
        _lock_root(ws, "safe-caller", "v1", lock)
        safe_pol = assurance_presets.parse_policy({"preset": "safe"})
        rep_safe = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, safe_pol, replay=True)
        ensure(rep_safe.status == "accepted", f"safe caller -> complete provider failed: {rep_safe.violations}")
        wrapper_claim = _find_claim(rep_safe, "Lib", "ValidateNonZero", "ensures")
        ensure(wrapper_claim.status == "checked-on-success" and wrapper_claim.establishing_outcome == "Ok",
               f"expected checked-on-success on validating wrapper: {wrapper_claim}")
        ensure(not assurance_presets.licenses_optimization(wrapper_claim, wrapper_claim.binding_sha256),
               "checked-on-success must not license unconditional optimization")

        # 2. Complete caller -> Safe provider cannot invent stronger guarantees or bypass missing contracts.
        _write_pkg(
            ws,
            "safe-provider",
            "v1",
            {},
            {"SafeLib": "module SafeLib;\npublic u32 RawStep(u32 x) ~> none => x;\n"},
            extra_inputs={"assurance.toml": b'preset = "safe"\n'},
        )
        _write_pkg(
            ws,
            "complete-caller",
            "v1",
            {"safe-provider": "v1"},
            {
                "StrongClient": """module StrongClient;
import SafeLib as S;
public u32 Invented(u32 x)
    ~> calls(S.RawStep)
    ensures result == x
    => S.RawStep(x);
""",
            },
        )
        _lock_root(ws, "complete-caller", "v1", lock)
        complete_pol = assurance_presets.parse_policy({"preset": "complete"})
        rep_invented = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol)
        ensure(rep_invented.status == "refused", "complete caller invented guarantee from uncontracted safe provider")

        # Even without inventing an ensures clause on StrongClient, complete refuses safe-provider under complete closure.
        _write_pkg(
            ws,
            "complete-caller",
            "v1",
            {"safe-provider": "v1"},
            {
                "StrongClient": """module StrongClient;
import SafeLib as S;
public u32 Forward(u32 x)
    ~> calls(S.RawStep)
    => S.RawStep(x);
""",
            },
        )
        _lock_root(ws, "complete-caller", "v1", lock)
        rep_mixed_bad = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol)
        ensure(rep_mixed_bad.status == "refused", "complete accepted safe-marked dependency without functional contracts")

        # 3. Foreign-boundary invalidation across transitive dependency edge.
        foreign_v1 = json.dumps({
            "assumptions": [{"name": "ForeignAbiV1", "provenance": "spec/foreign-c", "declarations": ["ReadPort"]}]
        }).encode("utf-8")
        _write_pkg(
            ws,
            "ffi",
            "v1",
            {},
            {"Ffi": "module Ffi;\npublic definition u32 ReadPort(u32 p) ~> none ensures result == p => p;\n"},
            extra_inputs={"assumptions.json": foreign_v1},
        )
        _write_pkg(
            ws,
            "mid",
            "v1",
            {"ffi": "v1"},
            {"Mid": "module Mid;\nimport Ffi as F;\npublic definition u32 Proxy(u32 p) ~> calls(F.ReadPort) ensures result == p => F.ReadPort(p);\n"},
        )
        _write_pkg(
            ws,
            "top",
            "v1",
            {"mid": "v1"},
            {"Top": "module Top;\nimport Mid as M;\npublic u32 Entry(u32 p) ~> calls(M.Proxy) ensures result == p { let r = M.Proxy(p); return r; }\n"},
        )
        _lock_root(ws, "top", "v1", lock)
        pol_env = assurance_presets.parse_policy({
            "preset": "complete",
            "foreign_grants": [_grant(lock, ["top", "mid", "ffi"], "ForeignAbiV1")],
        })
        rep_ffi_v1 = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, pol_env, replay=True)
        ensure(rep_ffi_v1.status == "accepted", f"expected accepted conditional foreign closure: {rep_ffi_v1.violations}")
        top_claim = _find_claim(rep_ffi_v1, "Top", "Entry", "ensures")
        ensure(top_claim.status == "conditional" and "top -> mid -> ffi" in top_claim.assumption_paths,
               f"expected transitive path 'top -> mid -> ffi', got {top_claim}")
        unapproved = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, complete_pol, replay=True)
        unapproved_claim = _find_claim(unapproved, "Top", "Entry", "ensures")
        ensure(unapproved.status == "refused" and unapproved_claim.status == "unestablished"
               and "unapproved external assumption" in unapproved_claim.reason,
               f"unexpected assumption verdict: {unapproved.violations}")
        ensure(not assurance_presets.licenses_optimization(unapproved_claim, unapproved_claim.binding_sha256),
               "a proof with an unapproved foreign assumption licensed optimization")

        # Update foreign boundary assumption -> invalidates prior freshness and binding.
        foreign_v2 = json.dumps({
            "assumptions": [{"name": "ForeignAbiV2", "provenance": "spec/foreign-c", "declarations": ["ReadPort"]}]
        }).encode("utf-8")
        _write_pkg(
            ws,
            "ffi",
            "v1",
            {},
            {"Ffi": "module Ffi;\npublic definition u32 ReadPort(u32 p) ~> none ensures result == p => p;\n"},
            extra_inputs={"assumptions.json": foreign_v2},
        )
        _lock_root(ws, "top", "v1", lock)
        stale = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, pol_env)
        ensure(stale.status == "refused" and "ForeignAbiV2" in str(stale.violations), str(stale.violations))
        renewed = assurance_presets.parse_policy({
            "preset": "complete",
            "foreign_grants": [_grant(lock, ["top", "mid", "ffi"], "ForeignAbiV2")],
        })
        rep_ffi_v2 = assurance_presets.evaluate_package_assurance(ROOT, ws, lock, renewed, replay=True)
        ensure(rep_ffi_v2.status == "accepted", f"expected accepted v2 foreign closure: {rep_ffi_v2.violations}")
        fresh_v1, _ = assurance_presets.verify_evidence_freshness(
            rep_ffi_v1.to_dict(), rep_ffi_v2.lock_sha256, rep_ffi_v2.closure_sha256, pol_env
        )
        ensure(not fresh_v1, "foreign boundary change did not invalidate prior evidence freshness")


def _scoped_assumptions_follow_private_helpers() -> None:
    with TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        _write_pkg(
            workspace, "device", "v1", {},
            {"Device": """module Device;
definition u32 ReadPort(u32 x) ~> none => x;
definition u32 LocalRead(u32 x) ~> calls(ReadPort) => ReadPort(x);
public definition u32 ReadThrough(u32 x)
    ~> calls(LocalRead)
    ensures result == x
    => LocalRead(x);
public definition u32 Unrelated(u32 x) ~> none ensures result == x => x;
public definition u32 Shadow(u32 ReadPort) ~> none ensures result == ReadPort => ReadPort;
"""},
            extra_inputs={"assumptions.json": json.dumps({"assumptions": [{
                "name": "DeviceAbi", "provenance": "spec/device-bridge", "declarations": ["Device.ReadPort"],
            }]}).encode("utf-8")},
        )
        _write_pkg(
            workspace, "pure", "v1", {},
            {"Pure": "module Pure;\npublic definition u32 ReadPort(u32 x) ~> none ensures result == x => x;\n"},
        )
        _write_pkg(
            workspace, "client", "v1", {"device": "v1", "pure": "v1"},
            {"Client": """module Client;
import Device as D;
import Pure as P;
public u32 ThroughDevice(u32 x)
    ~> calls(D.ReadThrough)
    ensures result == x
    => D.ReadThrough(x);
public u32 ThroughPure(u32 x) ~> calls(P.ReadPort) ensures result == x => P.ReadPort(x);
"""},
        )
        lock = workspace / "lock.json"
        _lock_root(workspace, "client", "v1", lock)
        policy = assurance_presets.parse_policy({
            "preset": "safe", "foreign_grants": [_grant(lock, ["client", "device"], "DeviceAbi")],
        })
        report = assurance_presets.evaluate_package_assurance(ROOT, workspace, lock, policy, replay=True,
                                                              show="Device.ReadThrough")
        ensure(report.status == "accepted", f"expected replay with approved environment: {report.violations}")
        view = cast("dict[str, object]", report.coverage["statement_review"])
        rows = cast("dict[str, dict[str, object]]", view["declarations"])
        ensure(view["assumptions"] == ["DeviceAbi"] and {row["subject"] for row in rows.values()} == {
            "Device.ReadThrough", "Device.LocalRead", "Device.ReadPort",
        }, f"wrong resolved statement dependencies: {view}")

        for module, declaration, path in (("Device", "ReadThrough", "device"),
                                          ("Client", "ThroughDevice", "client -> device")):
            claim = _find_claim(report, module, declaration, "ensures")
            ensure(claim.status == "conditional" and claim.assumptions == ("DeviceAbi",)
                   and claim.assumption_paths == (path,), f"missing helper assumption: {claim}")
            ensure(not assurance_presets.licenses_optimization(claim, claim.binding_sha256),
                   f"conditional helper assumption licensed optimization: {claim}")

        for module, declaration in (
            ("Device", "Unrelated"), ("Device", "Shadow"), ("Pure", "ReadPort"), ("Client", "ThroughPure"),
        ):
            claim = _find_claim(report, module, declaration, "ensures")
            ensure(claim.status == "established" and not claim.assumptions and not claim.assumption_paths,
                   f"unrelated declaration inherited an assumption: {claim}")
            ensure(assurance_presets.licenses_optimization(claim, claim.binding_sha256),
                   f"established declaration lost its optimization license: {claim}")

        metadata = workspace / "device/v1/assumptions.json"
        for selectors in (["Device.OldReadPort"], ["Device.ReadPort", "Pure.ReadPort"]):
            metadata.write_text(json.dumps({"assumptions": [{
                "name": "DeviceAbi", "provenance": "spec/device-bridge",
                "declarations": selectors,
            }]}), encoding="utf-8")
            _lock_root(workspace, "client", "v1", lock)
            refused = assurance_presets.evaluate_package_assurance(ROOT, workspace, lock, policy, replay=True)
            reason = f"assumption 'DeviceAbi' in 'device' names unknown declaration '{selectors[-1]}'"
            ensure(refused.status == "refused" and reason in refused.violations,
                   f"unresolved assumption selector passed: {refused.violations}")
            claim = _find_claim(refused, "Client", "ThroughDevice", "ensures")
            ensure(claim.status == "unestablished" and claim.reason == reason,
                   f"unresolved selector left a usable client claim: {claim}")


def _foreign_authority() -> None:
    with TemporaryDirectory() as temp:
        workspace = Path(temp)
        before, after = workspace / "before", workspace / "after"
        native = {"kind": "native", "name": "DeviceRead", "symbol": "device_read", "abi": "C11 u32(u32)",
                  "implementation": "device.c", "clause": "returns the current sample", "owner": "instrumentation",
                  "declarations": ["Driver.Read"], "provenance": "device-spec"}
        callback = dict(native, kind="callback", name="Notify", symbol="on_sample", clause="inline and non-retaining")

        def write(root: Path, implementation: bytes) -> Path:
            _write_pkg(root, "driver", "v1", {}, {"Driver": """module Driver;
definition u32 Read(u32 x) ~> none => x;
public definition u32 Sample(u32 x) ~> calls(Read) => Read(x);
"""}, extra_inputs={
                "assumptions.json": json.dumps({"assumptions": [native, callback]}).encode(),
                "device.c": implementation,
            })
            for name in ("Left", "Right"):
                _write_pkg(root, name.lower(), "v1", {"driver": "v1"}, {name: f"""module {name};
import Driver as D;
public definition u32 Value(u32 x) ~> calls(D.Sample) => D.Sample(x);
"""})
            _write_pkg(root, "client", "v1", {"left": "v1", "right": "v1"}, {"Client": """module Client;
import Left as L;
import Right as R;
public definition u32 Value(u32 x) ~> calls(L.Value, R.Value) => L.Value(R.Value(x));
public definition u32 Pure(u32 x) ~> none => x;
"""})
            lock = root / "lock.json"
            _lock_root(root, "client", "v1", lock)
            return lock

        lock = write(before, b"unsigned device_read(unsigned x) { return x; }")
        changed = write(after, b"unsigned device_read(unsigned x) { return 0; }")
        grants = [_grant(lock, ["client", branch, "driver"], name, kind)
                  for branch in ("left", "right") for name, kind in (("DeviceRead", "native"), ("Notify", "callback"))]
        policy_path = workspace / "root.json"
        command = ["check-assurance", str(before), str(lock), "--policy", str(policy_path)]
        for subset, missing in (([], "DeviceRead"), (grants[::2], "Notify"), (grants[:2], "client -> right -> driver")):
            policy_path.write_text(json.dumps({
                "preset": "safe", "foreign_grants": subset, "approved_environment": ["device-spec"],
                "external_assumptions": ["DeviceRead", "Notify"],
            }), encoding="utf-8")
            output = StringIO()
            with redirect_stdout(output):
                ensure(holdfast_parser.main(command) == 1, "missing root permission succeeded")
            refused = json.loads(output.getvalue())
            ensure(missing in str(refused["violations"]), str(refused))
            ensure(all(row["status"] == "unestablished" for row in refused["claims"]), str(refused))
            ensure([row["grant"] for row in refused["coverage"]["foreign_requirements"]]
                   == [grants[0], grants[2], grants[1], grants[3]], str(refused["coverage"]))

        policy = assurance_presets.parse_policy({"preset": "safe", "foreign_grants": grants})
        approved = assurance_presets.evaluate_package_assurance(ROOT, before, lock, policy, replay=True)
        ensure(approved.status == "accepted", str(approved.violations))
        value = _find_claim(approved, "Client", "Value")
        ensure(value.status == "conditional" and set(value.assumptions) == {"DeviceRead", "Notify"}
               and set(value.assumption_paths) == {"client -> left -> driver", "client -> right -> driver"}, str(value))
        ensure(_find_claim(approved, "Client", "Pure").status == "established", "unrelated claim contaminated")
        assurance_presets.verify_package_assurance(ROOT, before, lock, policy, approved.to_dict())
        stale = assurance_presets.evaluate_package_assurance(ROOT, after, changed, policy)
        ensure(stale.status == "refused" and "unused or stale grant" in str(stale.violations), str(stale))
        report = package_evidence.compare_locked_packages(ROOT, before, lock, after, changed, client_module="Client")
        ledger = cast("dict[str, object]", report["assumption_ledger"])
        added = cast("list[dict[str, object]]", ledger["added_assumptions"])
        ensure(report["verdict"] == "trust-policy-violation" and ledger["unchanged_signature_trust_expanded"] is True
               and len(added) == 4 and "device_read" in package_evidence.format_human(report), str(report))

        metadata = after / "driver/v1/assumptions.json"
        (metadata.parent / "device.c").write_bytes((before / "driver/v1/device.c").read_bytes())
        client = after / "client/v1" / packages.MANIFEST
        original = client.read_bytes()
        client.write_bytes(original + b'driver = "v1"\n')
        _lock_root(after, "client", "v1", changed)
        rerouted = assurance_presets.evaluate_package_assurance(ROOT, after, changed, policy)
        ensure(rerouted.status == "refused" and len(rerouted.violations) == 2
               and all("via client -> driver" in reason for reason in rerouted.violations), str(rerouted.violations))
        diff = package_evidence.compare_locked_packages(ROOT, before, lock, after, changed, client_module="Client")
        path_ledger = cast("dict[str, object]", diff["assumption_ledger"])
        introduced = cast("list[dict[str, object]]", path_ledger["added_assumptions"])
        ensure(diff["verdict"] == "trust-policy-violation" and path_ledger["removed_assumptions"] == []
               and len(introduced) == 2 and all(row["dependency_path"] == ["client", "driver"] for row in introduced),
               str(diff))
        client.write_bytes(original)
        metadata.write_text(json.dumps({"assumptions": [native, callback], "foreign_grants": grants}), encoding="utf-8")
        _lock_root(after, "client", "v1", changed)
        self_grant = assurance_presets.evaluate_package_assurance(ROOT, after, changed, policy)
        ensure(self_grant.status == "refused" and "unsupported fields" in str(self_grant.violations), str(self_grant))
        for patch_data, reason in (
            ({"implementation": "unlocked.c"}, "locked package input"),
            ({"declarations": ["Read"]}, "fully qualified"),
            ({"abi": ""}, "non-empty"), ({"kind": "external"}, "unsupported fields"),
            ({"kind": "native", "symbol": "different"}, "unapproved native"),
            ({"abi": "C11 u64(u64)"}, "unapproved native"),
        ):
            metadata.write_text(json.dumps({"assumptions": [native | patch_data, callback]}), encoding="utf-8")
            _lock_root(after, "client", "v1", changed)
            refused_report = assurance_presets.evaluate_package_assurance(ROOT, after, changed, policy)
            ensure(refused_report.status == "refused" and reason in str(refused_report.violations),
                   str(refused_report.violations))


def _grant_policy_refusals() -> None:
    valid = {"kind": "native", "name": "Read", "instance": "a" * 64, "path": ["root", "device"]}
    for grants in ([valid, valid], [dict(valid, path=[])], [dict(valid, path=["root", "*"])],
                   [dict(valid, kind="any")], [dict(valid, instance="v1")], [dict(valid, optional=True)]):
        with raises(ValueError):
            assurance_presets.parse_policy({"preset": "safe", "foreign_grants": grants})
    graph = {str(i): [str(j) for j in range(i + 1, 17)] for i in range(16)}
    with raises(ValueError):
        assurance_presets._routes("0", "16", graph)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "policy.json"
        path.write_text('{"preset":"complete","preset":"safe"}', encoding="utf-8")
        with raises(ValueError):
            holdfast_parser._load_structured_file(path)
        with redirect_stderr(StringIO()), raises(SystemExit):
            holdfast_parser.main(["check-assurance", tmp, "lock", "--policy", str(path), "--preset", "complete"])


def _verify_published_proof_inventory() -> None:
    with TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        _write_pkg(workspace, "provider", "v1", {}, {"Library": """module Library;
public definition u32 Used(u32 x) ~> none ensures result == x => x;
public u32 Unused(u32 x) ~> none ensures result == x => x;
"""})
        _write_pkg(workspace, "client", "v1", {"provider": "v1"}, {"Client": """module Client;
import Library as Lib;
public u32 Call(u32 x) ~> calls(Lib.Used) ensures result == Lib.Used(x)
{
    let r = Lib.Used(x);
    return r;
}
"""})
        lock = workspace / "lock.json"
        _lock_root(workspace, "client", "v1", lock)
        command = ["check-assurance", str(workspace), str(lock)]

        output = StringIO()
        with redirect_stdout(output):
            ensure(holdfast_parser.main([*command, "--replay", "--show", "Client.Call"]) == 0,
                   "inventory publication failed")
        report = json.loads(output.getvalue())
        review = report["coverage"]["statement_review"]
        ensure(review["subject"] == "Client.Call" and any(row.get("subject") == "Library.Used"
               for row in review["declarations"].values()), f"lost imported definition: {review}")
        unused = next(claim for claim in report["claims"] if claim["declaration"] == "Unused")
        ensure(report["status"] == "accepted" and unused["status"] == "established"
               and unused["endpoint"] == "source-verified" and unused["assumptions"] == [],
               f"unused export was not audited: {unused}")
        publication = workspace / "proofs.json"
        publication.write_text(output.getvalue(), encoding="utf-8")

        verify_command = [*command, "--verify-report", str(publication)]
        rebuilt = StringIO()
        with redirect_stdout(rebuilt):
            ensure(holdfast_parser.main(verify_command) == 0, "cold inventory replay failed")
        ensure(json.loads(rebuilt.getvalue()) == report, "cold replay returned different proof records")

        digest = review["statement_sha256"]
        review["statement_sha256"] = "0" * 64
        publication.write_text(json.dumps(report), encoding="utf-8")
        with redirect_stderr(StringIO()):
            ensure(holdfast_parser.main(verify_command) == 1, "modified statement review passed cold verification")
        review["statement_sha256"] = digest
        report["claims"].remove(unused)
        report["claims_sha256"] = json_digest(report["claims"])
        coverage = report["coverage"]
        coverage["claim_counts"]["established"] -= 1
        library = coverage["modules"]["Library"]
        library["claims_total"] -= 1
        library["by_status"]["established"] -= 1
        publication.write_text(json.dumps(report), encoding="utf-8")

        error = StringIO()
        with redirect_stderr(error):
            ensure(holdfast_parser.main(verify_command) == 1, "rehashed incomplete inventory was accepted")
        ensure("missing claim 'Library.Unused' (ensures)" in error.getvalue(),
               f"unexpected missing claim diagnosis: {error.getvalue()}")


def cases() -> list[Case]:
    return [
        Case("foreign authority is separate per path, binding and callback", _foreign_authority, lane="toolchain"),
        Case("foreign grant schema and path limits", _grant_policy_refusals),
        Case("Q25br ordinary service Safe-to-Contracted trial", _ordinary_service_trial, lane="toolchain"),
        Case("assurance-policy-parsing-and-validation", _policy_parsing_and_validation, lane="toolchain"),
        Case("presets-safe-contracted-complete-rocq-replay", _presets_safe_contracted_complete_with_replay, lane="toolchain"),
        Case("complete-refuses-empty-public-caller-domain", _complete_refuses_empty_public_caller_domain, lane="toolchain"),
        Case("claim-statuses-and-evidence-beside-declaration", _all_four_statuses_and_evidence_formatting, lane="toolchain"),
        Case("q25bq-assurance-policy-refusals-and-freshness", _q25bq_refusals_and_downgrade_and_freshness, lane="toolchain"),
        Case("q25bq-invariant-and-evidence-endpoint-refusals", _q25bq_invariant_and_evidence_endpoint_refusals, lane="toolchain"),
        Case("q25bp-mixed-assurance-linking-and-foreign-boundary", _q25bp_mixed_assurance_linking, lane="toolchain"),
        Case("q25bp-scoped-assumptions-follow-private-helpers", _scoped_assumptions_follow_private_helpers, lane="toolchain"),
        Case("published-package-assurance-inventory", _verify_published_proof_inventory, lane="toolchain"),
    ]
