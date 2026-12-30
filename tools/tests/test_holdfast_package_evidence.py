# SPDX-License-Identifier: Apache-2.0
"""Behavioral tests for locked HoldFast package evidence and compatibility verdicts."""

import json
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_packages import _write
from toolchain import (
    mathematical_authoring,
    package_evidence,
    packages,
    parser,
    release_upgrade,
    rocq_cache,
    theorem_matching,
)
from toolchain.hashing import sha256_bytes

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _as_dict(value: object, what: str) -> dict[str, object]:
    ensure(isinstance(value, dict), f"expected dict {what}, got {value!r}")
    return cast("dict[str, object]", value)


def _as_list(value: object, what: str) -> list[object]:
    ensure(isinstance(value, list), f"expected list {what}, got {value!r}")
    return cast("list[object]", value)


def _format_and_lock(workspace: Path, root_pkg: str, revision: str, lock_path: Path, root_files: list[Path]) -> None:
    with parser.cached_build(ROOT) as compiled:
        for path in root_files:
            path.write_bytes(mathematical_authoring.format_syntax(compiled, path.read_bytes()))
    packages.lock_package(ROOT, workspace, root_pkg, revision, lock_path)


def _private_refactor_compatible() -> None:
    with TemporaryDirectory() as tmp:
        base_dir = Path(tmp) / "baseline"
        cand_dir = Path(tmp) / "candidate"

        b_prov = _write(base_dir, "transfer", "v1", {}, "Transfer.API")
        (b_prov / "module.hf").write_text(
            """module Transfer.API;
private record InternalState(u32 Tag, u32 Value);
public bool Copy(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    let state = InternalState(1u32, input);
    destination = state.Value;
    return true;
}
""",
            encoding="utf-8",
        )
        b_lock = base_dir / "lock.json"
        _format_and_lock(base_dir, "transfer", "v1", b_lock, [b_prov / "module.hf"])

        c_prov = _write(cand_dir, "transfer", "v1", {}, "Transfer.API")
        c_manifest = c_prov / packages.MANIFEST
        c_manifest.write_text(
            c_manifest.read_text(encoding="utf-8").replace(
                '"Transfer.API" = "module.hf"',
                '"Transfer.API" = "module.hf"\n"Transfer.Helpers" = "Helpers.hf"',
            ),
            encoding="utf-8",
        )
        (c_prov / "Helpers.hf").write_text(
            """module Transfer.Helpers;
internal record PrivateBox(u32 Payload, u32 Epoch);
internal u32 Inspect(ref u32 value) => PrivateBox(value, 2u32).Payload;
internal Unit Store(ref u32 destination, u32 value) {
    destination = value;
    return;
}
""",
            encoding="utf-8",
        )
        (c_prov / "module.hf").write_text(
            """module Transfer.API;
import Transfer.Helpers as Local;
public bool Copy(ref u32 input, ref u32 destination)
    ~> reads(input), writes(destination)
    ensures result == true
{
    let observed = Local.Inspect(ref input);
    Local.Store(ref destination, observed);
    return true;
}
""",
            encoding="utf-8",
        )
        c_lock = cand_dir / "lock.json"
        _format_and_lock(cand_dir, "transfer", "v1", c_lock, [c_prov / "module.hf", c_prov / "Helpers.hf"])

        frozen_client = b"""module FrozenClient;
import Transfer.API as API;
public bool Observe(ref u32 input, ref u32 output)
    ~> reads(input), writes(output)
    => API.Copy(ref input, ref output);
"""
        rocq_check = """
Example client_copied input output : {module}.{def:Observe} input output = true :=
  {module}.{def:Copy_ensures_0} input output.
Print Assumptions client_copied.
"""
        report = package_evidence.compare_locked_packages(
            ROOT,
            base_dir,
            b_lock,
            cand_dir,
            c_lock,
            client_source=frozen_client,
            client_module="FrozenClient",
            client_rocq_check=rocq_check,
        )
        ensure(report["verdict"] == "compatible-source-verified" and report["kernel_replayed"] is True,
               f"expected compatible kernel verdict, got {report}")
        replay = _as_dict(report["client_replay"], "client_replay")
        ensure(replay["client_source_sha256"] == sha256_bytes(frozen_client),
               f"comparison did not bind the exact frozen caller: {replay}")
        ensure(replay["client_rocq_check_sha256"] == sha256_bytes(rocq_check.encode()),
               f"comparison did not bind the optional Rocq check: {replay}")
        ensure(replay["baseline_client_replayed"] is True and replay["candidate_client_replayed"] is True,
               f"frozen opaque client failed replay: {replay}")
        ensure(replay["baseline_kernel_assumptions"] == [] and replay["candidate_kernel_assumptions"] == [],
               f"unexpected kernel assumptions on private refactor: {replay}")
        opaque_defs = _as_list(replay["candidate_opaque_definitions"], "candidate_opaque_definitions")
        ensure(any(str(name).endswith("_Copy") for name in opaque_defs),
               f"provider definition was not kept Opaque: {opaque_defs}")
        ledger = _as_dict(report["assumption_ledger"], "assumption_ledger")
        ensure(ledger["added_assumptions"] == [], f"unexpected added assumptions: {ledger}")

        wrong_check = "Example wrong_client_fact : true = false := eq_refl."
        failed_replay = package_evidence.compare_locked_packages(
            ROOT, base_dir, b_lock, cand_dir, c_lock, client_source=frozen_client,
            client_module="FrozenClient", client_rocq_check=wrong_check,
        )
        failed_client = _as_dict(failed_replay["client_replay"], "failed client replay")
        ensure(failed_replay["verdict"] == "refused-stale-or-invalid"
               and failed_client["baseline_client_replayed"] is False,
               f"incorrect client proof did not fail kernel replay: {failed_replay}")
        diagnostic = package_evidence.compare_locked_packages(
            ROOT, base_dir, b_lock, cand_dir, c_lock, client_source=frozen_client,
            client_module="FrozenClient", client_rocq_check=wrong_check, replay_rocq=False,
        )
        ensure(diagnostic["verdict"] == "review-incomplete" and diagnostic["kernel_replayed"] is False,
               f"skipped replay gave a proof verdict: {diagnostic}")
        skipped = _as_dict(diagnostic["client_replay"], "skipped client replay")
        ensure(skipped["client_source_sha256"] == replay["client_source_sha256"]
               and skipped["baseline_client_replayed"] is None and skipped["candidate_client_replayed"] is None,
               f"skipped replay did not retain the exact pending caller: {skipped}")
        ensure("Rocq replay was disabled" in package_evidence.format_human(diagnostic),
               "human summary omitted the pending kernel replay")


def _locked_client_identity() -> None:
    with TemporaryDirectory() as tmp:
        baseline = Path(tmp) / "baseline"
        candidate = Path(tmp) / "candidate"
        for workspace, body in ((baseline, "P.Validate()"), (candidate, "false")):
            provider = _write(workspace, "provider", "v1", {}, "Provider")
            (provider / "module.hf").write_text(
                "module Provider;\npublic bool Validate() ~> none => true;\n", encoding="utf-8",
            )
            client_path = _write(workspace, "client", "v1", {"provider": "v1"}, "Client") / "module.hf"
            client_path.write_text(
                f"module Client;\nimport Provider as P;\npublic bool Observe() ~> none => {body};\n",
                encoding="utf-8",
            )
            _format_and_lock(workspace, "client", "v1", workspace / "lock.json", [client_path])
        before_lock = baseline / "lock.json"
        after_lock = candidate / "lock.json"

        no_client = package_evidence.compare_locked_packages(ROOT, baseline, before_lock, candidate, after_lock)
        ensure(no_client["verdict"] == "review-incomplete", f"unreplayed review gave a proof verdict: {no_client}")
        diff = _as_dict(no_client["contract_diff"], "contract_diff")
        ensure(diff["public_contract_changed"] is False, f"caller edit unexpectedly changed the signature: {diff}")

        changed = package_evidence.compare_locked_packages(
            ROOT, baseline, before_lock, candidate, after_lock, client_module="Client",
        )
        ensure(changed["verdict"] == "refused-stale-or-invalid" and "different source bytes" in str(changed["refusal_reasons"]),
               f"changed locked caller passed as frozen: {changed}")
        replay = _as_dict(changed["client_replay"], "changed caller replay")
        ensure(replay["requested"] is True and replay["client_source_sha256"] is None
               and replay["baseline_client_replayed"] is None and replay["candidate_client_replayed"] is None,
               f"changed caller was recorded as replayable: {replay}")

        frozen_source = (baseline / "client/v1/module.hf").read_bytes()
        changed_with_source = package_evidence.compare_locked_packages(
            ROOT, baseline, before_lock, candidate, after_lock, client_source=frozen_source,
        )
        replay = _as_dict(changed_with_source["client_replay"], "caller source replay")
        ensure(changed_with_source["verdict"] == "refused-stale-or-invalid"
               and not changed_with_source["breaking_reasons"]
               and "candidate frozen client does not match the lock" in str(changed_with_source["refusal_reasons"])
               and replay["baseline_client_replayed"] is True and replay["candidate_client_replayed"] is False,
               f"frozen client source replaced a changed locked module: {changed_with_source}")

        changed_provider = (baseline / "provider/v1/module.hf").read_bytes().replace(b"=> true", b"=> false")
        provider_collision = package_evidence.compare_locked_packages(
            ROOT, baseline, before_lock, candidate, after_lock, client_source=changed_provider, client_module="Provider",
        )
        replay = _as_dict(provider_collision["client_replay"], "provider collision")
        ensure(provider_collision["verdict"] == "refused-stale-or-invalid" and provider_collision["kernel_replayed"] is False
               and "frozen client module 'Provider' has different source bytes from the lock" in str(provider_collision["refusal_reasons"])
               and replay["baseline_client_replayed"] is False and replay["candidate_client_replayed"] is False,
               f"frozen client source replaced a locked dependency: {provider_collision}")

        absent = package_evidence.compare_locked_packages(
            ROOT, baseline, before_lock, candidate, after_lock, client_module="Other",
        )
        ensure(absent["verdict"] == "refused-stale-or-invalid" and "present in both locks" in str(absent["refusal_reasons"]),
               f"absent locked caller did not refuse: {absent}")
        orphan_proof = package_evidence.compare_locked_packages(
            ROOT, baseline, before_lock, candidate, after_lock, client_rocq_check="Check missing.",
        )
        ensure(orphan_proof["verdict"] == "refused-stale-or-invalid"
               and "requires a client source or locked client module" in str(orphan_proof["refusal_reasons"]),
               f"orphan Rocq check did not refuse: {orphan_proof}")

        for source in (None, frozen_source):
            restored = package_evidence.compare_locked_packages(
                ROOT, baseline, before_lock, baseline, before_lock, client_source=source, client_module="Client",
            )
            replay = _as_dict(restored["client_replay"], "unchanged locked caller replay")
            ensure(restored["verdict"] == "compatible-source-verified"
                   and replay["client_source_sha256"] == sha256_bytes(frozen_source)
                   and replay["baseline_client_replayed"] is True and replay["candidate_client_replayed"] is True,
                   f"exact locked caller did not replay: {restored}")


def _transitive_assumption_policy_violation_and_recovery() -> None:
    with TemporaryDirectory() as tmp:
        base_dir = Path(tmp) / "baseline"
        cand_dir = Path(tmp) / "candidate"

        for ws, dep_body in (
            (base_dir, "return x;"),
            (cand_dir, "if (x < 9u32) {\n        return x + 1u32;\n    }\n    return x;"),
        ):
            dep = _write(ws, "dep", "v1", {}, "Dep")
            prov = _write(ws, "provider", "v1", {"dep": "v1"}, "Provider")
            client = _write(ws, "client", "v1", {"provider": "v1"}, "Client")
            (dep / "module.hf").write_text(
                f"""module Dep;
public u32 Step(u32 x)
    requires x < 10u32
    ensures result < 10u32
{{
    {dep_body}
}}
""",
                encoding="utf-8",
            )
            (prov / "module.hf").write_text(
                """module Provider;
import Dep as D;
public u32 Forward(u32 x)
    requires x < 10u32
    ensures result < 10u32
{
    return D.Step(x);
}
""",
                encoding="utf-8",
            )
            (client / "module.hf").write_text(
                """module Client;
import Provider as P;
public u32 Use(u32 x)
    requires x < 10u32
    ensures result < 10u32
{
    return P.Forward(x);
}
""",
                encoding="utf-8",
            )

        b_lock = base_dir / "lock.json"
        c_lock = cand_dir / "lock.json"
        _format_and_lock(base_dir, "client", "v1", b_lock, [base_dir / "client/v1/module.hf"])
        _format_and_lock(cand_dir, "client", "v1", c_lock, [cand_dir / "client/v1/module.hf"])

        violation = package_evidence.compare_locked_packages(
            ROOT,
            base_dir,
            b_lock,
            cand_dir,
            c_lock,
            client_module="Client",
        )
        ensure(violation["verdict"] == "trust-policy-violation", f"expected trust-policy-violation, got {violation}")
        ledger = _as_dict(violation["assumption_ledger"], "assumption_ledger")
        ensure(ledger["unchanged_signature_trust_expanded"] is True,
               f"missing unchanged_signature_trust_expanded flag: {ledger}")
        added = _as_list(ledger["added_assumptions"], "added_assumptions")
        ensure(len(added) == 1, f"expected 1 added assumption, got {added}")
        entry = _as_dict(added[0], "added assumption entry")
        ensure(entry["package"] == "dep" and entry["module"] == "Dep", f"wrong assumption owner: {entry}")
        ensure(entry["dependency_path"] == ["client", "provider", "dep"], f"wrong dependency path: {entry}")
        replay = _as_dict(violation["client_replay"], "client_replay")
        ensure(replay["baseline_client_replayed"] is True and replay["candidate_client_replayed"] is True,
               f"client did not replay under trust violation: {replay}")
        added_k_ax = _as_list(replay["added_kernel_assumptions"], "added_kernel_assumptions")
        ensure(len(added_k_ax) >= 1, f"kernel assumption delta missing: {replay}")
        human = package_evidence.format_human(violation)
        ensure("trust-policy-violation" in human and "client -> provider -> dep" in human,
               f"human summary omitted trust violation path:\n{human}")

        dep_source = cand_dir / "dep/v1/module.hf"
        trusted_source = dep_source.read_text(encoding="utf-8")
        unchanged_dir = Path(tmp) / "same-assumption"
        for name, dependencies, module in (
            ("dep", {}, "Dep"), ("provider", {"dep": "v1"}, "Provider"), ("client", {"provider": "v1"}, "Client"),
        ):
            path = _write(unchanged_dir, name, "v1", dependencies, module)
            source = (cand_dir / name / "v1/module.hf").read_bytes()
            if name == "dep":
                source += b"\n// Re-lock the provider without changing its obligation.\n"
            (path / "module.hf").write_bytes(source)
        unchanged_lock = unchanged_dir / "lock.json"
        _format_and_lock(unchanged_dir, "client", "v1", unchanged_lock, [])
        unchanged = package_evidence.compare_locked_packages(
            ROOT, cand_dir, c_lock, unchanged_dir, unchanged_lock, client_module="Client",
        )
        unchanged_ledger = _as_dict(unchanged["assumption_ledger"], "unchanged assumption ledger")
        unchanged_candidate = _as_dict(_as_list(unchanged_ledger["candidate"], "candidate assumptions")[0], "assumption")
        ensure(unchanged["verdict"] == "compatible-source-verified" and unchanged["kernel_replayed"] is True,
               f"re-locking the same source declaration changed its comparison verdict: {unchanged}")
        ensure(entry["axiom"] != unchanged_candidate["axiom"]
               and entry["subject_sha256"] == unchanged_candidate["subject_sha256"],
               f"the re-locked control did not preserve the declaration under fresh names: {unchanged_ledger}")

        replacement_source = unchanged_dir / "dep/v1/module.hf"
        replacement_source.write_text(trusted_source.replace("x < 9u32", "x < 8u32"), encoding="utf-8")
        _format_and_lock(unchanged_dir, "client", "v1", unchanged_lock, [])
        changed = package_evidence.compare_locked_packages(
            ROOT, cand_dir, c_lock, unchanged_dir, unchanged_lock, client_module="Client",
        )
        changed_ledger = _as_dict(changed["assumption_ledger"], "changed assumption ledger")
        ensure(changed["verdict"] == "trust-policy-violation" and changed["kernel_replayed"] is True,
               f"changing the source declaration with the same obligation name escaped trust review: {changed}")
        changed_added = _as_list(changed_ledger["added_assumptions"], "added replacement")
        changed_removed = _as_list(changed_ledger["removed_assumptions"], "removed original")
        ensure(len(changed_added) == len(changed_removed) == 1, str(changed_ledger))
        introduced = _as_dict(changed_added[0], "replacement assumption")
        removed = _as_dict(changed_removed[0], "original assumption")
        ensure(all(introduced[key] == removed[key] for key in ("normalized_export", "reason", "dependency_path"))
               and introduced["subject_sha256"] != removed["subject_sha256"], str(changed_ledger))
        ensure(changed_ledger["unchanged_signature_trust_expanded"] is True, str(changed_ledger))

        # Restore discharged proof in dep and verify recovery to compatible-source-verified.
        (cand_dir / "dep/v1/module.hf").write_text(
            """module Dep;
public u32 Step(u32 x)
    requires x < 10u32
    ensures result < 10u32
{
    return x;
}
""",
            encoding="utf-8",
        )
        _format_and_lock(cand_dir, "client", "v1", c_lock, [cand_dir / "client/v1/module.hf"])
        recovered = package_evidence.compare_locked_packages(
            ROOT,
            base_dir,
            b_lock,
            cand_dir,
            c_lock,
            client_module="Client",
        )
        ensure(recovered["verdict"] == "compatible-source-verified", f"expected recovery, got {recovered}")
        rec_ledger = _as_dict(recovered["assumption_ledger"], "recovered assumption_ledger")
        ensure(rec_ledger["added_assumptions"] == [], f"recovered ledger still reports assumptions: {rec_ledger}")

        unrelated_export = trusted_source + "\npublic Nat Extra() => 1;\n"
        changed_step = unrelated_export.replace(
            "    ensures result < 10u32", "    ensures result < 10u32\n    ensures true", 1,
        )
        for source, unchanged_signature in ((unrelated_export, True), (changed_step, False)):
            dep_source.write_text(source, encoding="utf-8")
            _format_and_lock(cand_dir, "client", "v1", c_lock, [dep_source])
            report = package_evidence.compare_locked_packages(
                ROOT, base_dir, b_lock, cand_dir, c_lock, client_module="Client",
            )
            diff = _as_dict(report["contract_diff"], "contract diff")
            ensure(diff["public_contract_changed"] is True, "the unrelated public addition was not observed")
            ensure("Dep.Extra" in _as_dict(diff["added_public"], "public additions"), str(diff))
            ensure(
                ("Dep.Step" not in _as_dict(diff["changed_public"], "public changes")) is unchanged_signature,
                str(diff),
            )
            ensure(report["verdict"] == "trust-policy-violation" and report["kernel_replayed"] is True, str(report))
            changed_ledger = _as_dict(report["assumption_ledger"], "assumption ledger")
            introduced_assumptions = _as_list(changed_ledger["added_assumptions"], "added assumptions")
            ensure(bool(introduced_assumptions) and all(
                _as_dict(item, "new assumption")["public_declaration"] == "Dep.Step"
                for item in introduced_assumptions
            ), str(introduced_assumptions))
            ensure(changed_ledger["unchanged_signature_trust_expanded"] is unchanged_signature, str(changed_ledger))
            ensure(
                ("unchanged-signature-trust-expanded" in _as_list(report["risk_flags"], "risk flags"))
                is unchanged_signature,
                str(report["risk_flags"]),
            )


def _compare_locked_foreign_premises() -> None:
    with TemporaryDirectory() as tmp:
        baseline, candidate = Path(tmp) / "before", Path(tmp) / "after"
        for workspace in (baseline, candidate):
            driver = _write(workspace, "driver", "v1", {}, "Driver")
            adapter = _write(workspace, "adapter", "v1", {"driver": "v1"}, "Adapter")
            client = _write(workspace, "client", "v1", {"adapter": "v1"}, "Client")
            (driver / "module.hf").write_text("module Driver;\npublic definition Nat Read() => 7;\n", encoding="utf-8")
            (adapter / "module.hf").write_text(
                "module Adapter;\nimport Driver as D;\npublic definition Nat Sample() => D.Read();\n", encoding="utf-8",
            )
            (client / "module.hf").write_text(
                "module Client;\nimport Adapter as A;\npublic definition Nat Use() => A.Sample();\n", encoding="utf-8",
            )
            manifest = driver / packages.MANIFEST
            manifest.write_text(manifest.read_text(encoding="utf-8").replace('"target.cfg"', '"assumptions.json"'), encoding="utf-8")

        def set_premises(workspace: Path, *premises: dict[str, object]) -> None:
            (workspace / "driver/v1/assumptions.json").write_text(json.dumps({"assumptions": premises}), encoding="utf-8")
            packages.lock_package(ROOT, workspace, "client", "v1", workspace / "client.lock")

        def compare(before: Path, after: Path) -> dict[str, object]:
            return package_evidence.compare_locked_packages(
                ROOT, before, before / "client.lock", after, after / "client.lock", client_module="Client",
                review_api=True,
            )

        premise: dict[str, object] = {"name": "DeviceClock", "provenance": "device-abi-v1", "kind": "environment"}
        set_premises(baseline)
        set_premises(candidate, dict(premise, declarations=["Read"]))
        expanded = compare(baseline, candidate)
        ledger = _as_dict(expanded["assumption_ledger"], "assumption ledger")
        ensure(expanded["verdict"] == "trust-policy-violation" and ledger["unchanged_signature_trust_expanded"] is True,
               str(expanded))
        replay = _as_dict(expanded["client_replay"], "frozen replay")
        ensure(expanded["kernel_replayed"] is True and replay["baseline_client_replayed"] is True
               and replay["candidate_client_replayed"] is True and replay["added_kernel_assumptions"] == [], str(replay))
        [entry] = _as_list(ledger["added_assumptions"], "introduced premise")
        ensure(isinstance(entry, dict) and entry.items() >= premise.items() and entry["public_declaration"] == "Driver.Read"
               and entry["dependency_path"] == ["client", "adapter", "driver"], str(entry))
        ensure("device-abi-v1" in package_evidence.format_human(expanded), str(expanded))
        guide = release_upgrade.render(expanded, replay_rocq=True)[release_upgrade.GUIDE]
        ensure(b"Trust expanded behind an unchanged signature" in guide and b"client -> adapter -> driver" in guide
               and b"device-abi-v1" in guide, "migration guide lost the path to the new premise")

        set_premises(baseline, dict(premise, declarations=["Driver.Read"]))
        equivalent = compare(baseline, candidate)
        ensure(equivalent["verdict"] == "compatible-source-verified", str(equivalent))
        set_premises(candidate, dict(premise, declarations=["Read"], provenance="device-abi-v2"))
        replaced = compare(baseline, candidate)
        ledger = _as_dict(replaced["assumption_ledger"], "replaced ledger")
        [added] = _as_list(ledger["added_assumptions"], "introduced premise")
        [removed] = _as_list(ledger["removed_assumptions"], "withdrawn premise")
        ensure(replaced["verdict"] == "trust-policy-violation" and _as_dict(added, "new")["provenance"] == "device-abi-v2"
               and _as_dict(removed, "old")["provenance"] == "device-abi-v1", str(replaced))
        review = package_evidence.format_human(replaced)
        ensure("device-abi-v1" in review and "device-abi-v2" in review and "client -> adapter -> driver" in review, review)

        set_premises(candidate, premise)
        wider = compare(baseline, candidate)
        ensure(wider["verdict"] == "trust-policy-violation", str(wider))
        narrower = compare(candidate, baseline)
        ensure(narrower["verdict"] == "compatible-source-verified", str(narrower))
        for invalid, expected in (
            (dict(premise, declarations=["Adapter.Sample"]), "unknown declaration"),
            (dict(premise, provenance=""), "lacks provenance"),
        ):
            set_premises(candidate, invalid)
            refused = compare(baseline, candidate)
            ensure(refused["verdict"] == "refused-stale-or-invalid" and expected in str(refused["refusal_reasons"]), str(refused))


def _weakened_ensures_breaks_opaque_client() -> None:
    with TemporaryDirectory() as tmp:
        base_dir = Path(tmp) / "baseline"
        cand_dir = Path(tmp) / "candidate"

        b_prov = _write(base_dir, "provider", "v1", {}, "Provider.API")
        (b_prov / "module.hf").write_text(
            """module Provider.API;
public bool Validate(u32 x)
    ~> none
    ensures Accepted: result == true
{
    return true;
}
""",
            encoding="utf-8",
        )
        b_lock = base_dir / "lock.json"
        _format_and_lock(base_dir, "provider", "v1", b_lock, [b_prov / "module.hf"])

        c_prov = _write(cand_dir, "provider", "v1", {}, "Provider.API")
        (c_prov / "module.hf").write_text(
            """module Provider.API;
public bool Validate(u32 x)
    ~> none
    ensures Accepted: result == true || result == false
{
    return true;
}
""",
            encoding="utf-8",
        )
        c_lock = cand_dir / "lock.json"
        _format_and_lock(cand_dir, "provider", "v1", c_lock, [c_prov / "module.hf"])

        frozen_client = b"""module Client;
import Provider.API as API;
public bool Observe(u32 x) ~> none => API.Validate(x);
public theorem ClientGuarantee(u32 x)
    ensures API.Validate(x) == true
    proof
    {
        assert API.Validate(x) == true;
    }
"""
        rocq_check = """
Example client_validates := {module}.{def:ClientGuarantee}.
Print Assumptions client_validates.
"""
        report = package_evidence.compare_locked_packages(
            ROOT,
            base_dir,
            b_lock,
            cand_dir,
            c_lock,
            client_source=frozen_client,
            client_module="Client",
            client_rocq_check=rocq_check,
        )
        ensure(report["verdict"] == "breaking-contract-change", f"expected breaking-contract-change, got {report}")
        replay = _as_dict(report["client_replay"], "client_replay")
        ensure(replay["baseline_client_replayed"] is True and replay["candidate_client_replayed"] is False,
               f"weakened postcondition did not break opaque client proof: {replay}")
        raw_flags = _as_list(report["risk_flags"], "risk_flags")
        ensure("postcondition-changed" in raw_flags, f"missing postcondition-changed flag: {report}")
        ensure(replay["baseline_postconditions_used"] == {"Provider.API.Validate": [1]}, str(replay))
        diff = _as_dict(report["contract_diff"], "named postcondition")
        ensure(diff["named_clauses"] == [{
            "declaration": "Provider.API.Validate", "role": "ensures", "name": "Accepted",
            "change": "changed", "baseline_index": 1, "candidate_index": 1,
        }] and "Provider.API.Validate ensures Accepted" in package_evidence.format_human(report), str(diff))

        unused_caller = b"""module Client;
import Provider.API as API;
public bool Observe(u32 x) ~> none => API.Validate(x);
"""
        unrelated = package_evidence.compare_locked_packages(
            ROOT, base_dir, b_lock, cand_dir, c_lock, client_source=unused_caller,
        )
        unused = _as_dict(unrelated["client_replay"], "caller that does not prove the guarantee")
        ensure(unrelated["verdict"] == "review-incomplete" and unrelated["kernel_replayed"] is True,
               f"a call without a proof conferred compatibility: {unrelated}")
        ensure(unused["baseline_client_replayed"] is True and unused["candidate_client_replayed"] is True
               and unused["baseline_postconditions_used"] == unused["candidate_postconditions_used"] == {}
               and unused["uncovered_prior_postconditions"] == {"Provider.API.Validate": [1]}, str(unused))
        ensure("declaration-bound frozen caller replay" in package_evidence.format_human(unrelated),
               "human summary omitted the uncovered postcondition")

        # The candidate states the same fact in a different source expression.
        candidate_source = c_prov / "module.hf"
        candidate_source.write_text(
            candidate_source.read_text(encoding="utf-8").replace(
                "result == true || result == false", "result == (true && true)",
            ),
            encoding="utf-8",
        )
        _format_and_lock(cand_dir, "provider", "v1", c_lock, [candidate_source])
        compatible = package_evidence.compare_locked_packages(
            ROOT, base_dir, b_lock, cand_dir, c_lock, client_source=frozen_client,
        )
        preserved = _as_dict(compatible["client_replay"], "caller using the restated postcondition")
        ensure(compatible["verdict"] == "compatible-source-verified" and compatible["kernel_replayed"] is True,
               f"restating the postcondition broke the opaque caller: {compatible}")
        ensure(preserved["baseline_postconditions_used"] == preserved["candidate_postconditions_used"]
               == {"Provider.API.Validate": [1]} and preserved["uncovered_prior_postconditions"] == {}, str(preserved))

        for workspace, lock in ((base_dir, b_lock), (cand_dir, c_lock)):
            caller_source = _write(workspace, "client", "v1", {"provider": "v1"}, "Client") / "module.hf"
            caller_source.write_bytes(frozen_client)
            _format_and_lock(workspace, "client", "v1", lock, [caller_source])
        locked = package_evidence.compare_locked_packages(
            ROOT, base_dir, b_lock, cand_dir, c_lock, client_module="Client",
        )
        locked_replay = _as_dict(locked["client_replay"], "locked caller using the restated postcondition")
        ensure(locked["verdict"] == "compatible-source-verified" and locked["kernel_replayed"] is True
               and locked_replay["baseline_postconditions_used"] == locked_replay["candidate_postconditions_used"]
               == {"Provider.API.Validate": [1]} and locked_replay["uncovered_prior_postconditions"] == {}, str(locked))


def _validator_bounded_domain_witnesses_and_vacuity() -> None:
    with TemporaryDirectory() as tmp:
        base_dir = Path(tmp) / "baseline"
        tight_dir = Path(tmp) / "tightened"
        vac_dir = Path(tmp) / "vacuous"

        for ws, req_line in (
            (base_dir, "requires pkt.CanRead && pkt.Length >= 3usize"),
            (tight_dir, "requires pkt.CanRead && pkt.Length >= 4usize"),
            (vac_dir, "requires pkt.CanRead && pkt.Length >= 8usize && pkt.Length < 4usize"),
        ):
            val = _write(ws, "validator", "v1", {}, "Validator")
            (val / "module.hf").write_text(
                f"""module Validator;
public bool CheckPacket(in Span<byte> pkt, ref Span<byte> dst)
    ~> reads(pkt), writes(dst)
    {req_line}
    requires dst.CanRead && dst.CanWrite && dst.Length >= 8usize && dst.Disjoint(pkt)
    ensures result == true
{{
    let _b = pkt[0];
    dst[0] = 0u8;
    return true;
}}
public definition bool Flag(bool code) => code;
""",
                encoding="utf-8",
            )

        b_lock = base_dir / "lock.json"
        t_lock = tight_dir / "lock.json"
        v_lock = vac_dir / "lock.json"
        _format_and_lock(base_dir, "validator", "v1", b_lock, [base_dir / "validator/v1/module.hf"])
        _format_and_lock(tight_dir, "validator", "v1", t_lock, [tight_dir / "validator/v1/module.hf"])
        _format_and_lock(vac_dir, "validator", "v1", v_lock, [vac_dir / "validator/v1/module.hf"])

        witnesses = [
            package_evidence.DomainWitness(
                name="short-3-byte-packet",
                module="Validator",
                declaration="CheckPacket",
                call_args_hf=(
                    "let pkt = Span.AllocZeroed(0x1000usize, 3usize); "
                    "var dst = Span.AllocZeroed(0x2000usize, 8usize); "
                    "let _res = Validator.CheckPacket(in pkt, ref dst);"
                ),
            ),
            package_evidence.DomainWitness(
                name="valid-8-byte-packet",
                module="Validator",
                declaration="CheckPacket",
                call_args_hf=(
                    "let pkt = Span.AllocZeroed(0x1000usize, 8usize); "
                    "var dst = Span.AllocZeroed(0x2000usize, 8usize); "
                    "let _res = Validator.CheckPacket(in pkt, ref dst);"
                ),
            ),
        ]

        short, long = witnesses
        invalid_short = replace(short, expected_admitted=False)
        invalid_two_byte = replace(
            invalid_short, name="short-2-byte-packet",
            call_args_hf=short.call_args_hf.replace("3usize", "2usize"),
        )
        with patch.object(parser, "parse_source", wraps=parser.parse_source) as parse:
            baseline_ok = package_evidence.compare_locked_packages(
                ROOT, base_dir, b_lock, base_dir, b_lock, domain_witnesses=[*witnesses, invalid_two_byte],
            )
        provider = (base_dir / "validator/v1/module.hf").read_bytes()
        ensure(sum(call.args[1] == provider for call in parse.call_args_list) == 2,
               "each lock should parse its provider once across all probes")
        ensure(baseline_ok["verdict"] == "compatible-source-verified",
               f"legal and invalid witnesses did not meet baseline expectations: {baseline_ok}")
        baseline_domain = _as_dict(baseline_ok["domain_checks"], "domain_checks")
        rejected_both = _as_dict(_as_list(baseline_domain["witnesses"], "witnesses")[2], "2-byte witness")
        ensure(rejected_both["baseline_admitted"] is False and rejected_both["candidate_admitted"] is False,
               f"the 2-byte negative witness was admitted: {rejected_both}")

        wrong_baseline = package_evidence.compare_locked_packages(
            ROOT, base_dir, b_lock, tight_dir, t_lock, domain_witnesses=[long, invalid_short],
        )
        ensure(wrong_baseline["verdict"] == "refused-stale-or-invalid" and wrong_baseline["kernel_replayed"] is True,
               f"a baseline-admitted negative witness escaped the verdict: {wrong_baseline}")
        ensure(wrong_baseline["refusal_reasons"] == [
            "negative witness 'short-3-byte-packet' was unexpectedly admitted by baseline",
        ], str(wrong_baseline))

        wrong_candidate = package_evidence.compare_locked_packages(
            ROOT, tight_dir, t_lock, base_dir, b_lock, domain_witnesses=[long, invalid_short],
        )
        ensure(wrong_candidate["verdict"] == "breaking-contract-change" and wrong_candidate["kernel_replayed"] is True,
               f"a candidate-admitted negative witness escaped the verdict: {wrong_candidate}")
        ensure(wrong_candidate["breaking_reasons"] == [
            "negative witness 'short-3-byte-packet' was unexpectedly admitted by candidate",
        ], str(wrong_candidate))

        nested = replace(
            invalid_two_byte, name="nested-short-packet",
            call_args_hf=invalid_two_byte.call_args_hf.replace(
                "Validator.CheckPacket(in pkt, ref dst);", "Validator.Flag(Validator.CheckPacket(in pkt, ref dst));",
            ),
        )
        inconclusive = package_evidence.compare_locked_packages(
            ROOT, base_dir, b_lock, base_dir, b_lock, domain_witnesses=[long, nested],
        )
        ensure(inconclusive["verdict"] == "refused-stale-or-invalid" and inconclusive["kernel_replayed"] is True,
               f"an indirect, unevaluated negative probe was counted as a refusal: {inconclusive}")
        inconclusive_domain = _as_dict(inconclusive["domain_checks"], "domain_checks")
        unevaluated = _as_dict(_as_list(inconclusive_domain["witnesses"], "witnesses")[1], "indirect witness")
        ensure(unevaluated["baseline_admitted"] is None and unevaluated["candidate_admitted"] is None,
               f"the indirect probe was evaluated as a direct call: {unevaluated}")
        ensure("call precondition" in str(unevaluated["baseline_error"]), str(unevaluated))

        tightened = package_evidence.compare_locked_packages(
            ROOT, base_dir, b_lock, tight_dir, t_lock, domain_witnesses=witnesses,
        )
        ensure(tightened["verdict"] == "breaking-contract-change",
               f"tightened requires did not produce breaking-contract-change: {tightened}")
        dom_tight = _as_dict(tightened["domain_checks"], "domain_checks")
        ensure(dom_tight["dropped_witnesses"] == ["short-3-byte-packet"],
               f"3-byte short witness was not reported as dropped: {dom_tight}")

        widened = package_evidence.compare_locked_packages(
            ROOT, tight_dir, t_lock, base_dir, b_lock,
            domain_witnesses=[replace(witnesses[1], module="")],
        )
        ensure(widened["verdict"] == "compatible-source-verified",
               f"the legal witness for the resolved declaration failed: {widened}")
        domain = _as_dict(widened["domain_checks"], "domain_checks")
        evidence = _as_dict(_as_list(domain["witnesses"], "witnesses")[0], "witness")
        ensure(evidence["baseline_module"] == evidence["candidate_module"] == "Validator", str(evidence))

        unrelated = package_evidence.DomainWitness("valid-flag", "Validator", "Flag", "true")
        uncovered = package_evidence.compare_locked_packages(
            ROOT, tight_dir, t_lock, base_dir, b_lock, domain_witnesses=[unrelated],
        )
        ensure(uncovered["verdict"] == "breaking-contract-change" and uncovered["kernel_replayed"] is True,
               f"an unrelated successful proof concealed the changed precondition: {uncovered}")
        ensure(uncovered["breaking_reasons"] == [
            "precondition changed on Validator.CheckPacket without domain witnesses confirming compatibility",
        ], str(uncovered))

        mislabeled = replace(unrelated, declaration="CheckPacket", call_args_hf="let _r = Validator.Flag(true);")
        invalid = package_evidence.compare_locked_packages(
            ROOT, tight_dir, t_lock, base_dir, b_lock, domain_witnesses=[mislabeled],
        )
        ensure(invalid["verdict"] == "refused-stale-or-invalid" and invalid["kernel_replayed"] is False,
               f"a witness with a mislabeled target was accepted: {invalid}")
        ensure(any("probe does not directly call 'Validator.CheckPacket'" in str(reason)
                   for reason in _as_list(invalid["refusal_reasons"], "refusal_reasons")), str(invalid))

        vacuous = package_evidence.compare_locked_packages(
            ROOT, base_dir, b_lock, vac_dir, v_lock, domain_witnesses=witnesses,
        )
        ensure(vacuous["verdict"] == "refused-stale-or-invalid",
               f"contradictory requires bounds did not trigger refusal: {vacuous}")
        dom_vac = _as_dict(vacuous["domain_checks"], "domain_checks")
        ensure(dom_vac["vacuous_domain"] is True, f"vacuous_domain flag missing: {dom_vac}")


def _vacuity_binds_public_caller_requirements() -> None:
    with TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        lock = workspace / "domains.lock"
        path = _write(workspace, "domains", "v1", {}, "Domains") / "module.hf"
        source = """module Domains;
// The public domain admits n ≥ 4.
definition Nat Private(Nat n)
    requires n < 4
    requires n >= 4
    => n;
public definition Nat Public(Nat n)
    requires n >= 4
    ensures n < 2 ==> result == n
    => n;
"""
        path.write_text(source, encoding="utf-8")
        _format_and_lock(workspace, "domains", "v1", lock, [path])
        witness = package_evidence.DomainWitness("four", "Domains", "Public", "4")
        accepted = package_evidence.compare_locked_packages(
            ROOT, workspace, lock, workspace, lock, domain_witnesses=[witness],
        )
        domain = _as_dict(accepted["domain_checks"], "domain checks")
        ensure(accepted["verdict"] == "compatible-source-verified" and accepted["kernel_replayed"] is True
               and domain["vacuous_domain_findings"] == [], str(accepted))

        tightened = workspace / "tightened"
        bad_lock = tightened / "domains.lock"
        bad_path = _write(tightened, "domains", "v1", {}, "Domains") / "module.hf"
        bad_path.write_text(source.replace("    ensures n < 2", "    requires n < 4\n    ensures n < 2"), encoding="utf-8")
        _format_and_lock(tightened, "domains", "v1", bad_lock, [bad_path])
        refused = package_evidence.compare_locked_packages(
            ROOT, workspace, lock, tightened, bad_lock, domain_witnesses=[witness],
        )
        domain = _as_dict(refused["domain_checks"], "domain checks")
        findings = _as_list(domain["vacuous_domain_findings"], "empty domains")
        ensure(refused["verdict"] == "refused-stale-or-invalid" and len(findings) == 1, str(refused))
        finding = _as_dict(findings[0], "public caller domain")
        ensure((finding["side"], finding["module"], finding["declaration"]) == ("candidate", "Domains", "Public"),
               str(finding))
        line = bad_path.read_text(encoding="utf-8").splitlines()[cast("int", finding["line"]) - 1]
        ensure(line[cast("int", finding["column"]) - 1:].startswith("n < 4"), f"{line!r}: {finding}")


def _widened_effects_and_removed_prohibition() -> None:
    with TemporaryDirectory() as tmp:
        base_dir = Path(tmp) / "baseline"
        cand_dir = Path(tmp) / "candidate"

        b_pkg = _write(base_dir, "store", "v1", {}, "Store.API")
        (b_pkg / "module.hf").write_text(
            """module Store.API;
public u32 Update(ref u32 x, in u32 y)
    ~> reads(y), !writes(x)
    ensures result == y
{
    return y;
}
""",
            encoding="utf-8",
        )
        b_lock = base_dir / "lock.json"
        _format_and_lock(base_dir, "store", "v1", b_lock, [b_pkg / "module.hf"])

        c_pkg = _write(cand_dir, "store", "v1", {}, "Store.API")
        (c_pkg / "module.hf").write_text(
            """module Store.API;
public u32 Update(ref u32 x, in u32 y)
    ~> reads(y), writes(x)
    ensures result == y
{
    x = y;
    return y;
}
""",
            encoding="utf-8",
        )
        c_lock = cand_dir / "lock.json"
        _format_and_lock(cand_dir, "store", "v1", c_lock, [c_pkg / "module.hf"])

        report = package_evidence.compare_locked_packages(ROOT, base_dir, b_lock, cand_dir, c_lock)
        ensure(report["verdict"] == "breaking-contract-change",
               f"widened effects / removed prohibition did not fail compatibility: {report}")
        raw_flags = _as_list(report["risk_flags"], "risk_flags")
        flags = {str(flag) for flag in raw_flags}
        ensure({"effects-changed", "effects-widened", "prohibition-removed"} <= flags,
               f"expected effect risk flags missing: {flags}")


def _stale_lock_refusal() -> None:
    with TemporaryDirectory() as tmp:
        base_dir = Path(tmp) / "baseline"
        cand_dir = Path(tmp) / "candidate"

        b_pkg = _write(base_dir, "pkg", "v1", {}, "Pkg")
        (b_pkg / "module.hf").write_text("module Pkg;\npublic u32 Val() => 1u32;\n", encoding="utf-8")
        b_lock = base_dir / "lock.json"
        _format_and_lock(base_dir, "pkg", "v1", b_lock, [b_pkg / "module.hf"])

        c_pkg = _write(cand_dir, "pkg", "v1", {}, "Pkg")
        (c_pkg / "module.hf").write_text("module Pkg;\npublic u32 Val() => 1u32;\n", encoding="utf-8")
        c_lock = cand_dir / "lock.json"
        _format_and_lock(cand_dir, "pkg", "v1", c_lock, [c_pkg / "module.hf"])

        # Mutate candidate source after locking without renewing candidate_lock.
        (c_pkg / "module.hf").write_text("module Pkg;\npublic u32 Val() => 2u32;\n", encoding="utf-8")

        report = package_evidence.compare_locked_packages(ROOT, base_dir, b_lock, cand_dir, c_lock)
        ensure(report["verdict"] == "refused-stale-or-invalid", f"stale lock was not refused: {report}")
        raw_reasons = _as_list(report["refusal_reasons"], "refusal_reasons")
        reasons = " ".join(str(item) for item in raw_reasons)
        ensure("stale package lock" in reasons, f"stale lock refusal omitted cause: {report}")


def _theorem_statement_matching() -> None:
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for side, declaration in (
            ("baseline", "Original(Nat left, bool flag, Nat right) ensures 0 + (left + right) == left + right"),
            ("candidate", "Renamed(bool test, Nat second, Nat first) ensures first + second == first + second"),
        ):
            workspace = root / side
            path = _write(workspace, "algebra", "v1", {}, "Algebra") / "module.hf"
            statement = declaration.split(" ensures ", 1)[1]
            path.write_text(
                f"module Algebra;\npublic lemma {declaration} proof {{ assert {statement}; }}\n", encoding="utf-8",
            )
            _format_and_lock(workspace, "algebra", "v1", workspace / "lock.json", [path])

        baseline, candidate = root / "baseline", root / "candidate"
        for replay, expected in ((False, "candidates"), (True, "replayed")):
            report = package_evidence.compare_locked_packages(
                ROOT, baseline, baseline / "lock.json", candidate, candidate / "lock.json",
                match_theorems=True, replay_rocq=replay,
            )
            diff = _as_dict(report["contract_diff"], "contract_diff")
            ensure("theorem_matches" in diff, f"locked theorem comparison refused: {report['refusal_reasons']}")
            matching = _as_dict(diff["theorem_matches"], "theorem_matches")
            ensure(matching["status"] == expected, f"expected {expected}: {matching}")
            matches = _as_list(matching["matches"], "matches")
            ensure(len(matches) == 1, f"expected one theorem match: {matching}")
            match = _as_dict(matches[0], "match")
            ensure(match["candidate"] == "Algebra.Renamed" and match["baseline"] == "Algebra.Original",
                   f"wrong theorem pair: {match}")
            ensure(report["verdict"] == "breaking-contract-change", "theorem match hid a removed export")

    nat = "Corelib.Init.Datatypes.nat"
    eq = f"@Corelib.Init.Logic.eq {nat}"
    left = theorem_matching.fingerprint(f"(forall (holdfast_v0 : {nat}), ({eq} holdfast_v0 (0 : {nat})))")
    right = theorem_matching.fingerprint(f"(forall (holdfast_v1 : {nat}), ({eq} (0 : {nat}) holdfast_v1))")
    changed = theorem_matching.fingerprint(f"(forall (holdfast_v1 : {nat}), ({eq} (1 : {nat}) holdfast_v1))")
    if left is None or right is None or changed is None:
        raise AssertionError("plain natural equalities should be indexed")
    ensure(left.fingerprint == right.fingerprint != changed.fingerprint, "equality fingerprints lost operand identity")
    dependent = f"(forall (holdfast_v0 : {nat}), (forall (holdfast_v1 : holdfast_v0), ({eq} holdfast_v0 holdfast_v0)))"
    ensure(theorem_matching.fingerprint(dependent) is None, "dependent telescope was reordered")
    proof = theorem_matching.equivalence("symmetry", left, right)
    rocq_cache.verify_gallina_units(
        [("StatementSymmetry.v", ("Require Corelib.Init.Logic.\n" + proof).encode("utf-8"))],
        audit_imports=("StatementSymmetry",), theorem_refs=("symmetry",), module_name="StatementSymmetry",
    )


def _retained_caller_proof() -> None:
    report = package_evidence.qualify_retained_caller(ROOT)
    ensure(report["accepted"] is True and report["endpoint"] == "source-verified", str(report))
    caller = _as_dict(report["caller"], "caller")
    providers = _as_dict(report["providers"], "providers")
    direct = _as_dict(providers["direct"], "direct provider")
    indexed = _as_dict(providers["indexed"], "indexed provider")
    for provider in (direct, indexed):
        ensure(provider["caller_gallina_sha256"] == caller["gallina_sha256"], str(report))
        ensure(provider["kernel_assumptions"] == [], str(report))
    for key in ("lock_sha256", "provider_instance", "provider_gallina_sha256"):
        ensure(direct[key] != indexed[key], f"provider identity should differ on {key}")
    refusals = _as_dict(report["refusals"], "refusals")
    ensure(set(refusals) == {
        "wrong-law", "changed-contract", "stale-provider-pin", "changed-caller-proof", "changed-caller-source",
    }, f"unexpected refusals: {refusals}")


def cases() -> list[Case]:
    return [
        Case("private refactor preserves public contract and replays opaque client",
             _private_refactor_compatible, lane="toolchain"),
        Case("locked package comparison requires one exact frozen caller and records pending replay",
             _locked_client_identity, lane="toolchain"),
        Case("unchanged signature transitive assumption fails trust policy then recovers",
             _transitive_assumption_policy_violation_and_recovery, lane="toolchain"),
        Case("frozen package comparison checks locked foreign premise scope and provenance",
             _compare_locked_foreign_premises, lane="toolchain"),
        Case("weakened public ensures breaks frozen opaque client proof",
             _weakened_ensures_breaks_opaque_client, lane="toolchain"),
        Case("validator bounded domain witnesses detect tightening and vacuous domains",
             _validator_bounded_domain_witnesses_and_vacuity, lane="toolchain"),
        Case("vacuity binds the public caller's requirements", _vacuity_binds_public_caller_requirements, lane="toolchain"),
        Case("widened effects and removed prohibition fail compatibility with risk flags",
             _widened_effects_and_removed_prohibition, lane="toolchain"),
        Case("stale package lock is refused before compatibility credit",
             _stale_lock_refusal, lane="toolchain"),
        Case("reordered theorem statements remain advisory after independent replay",
             _theorem_statement_matching, lane="toolchain"),
        Case("retained caller proof replays with separately pinned providers", _retained_caller_proof, lane="toolchain"),
    ]
