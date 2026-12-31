# SPDX-License-Identifier: Apache-2.0
"""Locked finite maps and the two-update roster proof."""

import json
import shutil
import subprocess
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    assurance_presets,
    map_binding,
    map_replay,
    minicic_checker,
    minicic_trial,
    packages,
    proofenv,
    rocq_cache,
    verification_statement,
)
from toolchain.ast import HoldFastError
from toolchain.cli import holdfast_parser as cli
from toolchain.hashing import file_sha256, sha256_bytes

ROOT = TOOLS.parent
WORKSPACE = ROOT / "examples" / "math-packages"


def _replay() -> None:
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "roster.lock"
        packages.lock_package(ROOT, WORKSPACE, "roster", "v1", lock)
        _, _, modules = packages.checked_modules(ROOT, WORKSPACE, lock, linked_proofs=True)
        client = modules["Roster.Shifts"]
        ensure(client.proof_unit is not None and client.proof_unit.dependencies == ("Math.Maps",),
               "the roster proof lost its dependency on the finite map library")
        ensure(client.gallina.count("_ReadOutside") == 2, "expected a frame lemma application for each fill")
        for old, new, reason in (
            ("Corelib.Init.Nat.add", "Corelib.Init.Nat.div", "unsupported map primitive"),
            ("Require HoldFastUnit_", "Require ChangedUnit_", "unsupported linked proof header"),
            ("Definition holdfast_m", "Axiom holdfast_m", "unsupported map declaration"),
            ("(24 : Corelib", "(65 : Corelib", "numerals up to 64"),
        ):
            altered = replace(client, gallina=client.gallina.replace(old, new, 1))
            with raises(ValueError) as failure:
                map_replay.emit({**modules, client.module: altered})
            ensure(reason in str(failure.exception), f"wrong emitter refusal: {failure.exception}")

        policy = assurance_presets.parse_policy({"preset": "safe"})
        report = assurance_presets.evaluate_package_assurance(
            ROOT, WORKSPACE, lock, policy, replay=True, use_replay_cache=False,
        )
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True,
               f"linked proof replay failed: {report.violations}")
        ensure(not report.coverage["assumptions"], "the roster proof introduced assumptions")
        checked = {claim.declaration for claim in report.claims if claim.establishing_outcome == "kernel-proof"}
        expected = {"SizePreserved", "ReadInside", "ReadOutside", "ReadSet", "ReadOther",
                    "OtherShiftsUnchanged", "ShiftBoundaries"}
        ensure(expected <= checked, f"missing kernel proofs: {sorted(expected - checked)}")


def _translation() -> None:
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "roster.lock"
        packages.lock_package(ROOT, WORKSPACE, "roster", "v1", lock)
        _, closure, linked = packages.checked_modules(ROOT, WORKSPACE, lock, linked_proofs=True)
        units = map_replay.emit(linked)
        client = linked["Roster.Shifts"]

        # Both 17 and 18 read as zero. Conversion even accepts the changed
        # proof at the original [claim type](../toolchain/MapClaims.v#match_after).
        earlier, declaration, last = client.gallina.rpartition("Definition ")
        moved = earlier + declaration + last.replace("(17 : Corelib.Init.Datatypes.nat)", "(18 : Corelib.Init.Datatypes.nat)")
        changed = {**linked, client.module: replace(client, gallina=moved)}
        shifted = map_replay.emit(changed)
        ensure(shifted["Roster"] != units["Roster"], "the shifted boundary did not change")
        with raises(ValueError) as altered:
            map_binding.verify(closure, linked, shifted)
        ensure("ShiftBoundaries_ensures_3 signature" in str(altered.exception), str(altered.exception))
        with raises(ValueError) as coordinated:
            map_binding.verify(closure, changed, shifted)
        ensure("differs from its source boundary" in str(coordinated.exception), str(coordinated.exception))

        header, assignment, _ = units["Roster"].rpartition(b":=\n")
        proof_only = header + assignment + shifted["Roster"].rpartition(b":=\n")[2]
        with raises(ValueError) as proof:
            map_binding.verify(closure, linked, {**units, "Roster": proof_only})
        ensure("ShiftBoundaries_ensures_3 body" in str(proof.exception), str(proof.exception))
        with raises(ValueError) as truncated:
            map_binding.verify(closure, linked, {**units, "Roster": header.rpartition(b"Definition ")[0]})
        ensure("incomplete or extra map declarations" in str(truncated.exception), str(truncated.exception))
        with raises(ValueError) as stale:
            map_binding.verify(replace(closure, sources={**closure.sources, client.module: b""}), linked, units)
        ensure("map source digest mismatch" in str(stale.exception), str(stale.exception))

        # The same unbound variable survives the spelling comparison in both forms.
        unbound = last.replace("Corelib.Init.Datatypes.tt", "holdfast_v777")
        changed = {**linked, client.module: replace(client, gallina=earlier + declaration + unbound)}
        with raises(ValueError) as escaped:
            map_binding.verify(closure, changed, map_replay.emit(changed))
        ensure("unbound or shadowed map variable" in str(escaped.exception), str(escaped.exception))
        syntax = json.loads(client.syntax)
        syntax["ast"]["declarations"].pop(0)
        missing = replace(client, syntax=client.encode_syntax(syntax))
        with raises(ValueError) as dropped:
            map_binding.verify(closure, {**linked, client.module: missing}, units)
        ensure("changed source imports" in str(dropped.exception), str(dropped.exception))
        wrong_scope = replace(closure.scopes[client.module], instance="0" * 64)
        with raises(ValueError) as mismatched:
            map_binding.verify(replace(closure, scopes={**closure.scopes, client.module: wrong_scope}), linked, units)
        ensure("changed proof unit" in str(mismatched.exception), str(mismatched.exception))

        for unit, before, after, reason in (
            ("Roster", b"Provider_ReadOutside", b"Provider_ReadInside", "OtherShiftsUnchanged body"),
            ("Provider", b"mltb", b"mleb", "Fill body"),
            ("Provider", b"v0 : Type", b"v1 : Type", "Map body"),
            ("Provider", b"choose v", b"choose mnat v", "Fill body"),
            ("Roster", b"MapKernel Provider.", b"MapKernel.", "changed imports"),
            ("MapClaims", b"tuesday seventeen", b"tuesday twelve", "changed map replay input"),
        ):
            candidate = {**units, unit: units[unit].replace(before, after, 1)}
            with raises(ValueError) as failure:
                map_binding.verify(closure, linked, candidate)
            ensure(reason in str(failure.exception), f"wrong translation refusal: {failure.exception}")


def _mutation_failures() -> None:
    with (TemporaryDirectory() as directory, patch.object(proofenv, "rocq_command", return_value=["rocq"]),
          patch.object(minicic_checker, "check_gallina_package") as independent,
          patch.object(rocq_cache, "compile_minicic_unit") as compile_unit):
        def check() -> None:
            map_replay._require_refusal(Path(directory), {"Roster": b""}, "Roster", "type mismatch", "bad binder")

        refused = minicic_checker.MiniCicVerdict("rejected", (), (), "", "Roster: type mismatch")
        for bad in (replace(refused, status="accepted"), replace(refused, status="exhausted"),
                    replace(refused, status="unsupported"), replace(refused, error="Roster: unrelated")):
            independent.return_value = bad
            with raises(ValueError):
                check()
        compile_unit.assert_not_called()
        independent.return_value = refused
        for code, error in ((0, "bad binder"), (-9, "bad binder"), (1, "other")):
            compile_unit.return_value = subprocess.CompletedProcess(["rocq"], code, stderr=error)
            with raises(ValueError):
                check()
        compile_unit.return_value = subprocess.CompletedProcess(
            ["rocq"], 1, stderr='File "./Roster.v", line 3, characters 8-11: Error: bad binder',
        )
        with raises(ValueError):
            map_replay._require_refusal(Path(directory), {"Roster": b""}, "Roster", "type mismatch", "bad binder", line=8)
        compile_unit.side_effect = subprocess.TimeoutExpired(["rocq"], 180)
        with raises(ValueError) as timeout:
            check()
        ensure("timed out" in str(timeout.exception), str(timeout.exception))


def _measurement_controls() -> None:
    ensure(minicic_trial._summary([99, 4, 2, 1, 3, 8]) == {
        "first_ns": 99, "warm_ns": [4, 2, 1, 3, 8], "median_ns": 3, "p95_ns": 8, "max_ns": 8,
    }, "wrong warm timing statistics")
    with raises(ValueError):
        minicic_trial._summary([1, 2, 3, 4, 5])
    units = {"Probe": b"Definition t : Type := Prop."}
    accepted = minicic_checker.check_gallina_package("Probe", units)
    declined = replace(accepted, status="exhausted", error="out of fuel")
    with patch.object(minicic_checker, "check_gallina_package", return_value=declined):
        with raises(ValueError) as coverage:
            minicic_trial.controls()
        ensure("at_budget" in str(coverage.exception), "a uniform decline counted as agreement")
    # Decline on the discarded warmup, then change just the counters.
    changed = replace(accepted, work=replace(accepted.work, reduction_steps=0))
    for altered, reason in ((declined, "changed the verdict"), (changed, "unstable")):
        with patch.object(minicic_checker, "check_gallina_package", side_effect=[accepted, accepted, altered]):
            with raises(ValueError) as mismatch:
                minicic_trial._pair("Probe", units, accepted)
            ensure(reason in str(mismatch.exception), "missed a warmup disagreement")


def _dual_replay() -> None:
    with TemporaryDirectory() as temp:
        output = Path(temp) / "retained"
        with (patch.object(rocq_cache, "compile_minicic_unit", wraps=rocq_cache.compile_minicic_unit) as compile_unit,
              patch.object(rocq_cache, "check_kernel", wraps=rocq_cache.check_kernel) as rocqchk):
            report = map_replay.qualify(ROOT, output, measure=True)
        saved = json.loads((output / "report.json").read_bytes())
        ensure(saved == report and saved["accepted"] and saved["stale_lock_refused"], "incomplete map trial")
        ensure(saved["changed_units"] == ["Provider"], "caller changed after provider upgrade")
        probes = saved["measurement"]["probes"]
        ensure({name: case["status"] for name, case in probes.items()} == {
            "at_budget": "accepted", "over_budget": "exhausted", "assumption": "unsupported",
            "truncated": "rejected", "trailing": "rejected", "positivity": "rejected", "guard": "rejected",
        }, "changed checker coverage")
        with raises(ValueError) as collision:
            map_replay.qualify(ROOT, output)
        ensure("new output directory" in str(collision.exception), "expected a fresh destination")
        expected_compilations: list[str] = []
        checkers = {
            "minicic": saved["minicic_sha256"],
            "rocq": rocq_cache.compiler_sha256(proofenv.rocq_command()),
            "rocqchk": rocq_cache.compiler_sha256(proofenv.rocqchk_command()),
        }
        checker_sources = {name: file_sha256(TOOLS / "toolchain" / name)
                           for name in ("minicic_checker.py", "minicic_arithmetic.py")}
        ensure(saved["minicic_sha256"] == minicic_checker.package_digest(tuple(checker_sources), checker_sources),
               "checker identity omitted a reduction implementation")
        receipt = Path(temp) / "receipt.json"
        for version, count in (("v1", 22), ("v2", 27)):
            row = saved["versions"][version]
            base = output / version
            ensure(row["lock_sha256"] == file_sha256(base / "roster.lock"), "wrong retained package lock")
            ensure(len(row["generated"]) == count, "missing definitions or proofs in the dual replay")
            translated = [item.split(".", 1)[1] for item in row["generated"]]
            ensure(row["translation"]["declarations"] == translated, "unchecked translated declaration")
            ensure(row["translation"]["boundaries"] == [
                {"hour": hour, "value": value} for hour, value in ((8, 1), (12, 0), (13, 2), (17, 0))
            ], "incorrect source boundary observations")
            ensure(len(row["claims"]) == 12 and not row["assumptions"], "missing or conditional claim")
            ensure(row["wrong_gap_refused"] == ["minicic", "rocq"], "false gap assignment survived")
            ensure(row["wrong_gap_minicic_status"] == "rejected", "wrong gap did not reach a decision")
            modes = row["checker_modes"]
            for prefix in ("", "wrong_gap_"):
                ensure(0 < modes[prefix + "parallel_prefixes"] < modes[prefix + "parallel_bodies"],
                       "no reduction in checked prefixes sent to workers")
            ensure(modes["serial_ns"] == row["minicic_ns"] and modes["parallel_bodies"] > 0
                   and modes["memo_hits"] > 0 and modes["arithmetic_hits"] > 0
                   and modes["shadow_memo_hits"] > 0 and modes["shadow_arithmetic_hits"] > 0
                   and modes["shadow_beta_fusions"] > 0 and modes["beta_fusions"] > 0
                   and modes["reference_ns"] > 0 and modes["parallel_ns"] > 0,
                   f"incomplete checker comparison: {modes}")
            for name, digest in row["units"].items():
                ensure(file_sha256(base / f"{name}.v") == digest, "retained unit differs from checked bytes")
            sidecar = base / "dual-kernel.json"
            dual = json.loads(sidecar.read_bytes())
            profile = row["profile"]
            units = {name: (base / f"{name}.v").read_bytes() for name in dual["checked_units"]}
            bad = {**units, "WrongGap": (base / "WrongGap.v").read_bytes()}
            for outcome, sources in (("accepted", units), ("rejected", bad)):
                pair = profile[outcome]
                ensure(profile["baseline"][outcome] == minicic_trial._digest(sources), "wrong measured closure")
                for mode in ("optimized", "reference"):
                    sample = pair[mode]
                    ensure(len(sample["warm_ns"]) == 5 and sample["peak_python_bytes"] > 0, "missing measurements")
                ensure(pair["optimized"]["work"]["reduction_steps"] < pair["reference"]["work"]["reduction_steps"]
                       and pair["capacity_1"]["conversion_resets"] > 0
                       and pair["capacity_0"]["reduction_bypasses"] > 0, "missing work or pressure comparison")
            accepted = minicic_checker.check_gallina_package("MapClaims", units)
            refused = minicic_checker.check_gallina_package("WrongGap", bad)
            increased = replace(refused, work=replace(refused.work, reduction_steps=100_000))
            with raises(ValueError) as regression:
                minicic_trial.profile(version, units, bad, accepted, increased)
            ensure("work budget" in str(regression.exception), "ignored extra work on a false claim")
            with raises(ValueError) as changed:
                minicic_trial.profile(version, units, {**bad, "WrongGap": bad["WrongGap"] + b" "}, accepted, refused)
            ensure("frozen" in str(changed.exception), "timed different bytes with the same diagnostic")
            ensure(row["dual_kernel_sha256"] == file_sha256(sidecar) and row["dual_kernel"] == dual,
                   "retained dual report differs from the map trial")
            ensure(dual["agreed"] is True and dual["source_sha256"] == row["units"]
                   and dual["digest_sha256"] == row["digest"] and dual["checker_sha256"] == checkers,
                   "replay identities changed between reports")
            expected_compilations.extend(f"{unit}.v" for unit in [*dual["checked_units"], "WrongGap"])
            expected_compilations.extend((
                "minicic_core.v", "minicic_arithmetic.v", "MapCertificates.v", "MapCore.v", "AuditMiniCore.v",
            ))
            mutations = row["mutations"]
            expected = {
                "swapped_limits": "accepted", "moved_boundary": "accepted", "misbound_gap": "accepted",
                "stale_dependency": "not_run", "changed_require": "not_run",
                "wrong_domain": "rejected", "missing_import": "rejected",
            }
            ensure(mutations.keys() == expected.keys(), "missing or unexpected map control")
            for name, status in expected.items():
                case = mutations[name]
                ensure(case["refusal"] and case["minicic_status"] == case["rocq_status"] == status,
                       f"wrong translation or kernel result for {version}/{name}")
                if status != "not_run":
                    ensure(case["unit_sha256"] != row["units"][case["unit"]], f"no-op mutation {name}")
                if status == "accepted":
                    hashes = {**row["units"], case["unit"]: case["unit_sha256"]}
                    ensure(case["digest_sha256"] == minicic_checker.package_digest(dual["checked_units"], hashes),
                           f"wrong mutated package identity for {name}")
                    expected_compilations.extend(f"{unit}.v" for unit in dual["checked_units"])
            expected_compilations.extend(("MapKernel.v", "Provider.v", "Roster.v", "Roster.v"))
            expected_compilations.extend(["Roster.v"] * 23)
            family = row["hour_substitutions"]
            cases = family["cases"]
            ensure(family["original_hour"] == 17
                   and family["refusal"] == "Roster_ShiftBoundaries_ensures_3 differs from its source boundary",
                   "wrong scope for statement-only substitutions")
            ensure((family["translation_refused"], family["minicic_accepted"], family["minicic_rejected"],
                    family["rocq_accepted"], family["rocq_rejected"]) == (23, 15, 8, 15, 8),
                   "incomplete statement-only controls")
            ensure([case["hour"] for case in cases] == [h for h in range(24) if h != 17],
                   "missing or duplicate substitute hour")
            ensure(len({case["linked_roster_sha256"] for case in cases} | {row["linked_gallina_sha256"]["Roster.Shifts"]})
                   == 24, "linked substitutions must all differ")
            prefix, marker, last = (base / "Roster.v").read_bytes().rpartition(b"Definition ")
            signature, assignment, proof = last.partition(b":=\n")
            ensure(family["proof_sha256"] == sha256_bytes(proof), "wrong retained proof")
            for case in cases:
                hour = case["hour"]
                expected_status = "rejected" if hour in (8, 9, 10, 11, 13, 14, 15, 16) else "accepted"
                ensure(case["minicic_status"] == case["rocq_status"] == expected_status,
                       f"wrong conversion at hour {hour}")
                if expected_status == "accepted":
                    ensure(case["rocqchk_status"] == "accepted" and case["assumptions"] == [],
                           f"incomplete Rocq audit at hour {hour}")
                else:
                    ensure(case["rocqchk_status"] == "not_run" and "assumptions" not in case
                           and case["line"] == (prefix + marker + signature + assignment).count(b"\n") + 1,
                           f"wrong Rocq refusal location at hour {hour}")
                moved = signature.replace(b"(ms " * 17 + b"mz" + b")" * 17, b"(ms " * hour + b"mz" + b")" * hour)
                digest = sha256_bytes(prefix + marker + moved + assignment + proof)
                ensure(case["roster_sha256"] == digest, f"unexpected change at hour {hour}")
                hashes = {**row["units"], "Roster": digest}
                ensure(case["input_sha256"] == minicic_checker.package_digest(("MapKernel", "Provider", "Roster"), hashes),
                       f"wrong checker input at hour {hour}")
            receipt.write_text(json.dumps(row), encoding="utf-8")
            buf = StringIO()
            with redirect_stdout(buf):
                code = cli.main(["statement", "--receipt", str(receipt), "--dual-kernel", str(sidecar)])
            ensure(code == 0, f"statement rejected the {version} sidecar")
            stmt = json.loads(buf.getvalue())
            ensure(stmt["dual_kernel"] == dual and stmt["field_provenance"]["dual_kernel"] == "sidecar-bound",
                   "map statement lost the bound dual replay")
            fragment = row["verified_fragment"]
            ensure(not fragment["assumptions"], "map fragment introduced assumptions")
            fusion = fragment["fusion"]
            ensure(fusion["kernel_sha256"] == row["units"]["MapKernel"]
                   and fusion["checker_sha256"] == checker_sources["minicic_checker.py"]
                   and len(fusion["checks"]) == 7 and set(fusion["checks"]) <= set(fragment["theorems"]),
                   "executable beta replay lost its checked closure")
            arithmetic = fragment["arithmetic"]
            ensure(arithmetic["kernel_sha256"] == row["units"]["MapKernel"]
                   and arithmetic["checker_sha256"] == checker_sources["minicic_checker.py"]
                   and arithmetic["recognizer_sha256"] == checker_sources["minicic_arithmetic.py"]
                   and arithmetic["accepted_folds"] == modes["arithmetic_hits"]
                   and arithmetic["refused_folds"] == modes["wrong_gap_arithmetic_hits"]
                   and arithmetic["refused_folds"] > arithmetic["accepted_folds"]
                   and "WrongGap.gap_is_morning" in arithmetic["symbols"]
                   and {"ArithmeticRuns.all_calls", "ArithmeticRuns.reduced", "ArithmeticRuns.interpreted"}
                   <= set(arithmetic["checks"]) <= set(fragment["theorems"]),
                   "arithmetic replay lost an input, prefix or refusal")
            workers = fragment["ordered_workers"]
            ensure(len(workers["checks"]) == 3 and set(workers["checks"]) <= set(fragment["theorems"]),
                   "missing ordered worker controls")
            required = {
                "MiniCore.reduction_reuse", "MiniCore.conversion_reuse", "MiniCore.cached_checker_exact",
                "MiniCore.bounded_memo_exact", "MiniCore.bounded_trace_exact", "MiniCore.bounded_checker_exact",
                "MiniCore.Dependent.bounded_whnf_exact", "MiniCore.Fusion.fusion_exact", "MiniCore.Fusion.contract_exact",
                "MiniCore.Fusion.Resident.optimize_exact", "MiniCore.Fusion.Resident.instantiate_exact",
                "MiniCore.Fusion.Resident.blocks_exact", "MiniCore.Fusion.Resident.quote_injective",
                "MiniCore.batch_exact", "MiniCore.pending_sound", "MiniCore.batch_order_independent",
                "MiniCore.Ordered.completion_order", "MiniCore.Ordered.first_failure",
                "MiniCore.Ordered.publication_exact", "MiniCore.Ordered.certificate_publication",
                "MiniCore.Dependent.product_inversion", "MiniCore.Dependent.product_not_sort",
                "MiniCore.Dependent.weak_head_preservation", "MiniCore.Dependent.whnf_total",
                "MiniCore.Dependent.whnf_more_fuel", "MiniCore.Dependent.cached_whnf_exact",
                "MiniCore.Dependent.cached_whnf_preserves_type", "MiniCore.Dependent.refuse_stale_whnf",
                "Arithmetic.checked_exact", "Arithmetic.literal_exact", "Arithmetic.reduce_exact",
                "Arithmetic.stable", "Arithmetic.charged", "Arithmetic.transcript",
                "Arithmetic.Conversion.shortcut", "Arithmetic.Conversion.calls",
                "MapBridge.Calls.correct", "MapBridge.Calls.replay", "MapBridge.Calls.derive",
                "MapBridge.closed_arithmetic_exact", "MapBridge.roster_batch",
            }
            ensure(required <= set(fragment["theorems"]), "missing checker or arithmetic audit")
            ensure({"MiniCore.replay_bytes_exact", "MapBridge.frame", "MapBridge.changed_hour_refused",
                    "MapBridge.changed_result_refused"} <= set(fragment["theorems"]), "missing fragment audit")
            ensure({"MapBridge.same_iff", "MapBridge.product_exact", "MapBridge.choose_exact",
                    "MapBridge.add_exact", "MapBridge.leb_exact", "MapBridge.ltb_exact", "MapBridge.eqb_exact",
                    "MapBridge.read_fill", "MapBridge.read_set", "MapBridge.read_roster", "MapBridge.native_frame"}
                   <= set(fragment["theorems"]), "missing map primitive or roster semantics")
            ensure(len(fragment["certificates_hex"]) == 9, "incomplete map certificates")
        original = saved["versions"]["v1"]["verified_fragment"]["certificates_hex"]
        ensure(saved["versions"]["v2"]["verified_fragment"]["certificates_hex"] == original,
               "provider representation changed the replay certificates")
        ensure([call.args[2] for call in compile_unit.call_args_list] == expected_compilations,
               "each map version must compile its closure, verified fragment and controls once")
        audits = [call for call in rocqchk.call_args_list if tuple(call.args[1]) == ("MapKernel", "Provider", "Roster")]
        ensure(len({call.args[0] for call in audits}) == len(audits) == 30
               and all(call.kwargs["use_cache"] is False for call in audits),
               "each convertible hour must have its own fresh Rocq audit")
        with raises(ValueError, msg="accepted the old roster report after the provider upgrade"):
            verification_statement.render_statement(receipt, dual_kernel_path=output / "v1/dual-kernel.json")

        # The mutant applies the same proof terms to an inclusive update.
        changed = (output / "v2/Provider.v").read_bytes().replace(b"(mltb ", b"(mleb ", 1)
        result = minicic_checker.check_gallina_package("Provider", {
            "MapKernel": (output / "v2/MapKernel.v").read_bytes(), "Provider": changed,
        })
        ensure(not result.accepted and result.error.startswith("Provider: type mismatch"),
               f"unexpected result for an inclusive fill: {result.error}")


def _refusals() -> None:
    with TemporaryDirectory() as directory:
        workspace = shutil.copytree(WORKSPACE, Path(directory) / "packages")
        provider = workspace / "finite-maps/v1/Maps.hf"
        client = workspace / "roster/v1/Shifts.hf"
        lock = Path(directory) / "roster.lock"
        packages.lock_package(ROOT, workspace, "roster", "v1", lock)
        original = provider.read_text(encoding="utf-8")
        provider.write_text(original.replace("key < limit", "key <= limit", 1), encoding="utf-8")
        with raises(ValueError) as stale:
            packages.checked_modules(ROOT, workspace, lock)
        ensure("stale package lock" in str(stale.exception), str(stale.exception))

        def refuse(module: str, reason: str) -> None:
            packages.lock_package(ROOT, workspace, "roster", "v1", lock)
            with raises(HoldFastError) as failure:
                packages.checked_modules(ROOT, workspace, lock, linked_proofs=True)
            message = failure.exception.message
            ensure(failure.exception.kind == "type" and module in message and reason in message,
                   f"expected {reason}, got {failure.exception}")

        refuse("Math.Maps", "assert justification does not establish the asserted proposition")
        provider.write_text(original, encoding="utf-8")
        shifts = client.read_text(encoding="utf-8")
        for change, replacement, reason in (
            ("Maps.Read(Tuesday(), 12) == 0", "Maps.Read(Tuesday(), 12) == 1", "not definitionally equal"),
            ("Maps.Read(Tuesday(), 17)", "Maps.Read(Tuesday(), 24)", "call precondition"),
            (" && !(start + 5 <= hour && hour < start + 9)", "", "does not establish"),
        ):
            client.write_text(shifts.replace(change, replacement), encoding="utf-8")
            refuse("Roster.Shifts", reason)


def cases() -> list[Case]:
    return [
        Case("generic finite map laws and quantified two-shift frame", _replay, lane="toolchain"),
        Case("map translations preserve exact terms even under conversion", _translation, lane="toolchain"),
        Case("map controls require the intended refusal in each kernel", _mutation_failures),
        Case("map measurements refuse coverage loss and unstable work", _measurement_controls),
        Case("dual replay of retained roster proofs across shifted storage", _dual_replay, lane="toolchain"),
        Case("stale maps, changed bounds and invalid client assertions", _refusals, lane="toolchain"),
    ]
