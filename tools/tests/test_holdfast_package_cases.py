# SPDX-License-Identifier: Apache-2.0
"""Exercise package-owned case selection, replay, and exact rejection."""

from __future__ import annotations

import shutil
import subprocess
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    elaborate,
    package_cases,
    package_selection,
    packages,
    parser,
    solver_ledger,
    sync_lowering,
)
from toolchain.elaborate_types import CheckedElaboration
from toolchain.jsonutil import json_digest

ROOT = TOOLS.parent
MANIFEST = ROOT / "examples/copy_service.cases.toml"
COPY_OBSERVATIONS = [
    "wire-wrap", "payload-limits", "view-bounds", "zero-generation-refused",
    "submitted", "busy-renewal-refused",
    "short-buffer-refused", "refusal-preserved-outputs", "retry-succeeded",
    "staged-snapshot-delivered", "destination-suffix-preserved",
    "drained-renewal-succeeded",
]


def _selection() -> None:
    listed = package_cases.run_manifest(ROOT, MANIFEST, names=("overlapping-spans", "copy-service-observations"),
                                        list_only=True)
    ensure(listed["cases"] == [
        {"name": "copy-service-observations", "kind": "native", "required_observations": COPY_OBSERVATIONS},
        {"name": "overlapping-spans", "kind": "reject"},
    ], f"selection did not preserve manifest order: {listed}")
    with raises(ValueError) as error:
        package_cases.run_manifest(ROOT, MANIFEST, names=("missing",), list_only=True)
    ensure("unknown package cases: missing" in str(error.exception), str(error.exception))


def _observation_manifest() -> None:
    with TemporaryDirectory(prefix="holdfast-case-expectations-") as temporary:
        directory = Path(temporary)
        manifest = directory / "cases.toml"
        (directory / "source.hf").touch()
        (directory / "driver.c").touch()
        native = """schema = 1
[[case]]
name = "native"
kind = "native"
source = "source.hf"
harness = "driver.c"
"""
        manifest.write_text(native, encoding="utf-8")
        legacy = package_cases.run_manifest(ROOT, manifest, list_only=True)
        ensure(legacy["cases"] == [{"name": "native", "kind": "native"}], str(legacy))
        for value in ('"one"', "[]", '["one", "one"]', '["bad name"]', '[""]', "[1]", "[{}]",
                      str(["x" * 65]), str([str(i) for i in range(65)])):
            manifest.write_text(f"{native}required_observations = {value}\n", encoding="utf-8")
            with raises(ValueError) as error:
                package_cases.run_manifest(ROOT, manifest, list_only=True)
            ensure("unique observation names" in str(error.exception), str(error.exception))
        replay = native.replace('kind = "native"', 'kind = "replay"').replace('harness = "driver.c"\n', "")
        manifest.write_text(replay + 'required_observations = ["one"]\n', encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, manifest, list_only=True)
        ensure("requires fields" in str(error.exception), str(error.exception))


def _optimization_coverage() -> None:
    lowered = sync_lowering.LoweredModule("Exercise", "", (), {})
    observed = "holdfast-observed:one\n"
    for second, reason in (("", "at -O2: missing ['one']"), (observed * 2, "counts differ between -O0 and -O2")):
        runs = [subprocess.CompletedProcess(["test"], 0, stdout="same", stderr=stderr)
                for stderr in (observed, second)]
        with patch.object(sync_lowering, "run_c11", side_effect=runs), raises(ValueError) as error:
            sync_lowering.verify_lowered_c(lowered, "", required_observations=("one",))
        ensure(reason in str(error.exception), str(error.exception))
    runs = [subprocess.CompletedProcess(["test"], 0, stdout=text, stderr="") for text in ("yes\n", "no\n")]
    with patch.object(sync_lowering, "run_c11", side_effect=runs), raises(package_cases.ObservationFailure) as mismatch:
        sync_lowering.verify_lowered_c(lowered, "", expected_stdout="yes\n")
    ensure("output at -O2" in str(mismatch.exception), str(mismatch.exception))
    second = "holdfast-observed:two\n"
    valid = observed + second + observed
    for bad in (valid + observed, observed + second, observed + observed + second):
        runs = [subprocess.CompletedProcess(["test"], 0, stdout="", stderr=trace) for trace in (valid, bad)]
        with patch.object(sync_lowering, "run_c11", side_effect=runs), raises(package_cases.ObservationFailure) as error:
            sync_lowering.verify_lowered_c(lowered, "", expected_trace=("one", "two", "one"))
        ensure("trace at -O2, event" in str(error.exception), str(error.exception))


def _typed_inputs() -> None:
    with TemporaryDirectory(prefix="holdfast-case-types-") as temp:
        directory = Path(temp)
        for path in ("m.hf", "h.c", "p.c"):
            (directory / path).touch()
        base = {"name": "test", "source": "m.hf"}
        native = {**base, "kind": "native", "harness": "h.c"}
        invalid: list[dict[str, object]] = [
            {**native, "timeout_seconds": True}, {**native, "timeout_seconds": 301},
            {**native, "expected_stdout": 0}, {**native, "providers": []},
            {**native, "expected_trace": []}, {**native, "expected_trace": ["x"] * 1025},
            {**native, "expected_trace": ["x"], "required_observations": ["y"]},
            {**native, "providers": ["p.c", "p.c"]}, {**native, "providers": ["m.hf"]},
            {**native, "providers": ["../provider.c"]},
            {**native, "providers": [{"source": "m.hf", "adapter": "m.hf"}]},
            {**base, "kind": "replay", "required_claims": ["missing-module"]},
            {**base, "kind": "replay", "required_claims": ["M.Claim"], "claim_sha256": {"M.Other": "a" * 64}},
            {**base, "kind": "replay", "claim_sha256": {"M.Claim": "b" * 64}},
            {**base, "kind": "reject", "diagnostic": {"kind": "type", "line": 1, "column": 1, "at": "foo"}},
            {**base, "kind": "reject", "diagnostic": {"kind": "type", "at": ""}},
            {**base, "kind": "reject", "diagnostic": {"kind": "type", "at": "x", "related": [1]}},
        ]
        for row in invalid:
            with raises(ValueError):
                package_cases.load_case(directory, row)
        anchor = package_cases.Diagnostic("type", None, None, at="aa")
        with raises(ValueError):
            anchor.resolve(b"aaa")
        ensure(anchor.resolve("é\r\né aa".encode()) == package_cases.Diagnostic("type", 2, 3), "wrong Unicode site")


def _integration() -> None:
    with TemporaryDirectory(prefix="holdfast-providers-") as temp:
        directory = Path(temp)
        harness = directory / "harness.c"
        source = directory / "sender.hf"
        source.write_text("module Sender;\npublic bool Send(bool ready) => ready;\n", encoding="utf-8")
        clock = directory / "clock.hf"
        clock.write_text("module Clock;\npublic bool Ready(bool busy) => !busy;\n", encoding="utf-8")
        adapter = directory / "adapter.c"
        adapter.write_text("_Bool read_clock(_Bool busy) { return Ready(busy); }\n", encoding="utf-8")
        wire = directory / "wire.c"
        wire.write_text("extern _Bool read_clock(_Bool);\n_Bool wire(void) { return read_clock(0); }\n",
                        encoding="utf-8")
        driver = """extern _Bool wire(void);
int main(void) {
    holdfast_expect("queued", !Send(0));
    holdfast_expect("delivered", Send(wire()));
    puts("sent");
    return 0;
}
"""
        harness.write_text(driver, encoding="utf-8")
        manifest = directory / "integration.toml"
        text = """schema = 1
[[case]]
name = "provider"
kind = "native"
source = "sender.hf"
harness = "harness.c"
providers = ["wire.c", { source = "clock.hf", adapter = "adapter.c" }]
expected_trace = ["queued", "delivered"]
expected_stdout = "sent\\n"
timeout_seconds = 3
"""
        manifest.write_text(text, encoding="utf-8")
        baseline = directory / "baseline.json"
        report = package_selection.run(ROOT, manifest, save_baseline=baseline)
        result, = cast("list[dict[str, object]]", report["cases"])
        c, hf = cast("list[dict[str, object]]", result["providers"])
        ensure("lowering_receipt" in hf and "adapter_sha256" in hf and c["translation_unit_sha256"] == c["source_sha256"],
               str(result))
        observations = cast("dict[str, object]", result["observations"])
        runs = cast("dict[str, dict[str, object]]", observations["optimizations"])
        ensure(all(v["observation_trace_sha256"] == json_digest(["queued", "delivered"])
                   for v in runs.values()), str(runs))

        def preview() -> dict[str, object]:
            report = package_selection.run(ROOT, manifest, affected=baseline, list_only=True)
            plan, = cast("list[dict[str, object]]", report["selection"])
            return plan

        ensure(preview()["rerun"] is False, "unchanged native case selected")
        for path in (adapter, clock, wire):
            raw = path.read_bytes()
            path.write_bytes(raw + b"\n")
            changed = preview()
            ensure(changed["rerun"] is True and "providers" in str(changed["reason"]), str(changed))
            path.write_bytes(raw)
        manifest.write_text(text.replace("sent", "received"), encoding="utf-8")
        with raises(ValueError) as wrong:
            package_selection.run(ROOT, manifest, affected=baseline)
        ensure("output at -O0" in str(wrong.exception), str(wrong.exception))
        manifest.write_text(text.replace('["queued", "delivered"]', '["delivered", "queued"]'), encoding="utf-8")
        with raises(ValueError) as reordered:
            package_selection.run(ROOT, manifest, affected=baseline)
        ensure("trace at -O0, event 1" in str(reordered.exception), str(reordered.exception))
        manifest.write_text(text, encoding="utf-8")
        with parser.cached_build(ROOT) as compiled:
            case, = package_cases._load_cases(package_cases._read_input(manifest))
            original = source.read_bytes()
            build = package_cases.CheckedCase.from_source(compiled, original)
            mutant = package_cases.CheckedCase.from_source(compiled, original.replace(b"=> ready", b"=> !ready"))
            with raises(package_cases.ObservationFailure) as caught:
                package_cases.run_native(case, mutant)
            ensure("failed observation: queued" in str(caught.exception), str(caught.exception))
            ensure(source.read_bytes() == original, "mutant touched source")
            unused = package_cases.CheckedCase.from_source(compiled, original.replace(b"=> ready", b"=> false"))
            with sync_lowering.mutation_build.set(True), raises(package_cases.ObservationFailure) as dropped:
                package_cases.run_native(case, unused)
            ensure("failed observation: delivered" in str(dropped.exception), str(dropped.exception))
            with raises(RuntimeError) as strict:
                package_cases.run_native(case, unused)
            ensure("compilation failed" in str(strict.exception), str(strict.exception))
            harness.write_text("int main(void) { return invalid; }\n", encoding="utf-8")
            with raises(RuntimeError) as broken:
                package_cases.run_native(case, build)
            ensure("compilation failed" in str(broken.exception), str(broken.exception))
            harness.write_text("int main(void) { for (;;) {} }\n", encoding="utf-8")
            with raises(subprocess.TimeoutExpired):
                package_cases.run_native(replace(case, timeout_seconds=1), build)


def _copy_service() -> None:
    report = package_cases.run_manifest(ROOT, MANIFEST)
    native, replay, refusal = cast("list[dict[str, object]]", report["cases"])
    ensure(native["endpoint"] == "native-c11-observation", f"unexpected native endpoint: {native}")
    observations = cast("dict[str, object]", native["observations"])
    runs = cast("dict[str, dict[str, object]]", observations["optimizations"])
    ensure(native["required_observations"] == COPY_OBSERVATIONS and set(runs) == {"-O0", "-O2"}
           and all(run.keys() == {"returncode", "stdout", "stdout_sha256", "observation_counts"}
                   and run["observation_counts"] == dict.fromkeys(COPY_OBSERVATIONS, 1) for run in runs.values()),
           f"unexpected copy-service observation receipt: {runs}")
    ensure(replay["endpoint"] == "emitted-gallina" and replay["kernel_assumptions"] == [],
           f"unexpected replay evidence: {replay}")
    ensure(replay["source_sha256"] == native["source_sha256"], "cases used different copy-service source")
    diagnostic = cast("dict[str, object]", refusal["diagnostic"])
    ensure(refusal["endpoint"] == "source-diagnostic"
           and diagnostic["kind"] == "type" and diagnostic["rule"] == "loan.span-argument-disjointness",
           f"wrong rejection: {refusal}")

    with TemporaryDirectory(prefix="holdfast-package-case-") as temporary:
        directory = Path(temporary)
        fixture = "copy_service_cases/overlapping.hf"
        (directory / fixture).parent.mkdir()
        shutil.copyfile(MANIFEST.parent / fixture, directory / fixture)
        path = directory / MANIFEST.name
        negative = MANIFEST.read_text(encoding="utf-8").split("[[case]]")[-1]
        path.write_text("schema = 1\n[[case]]\n" + negative.replace("column = 26", "column = 27"),
                        encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path)
        ensure("'column': 26" in str(error.exception), str(error.exception))
        path.write_text("schema = 1\n[[case]]\n" + negative.replace(
            "loan.span-argument-disjointness", "refinement.nonzero-divisor"), encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path)
        ensure("refinement.nonzero-divisor" in str(error.exception)
               and "loan.span-argument-disjointness" in str(error.exception), str(error.exception))
        legacy = negative.replace('rule = "loan.span-argument-disjointness"', 'message_contains = "disjoint"')
        path.write_text("schema = 1\n[[case]]\n" + legacy, encoding="utf-8")
        result = package_cases.run_manifest(ROOT, path)
        (legacy_case,) = cast("list[dict[str, object]]", result["cases"])
        ensure("rule" not in cast("dict[str, object]", legacy_case["diagnostic"]), str(legacy_case))
        path.write_text("schema = 1\n[[case]]\n" + legacy.replace('"disjoint"', '"uninitialized"'), encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path)
        ensure("containing 'uninitialized'" in str(error.exception), str(error.exception))
        anchored = negative.replace("line = 15, column = 26", 'at = "in src, ref dst", related = ["in src", "ref dst"]')
        raw = (directory / fixture).read_bytes()
        (directory / fixture).write_bytes(b"\n\n" + raw)
        path.write_text("schema = 1\n[[case]]\n" + anchored, encoding="utf-8")
        result = package_cases.run_manifest(ROOT, path)
        (case,) = cast("list[dict[str, object]]", result["cases"])
        ensure(cast("dict[str, object]", case["diagnostic"])["line"] == 17, str(case))
        for invalid in (anchored.replace("in src, ref dst", "dst"), anchored.replace('"ref dst"', '"in dst"'),
                        anchored.replace("in src, ref dst", "ref dst);")):
            path.write_text("schema = 1\n[[case]]\n" + invalid, encoding="utf-8")
            with raises(ValueError):
                package_cases.run_manifest(ROOT, path)


def _generation_contract() -> None:
    source = (MANIFEST.parent / "copy_service.hf").read_bytes()
    with parser.cached_build(ROOT) as compiled:
        for before, after, guarantee in (
            (b"ring.Generation = generation;\n    return true;", b"return false;", "InitGeneration_ensures"),
            (b"let raw = (produced.WrappingSub(consumed)) & 0xFFu32;",
             b"let raw = (produced.WrappingSub(consumed)) & 0x7Fu32;", "RingOccupancy_ensures"),
        ):
            ensure(source.count(before) == 1, f"missing generation control for {guarantee}")
            mutant = source.replace(before, after).split(b"public bool HasLiveRequestId", 1)[0]
            try:
                checked = elaborate.elaborate(mutant, parser.parse_source(compiled, mutant, surface=True))
            except HoldFastError as error:
                line = mutant.splitlines()[error.line - 1]
                ensure(error.kind == "type" and b"ensures result ==" in line,
                       f"unexpected refusal for {guarantee} at {error.line} {line!r}: {error.message}")
                continue
            pending = solver_ledger.ledger(checked.gallina)
            ensure(any(guarantee in entry.export for entry in pending), f"{guarantee} accepted a mutation: {pending}")


def _span_conflicts() -> None:
    original = (MANIFEST.parent / "copy_service_cases/overlapping.hf").read_bytes()
    nested = original.replace(b"let src = arena.Slice(0usize, 2usize);",
                              b"let outer = arena.Slice(1usize, 4usize); let src = outer.Slice(1usize, 2usize);")
    symbolic = original.replace(b"BadOverlap()", b"BadOverlap(usize offset)").replace(
        b"    ~> none\n{", b"    ~> none\n    requires offset <= 6usize\n{").replace(
        b"arena.Slice(1usize", b"arena.Slice(offset")
    with parser.cached_build(ROOT) as compiled:
        for raw, first, second, overlap in (
            (original, "[0..2)", "[1..3)", "[1..2)"),
            (nested, "[2..4)", "[1..3)", "[2..3)"),
            (symbolic, "[0..2)", "[unknown]", None),
        ):
            with raises(HoldFastError) as raised:
                elaborate.elaborate(raw, parser.parse_source(compiled, raw, surface=True))
            error = raised.exception
            line = raw[:raw.index(b"return StageCopyByte")].count(b"\n") + 1
            ensure([raw[a:b] for a, b in error.related_spans] == [b"in src", b"ref dst"]
                   and f"'in src' at {line}:26 uses arena{first}" in error.message
                   and f"'ref dst' at {line}:34 uses arena{second}" in error.message
                   and (f"overlapping bytes arena{overlap}" in error.message if overlap else
                        "overlapping bytes" not in error.message), error.message)
        for replacement in (b"2usize, 2usize", b"1usize, 0usize"):
            raw = original.replace(b"1usize, 2usize", replacement)
            elaborate.elaborate(raw, parser.parse_source(compiled, raw, surface=True))


def _rule_manifest() -> None:
    with TemporaryDirectory(prefix="holdfast-rule-case-") as temporary:
        directory = Path(temporary)
        path = directory / "cases.toml"
        path.write_text("""schema = 1
[[case]]
name = "unknown-rule"
kind = "reject"
source = "input.hf"
diagnostic = { kind = "type", line = 2, column = 1, rule = "refinement.unknown" }
""", encoding="utf-8")
        (directory / "input.hf").write_text("module M;\n", encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path, list_only=True)
        ensure("unknown diagnostic rule 'refinement.unknown'" in str(error.exception), str(error.exception))
        path.write_text(path.read_text(encoding="utf-8").replace('rule = "refinement.unknown"', 'clause = "a.b"'),
                        encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path, list_only=True)
        ensure("clause identifier" in str(error.exception), str(error.exception))


def _typed_rules() -> None:
    sources = {
        "nonzero-divisor": ("public definition Nat Divide(Nat a, Nat b) => a / b;", " / ",
                            "refinement.nonzero-divisor"),
        "subtraction-bound": ("public definition Nat Subtract(Nat a, Nat b) => a - b;", " - ",
                              "refinement.nat-subtraction-bound"),
    }
    with TemporaryDirectory(prefix="holdfast-typed-cases-") as temporary:
        directory = Path(temporary)
        manifest = directory / "cases.toml"
        entries = ["schema = 1\n"]
        for name, (body, operator, rule) in sources.items():
            (directory / f"{name}.hf").write_text(f"module M;\n{body}\n", encoding="utf-8")
            entries.append(f"""[[case]]
name = "{name}"
kind = "reject"
source = "{name}.hf"
diagnostic = {{ kind = "type", line = 2, column = {body.index(operator) + 2}, rule = "{rule}" }}
""")
        manifest.write_text("\n".join(entries), encoding="utf-8")
        result = package_cases.run_manifest(ROOT, manifest)
        observed = [cast("dict[str, object]", case["diagnostic"])["rule"]
                    for case in cast("list[dict[str, object]]", result["cases"])]
        ensure(observed == [item[2] for item in sources.values()], str(result))


def _locked_proofs() -> None:
    with TemporaryDirectory(prefix="holdfast-locked-package-case-") as temporary:
        directory = Path(temporary)
        workspace = directory / "workspace"
        shutil.copytree(ROOT / "examples/packages", workspace)
        lock = directory / "scale.lock"
        locked = packages.lock_package(ROOT, workspace, "scale", "v1", lock)
        manifest = directory / "holdfast-cases.toml"
        manifest.write_text("""schema = 1
[[case]]
name = "scale-proof"
kind = "replay"
workspace = "workspace"
lock = "scale.lock"
required_claims = ["Scale.Calibration.ScaleReadings"]
""", encoding="utf-8")
        result = package_cases.run_manifest(ROOT, manifest)
        (case,) = cast("list[dict[str, object]]", result["cases"])
        ensure(case["lock_sha256"] == locked["lock_sha256"], f"replay did not bind the lock: {case}")
        ensure(case["kernel_assumptions"] == [], f"unexpected assumptions: {case}")
        hashes = cast("dict[str, str]", case["gallina_sha256"])
        ensure(len(hashes) == 3, f"missing prelude, provider, or caller proof: {hashes}")
        ensure("Scale.Calibration.ScaleReadings" in cast("dict[str, str]", case["claim_sha256"]), str(case))


def _claim_identity() -> None:
    with TemporaryDirectory(prefix="holdfast-case-claims-") as temp:
        directory = Path(temp)
        manifest = directory / "arithmetic.toml"
        source = directory / "arithmetic.hf"
        shutil.copyfile(ROOT / "examples/arithmetic.hf", source)
        text = """schema = 1
[[case]]
name = "claims"
kind = "replay"
source = "arithmetic.hf"
required_claims = ["Arithmetic.RecoverOffset", "Arithmetic.Offset"]
"""
        manifest.write_text(text, encoding="utf-8")
        baseline = directory / "baseline.json"
        report = package_selection.run(ROOT, manifest, save_baseline=baseline)
        case, = cast("list[dict[str, object]]", report["cases"])
        digests = cast("dict[str, str]", case["claim_sha256"])
        ensure(set(digests) == {"Arithmetic.RecoverOffset", "Arithmetic.Offset"}, str(digests))
        pin = 'claim_sha256 = { "Arithmetic.Offset" = "' + digests["Arithmetic.Offset"] + '" }\n'
        manifest.write_text(text + pin, encoding="utf-8")
        selected = package_selection.run(ROOT, manifest, affected=baseline)
        ensure(len(cast("list[object]", selected["cases"])) == 1, str(selected))
        manifest.write_text(text.replace("RecoverOffset", "Missing"), encoding="utf-8")
        with raises(ValueError) as missing:
            package_cases.run_manifest(ROOT, manifest)
        ensure("Arithmetic.Missing" in str(missing.exception), str(missing.exception))
        manifest.write_text(text + pin, encoding="utf-8")
        source.write_text(source.read_text(encoding="utf-8").replace("ensures result <", "ensures result <="),
                          encoding="utf-8")
        with raises(ValueError) as changed:
            package_cases.run_manifest(ROOT, manifest)
        ensure("statement changed for Arithmetic.Offset" in str(changed.exception), str(changed.exception))


def _client_isolation() -> None:
    with TemporaryDirectory(prefix="holdfast-test-client-") as temporary:
        directory = Path(temporary)
        workspace = directory / "math-packages"
        for name in ("common", "sequences", "settings"):
            shutil.copytree(ROOT / "examples/math-packages" / name / "v1", workspace / name / "v1")
        production = directory / "sequences.lock"
        client = directory / "settings.lock.json"
        frozen = packages.lock_package(ROOT, workspace, "sequences", "v1", production)
        packages.lock_package(ROOT, workspace, "settings", "v1", client)
        manifest = directory / "lookup.cases.toml"
        text = (ROOT / "examples/lookup.cases.toml").read_text(encoding="utf-8")
        text += 'production_lock = "sequences.lock"\n'
        manifest.write_text(text, encoding="utf-8")
        shutil.copyfile(ROOT / "examples/lookup.c", directory / "lookup.c")
        baseline = directory / "passed.json"
        result = package_selection.run(ROOT, manifest, save_baseline=baseline)
        _, replay = cast("list[dict[str, object]]", result["cases"])
        ensure(replay["production_lock_sha256"] == frozen["lock_sha256"], str(replay))
        hashes = cast("dict[str, str]", replay["production_c_sha256"])
        ensure(set(hashes) == {"Sequences.Search", "PairedSort"}
               and replay["kernel_assumptions"] == [], str(replay))

        def run() -> None:
            package_cases.run_manifest(ROOT, manifest, names=("lookup-proof",))

        manifest.write_text(text.replace("sequences.lock", "settings.lock.json"), encoding="utf-8")
        preview = package_selection.run(ROOT, manifest, affected=baseline, list_only=True)
        _, plan = cast("list[dict[str, object]]", preview["selection"])
        ensure(plan["rerun"] is True and "production_lock" in str(plan["reason"]), str(plan))
        with raises(ValueError) as same:
            run()
        ensure("extend the production closure" in str(same.exception), str(same.exception))
        manifest.write_text(text, encoding="utf-8")
        lower = sync_lowering.lower_module
        seen: set[str] = set()

        def contaminate(source: bytes, parsed: object, *, checked: CheckedElaboration) -> sync_lowering.LoweredModule:
            output = lower(source, parsed, checked=checked)
            if output.module_name in seen:
                return replace(output, c_source=output.c_source + "int test_helper;\n")
            seen.add(output.module_name)
            return output

        with patch.object(sync_lowering, "lower_module", side_effect=contaminate), raises(ValueError) as changed:
            run()
        ensure("changed production lowering" in str(changed.exception), str(changed.exception))

        source = workspace / "settings/v1/Lookup.hf"
        valid = source.read_bytes()
        source.write_bytes(b"module Settings.Lookup; public definition Nat Unrelated() => 1;\n")
        packages.lock_package(ROOT, workspace, "settings", "v1", client)
        with raises(ValueError) as unused:
            run()
        ensure("no resolved reference" in str(unused.exception), str(unused.exception))
        source.write_bytes(valid.replace(b"requires keys.Disjoint(values)", b""))
        packages.lock_package(ROOT, workspace, "settings", "v1", client)
        with raises(ValueError) as invalid:
            run()
        ensure("Settings.Lookup" in str(invalid.exception), str(invalid.exception))


def _clause_identity() -> None:
    with TemporaryDirectory(prefix="holdfast-named-clause-") as temporary:
        directory = Path(temporary)
        manifest = directory / "cases.toml"
        call = "public definition Nat Call(Nat n) => Reserve(n, 0);"
        requirements = "    requires Space: used < capacity\n    requires Positive: capacity > 0"
        body = f"module M;\npublic definition Nat Reserve(Nat used, Nat capacity)\n{requirements}\n    => used;\n{call}\n"
        source = directory / "reserve.hf"
        source.write_text(body, encoding="utf-8")
        manifest.write_text(f"""schema = 1
[[case]]
name = "first-failing-clause"
kind = "reject"
source = "reserve.hf"
diagnostic = {{ kind = "type", line = 6, column = {call.index("Reserve") + 1}, rule = "contract.boolean-precondition", clause = "Space" }}
""", encoding="utf-8")
        package_cases.run_manifest(ROOT, manifest)
        source.write_text(body.replace("used < capacity", "used == used"), encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, manifest)
        ensure("'clause': 'Space'" in str(error.exception) and "'clause': 'Positive'" in str(error.exception),
               str(error.exception))


def _locked_rule() -> None:
    with TemporaryDirectory(prefix="holdfast-locked-rule-") as temporary:
        directory = Path(temporary)
        workspace = directory / "workspace"
        shutil.copytree(ROOT / "examples/packages", workspace)
        source = workspace / "scale/v1/Calibration.hf"
        call = "public definition Nat Call(Nat n) => Guarded(n);"
        source.write_text("""module Scale.Calibration;
public definition Nat Guarded(Nat n)
    requires n > 0
    => n;
""" + call + "\n", encoding="utf-8")
        lock = directory / "scale.lock"
        packages.lock_package(ROOT, workspace, "scale", "v1", lock)
        manifest = directory / "cases.toml"
        text = f"""schema = 1
[[case]]
name = "unproved-call-condition"
kind = "reject"
workspace = "workspace"
lock = "scale.lock"
diagnostic = {{ kind = "type", line = 5, column = {call.index("Guarded") + 1}, rule = "contract.boolean-precondition", module = "Scale.Calibration" }}
"""
        manifest.write_text(text, encoding="utf-8")
        result = package_cases.run_manifest(ROOT, manifest)
        (case,) = cast("list[dict[str, object]]", result["cases"])
        diagnostic = cast("dict[str, object]", case["diagnostic"])
        ensure(diagnostic["module"] == "Scale.Calibration" and diagnostic["rule"] == "contract.boolean-precondition",
               str(case))
        manifest.write_text(text.replace(f'line = 5, column = {call.index("Guarded") + 1}', 'at = "Guarded(n)"'),
                            encoding="utf-8")
        package_cases.run_manifest(ROOT, manifest)
        manifest.write_text(text.replace("Scale.Calibration", "Weights.Measure"), encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, manifest)
        ensure("Weights.Measure" in str(error.exception) and "Scale.Calibration" in str(error.exception),
               str(error.exception))
        provider = workspace / "weights/v1/Measure.hf"
        provider.write_text("module Weights.Measure;\npublic definition Nat Guarded(Nat n) requires Positive: n > 0 => n;\n",
                            encoding="utf-8")
        caller = call.replace("Guarded(n)", "Measure.Guarded(n)")
        source.write_text(f"module Scale.Calibration;\nimport Weights.Measure;\n{caller}\n", encoding="utf-8")
        packages.lock_package(ROOT, workspace, "scale", "v1", lock)
        imported = text.replace("line = 5", 'line = 3, clause = "Positive"')
        manifest.write_text(imported, encoding="utf-8")
        package_cases.run_manifest(ROOT, manifest)
        manifest.write_text(imported.replace("Positive", "Space"), encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, manifest)
        ensure("'clause': 'Positive'" in str(error.exception), str(error.exception))


def cases() -> list[Case]:
    return [
        Case("package case selection from an authored manifest", _selection),
        Case("native observation declarations checked before execution", _observation_manifest),
        Case("package checks refuse malformed providers, claims and locations", _typed_inputs),
        Case("each optimization must independently exercise the same checks", _optimization_coverage),
        Case("unknown package diagnostic rule refused during manifest validation", _rule_manifest),
        Case("copy-service manifest runs, cold-replays, and matches the exact rejection", _copy_service,
             lane="toolchain"),
        Case("mathematical arithmetic rejection cases bind the checker rule", _typed_rules, lane="toolchain"),
        Case("named clauses distinguish failures at a single call", _clause_identity, lane="toolchain"),
        Case("span loan diagnostics retain both arguments and exact overlap", _span_conflicts, lane="toolchain"),
        Case("generation guarantees detect permanent refusal and a narrower mask", _generation_contract, lane="toolchain"),
        Case("package replay case verifies the entire locked proof closure", _locked_proofs, lane="toolchain"),
        Case("package replay binds named public guarantees to checked statements", _claim_identity, lane="toolchain"),
        Case("integration links two providers and distinguishes oracle failures from build errors", _integration,
             lane="toolchain"),
        Case("an importing client preserves resolution, proofs and emitted C", _client_isolation, lane="toolchain"),
        Case("locked package rejection case binds the module and checker rule", _locked_rule, lane="toolchain"),
    ]
