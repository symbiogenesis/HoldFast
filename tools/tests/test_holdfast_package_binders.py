# SPDX-License-Identifier: Apache-2.0
"""Kernel consumers of resolved modules and locked mathematical packages."""

import json
import re
import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_elaborate import (
    _binary,
    _boolean,
    _call,
    _Fixture,
    _import_decl,
    _member,
    _natural,
    _type,
    _variable,
)
from tests.test_holdfast_packages import _write
from toolchain import mathematical_authoring, packages, parser, proofenv, rocq_cache
from toolchain.elaborate import elaborate_package
from toolchain.elaborate_types import PROOF_PRELUDE, PackageScope

INDEPENDENT_CASES = True


def _exercise(compiled: parser.Build | None = None) -> str:
    left, right, other, client = (_Fixture(name) for name in ("Left", "Right", "Other", "Client"))
    left.definition("EchoNat", _type("Nat"), (("x", _type("Nat")),), _variable("x"))
    right.definition("EchoBool", _type("bool"), (("x", _type("bool")),), _variable("x"))
    other.definition("Unused", _type("Nat"), (("n", _type("Nat")),), _variable("n"))
    _import_decl(client, "Left")
    _import_decl(client, "Right")
    client.definition("Check", _type("bool"), (),
                      _binary("&&", _binary("==", _call(_member(_variable("Left"), "EchoNat"), _natural(7)), _natural(7)),
                              _call(_member(_variable("Right"), "EchoBool"), _boolean(True))))
    scopes = {"Left": PackageScope("1" * 64, frozenset({"Left"})),
              "Right": PackageScope("2" * 64, frozenset({"Right"})),
              "Other": PackageScope("3" * 64, frozenset({"Other"})),
              "Client": PackageScope("4" * 64, frozenset({"Left", "Right", "Client"}))}
    inputs = {}
    for name, fixture in zip(scopes, (left, right, other, client), strict=True):
        source, tree = fixture.response()
        inputs[name] = (source, parser.parse_source(compiled, source, surface=True) if compiled else tree)

    def build(names: tuple[str, ...]) -> dict[str, str]:
        output = elaborate_package([inputs[name] for name in names], scopes={name: scopes[name] for name in names})
        return {name: result.gallina for name, result in output.items()}

    expected = build(("Left", "Right", "Client"))
    extra = build(("Other", "Right", "Left", "Client"))
    ensure(all(expected[name] == extra[name] for name in expected),
           "rebuilding alongside a disjoint sibling changed a module's Gallina bytes")
    for name in ("Left", "Right"):
        ensure(expected[name] == build((name,))[name], "standalone and linked dependency output differ")
    binders = re.findall(r"^Definition \w+_Echo(?:Nat|Bool) : \(forall \((holdfast_v\d+) :", expected["Client"], re.MULTILINE)
    ensure(len(binders) == len(set(binders)) == 2, "different providers shared a binder identity")
    return expected["Client"]


def _in_memory() -> None:
    _exercise()


def _kernel_consumer(gallina: str, name: str, expected: str, *, batch: rocq_cache.BatchChecker | None = None) -> None:
    [module] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
    [operation] = re.findall(rf"^Definition (\w+_{name}) :", gallina, re.MULTILINE)
    compiler = [*proofenv.rocq_command(), "-q"]
    if batch is not None:
        directory = batch.work_dir
        stem = batch.unique_stem("Consumer")
        unit_text, used_prelude = rocq_cache.use_cached_prelude(
            gallina + f"Example read_inputs : {module}.{operation} tt = {expected} := eq_refl.\n",
            directory,
            compiler=compiler,
        )
        (directory / f"{stem}.v").write_text(unit_text, encoding="utf-8")
        result = subprocess.run([*compiler, f"{stem}.v"], cwd=directory, capture_output=True, timeout=180, check=False)
        ensure(result.returncode == 0, f"kernel replay failed: {(result.stdout + result.stderr)[-3000:]!r}")
        if used_prelude:
            batch.register("HoldFastPrelude")
        batch.register(stem)
        return
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        unit_text, used_prelude = rocq_cache.use_cached_prelude(
            gallina + f"Example read_inputs : {module}.{operation} tt = {expected} := eq_refl.\n",
            directory,
            compiler=compiler,
        )
        (directory / "Consumer.v").write_text(unit_text, encoding="utf-8")
        result = subprocess.run([*compiler, "Consumer.v"], cwd=directory, capture_output=True, timeout=180, check=False)
        ensure(result.returncode == 0, f"kernel replay failed: {(result.stdout + result.stderr)[-3000:]!r}")
        rocq_cache.check_kernel(directory, ["HoldFastPrelude", "Consumer"] if used_prelude else ["Consumer"])


def _native_replay() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = _exercise(compiled)
    _kernel_consumer(gallina, "Check", "true")


def _locked_static_text() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        table = _write(workspace, "tables", "v1", {}, "Tables")
        client = _write(workspace, "consumer", "v1", {"tables": "v1"}, "Consumer")
        provider = table / "module.hf"
        provider.write_text('module Tables; public const Vec<Nat,2> Tag = "é";\n', encoding="utf-8")
        consumer_hf = client / "module.hf"
        consumer_hf.write_text(
            "module Consumer;\n\nimport Tables;\n\npublic definition Nat ReadByte() => Tables.Tag[1];\n",
            encoding="utf-8",
        )
        with parser.cached_build(TOOLS.parent) as compiled:
            consumer_hf.write_bytes(mathematical_authoring.format_syntax(compiled, consumer_hf.read_bytes()))
        lock, output = workspace / "lock.json", workspace / "bundle.json"

        def build() -> bytes:
            packages.build_package(TOOLS.parent, workspace, lock, output)
            return output.read_bytes()

        packages.lock_package(TOOLS.parent, workspace, "consumer", "v1", lock)
        batch = rocq_cache.BatchChecker(prefix="holdfast-package-binders-")
        try:
            initial = build()
            _kernel_consumer(json.loads(initial)["modules"]["Consumer"], "ReadByte", "169", batch=batch)
            ensure(build() == initial, "same locked static table produced different output")
            provider.write_text('module Tables; public const Vec<Nat,2> Tag = "Å";\n', encoding="utf-8")
            with raises(ValueError) as stale:
                build()
            ensure("stale package lock" in str(stale.exception), "provider edit missed the package freshness check")
            ensure(output.read_bytes() == initial, "a changed static dependency replaced the old bundle")
            packages.lock_package(TOOLS.parent, workspace, "consumer", "v1", lock)
            updated = build()
            _kernel_consumer(json.loads(updated)["modules"]["Consumer"], "ReadByte", "133", batch=batch)
            batch.verify_all()
        finally:
            batch.close()
        manifest = client / packages.MANIFEST
        manifest.write_text(manifest.read_text(encoding="utf-8").replace("rocq-gallina", "host-native"),
                            encoding="utf-8")
        with raises(ValueError) as changed:
            build()
        ensure("stale package lock" in str(changed.exception), "edited target reused the original lock")
        with raises(ValueError) as unsupported:
            packages.lock_package(TOOLS.parent, workspace, "consumer", "v1", lock)
        ensure("edition or target" in str(unsupported.exception), "host target passed manifest validation")
        ensure(output.read_bytes() == updated, "a refused target replaced the last built bundle")


def _locked_inferred_contract() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        provider = _write(workspace, "readings", "v1", {}, "Readings")
        client = _write(workspace, "consumer", "v1", {"readings": "v1"}, "Consumer")
        (provider / "module.hf").write_text("""module Readings;
public Result<Nat, bool> Read(Nat n) ensures result == Ok(n) => Ok(n);
public bool SetPair(ref bool first, ref bool second, bool value)
    ~> writes(first, second)
    ensures first == value
    ensures second == value
{
    first = value;
    second = value;
    return true;
}
""", encoding="utf-8")
        consumer_hf = client / "module.hf"
        consumer_hf.write_text("""module Consumer;

import Readings;

public definition Result<bool, Nat> Marker() => Ok(true);

public lemma Observed()
    ensures Readings.Read(7) == Ok(7)
    proof
    {
        assert Readings.Read(7) == Ok(7);
    }

public definition bool UsedMarker() => Marker() is Ok(_);

public bool SetBoth(ref bool first, ref bool second, bool value)
    ~> writes(first, second)
    ensures first == value
    ensures second == value
{
    return Readings.SetPair(ref first, ref second, value);
}
""", encoding="utf-8")
        with parser.cached_build(TOOLS.parent) as compiled:
            table = provider / "module.hf"
            table.write_bytes(mathematical_authoring.format_syntax(compiled, table.read_bytes()))
            consumer_hf.write_bytes(mathematical_authoring.format_syntax(compiled, consumer_hf.read_bytes()))
        lock, output = workspace / "lock.json", workspace / "bundle.json"
        packages.lock_package(TOOLS.parent, workspace, "consumer", "v1", lock)
        packages.build_package(TOOLS.parent, workspace, lock, output)
        standalone = json.loads(output.read_bytes())
        _kernel_consumer(standalone["modules"]["Consumer"], "UsedMarker", "true")
        packages.build_package(TOOLS.parent, workspace, lock, output, linked_proofs=True)
        linked = json.loads(output.read_bytes())
        provider_file = linked["modules"]["Readings"]["file"]
        client_file = linked["modules"]["Consumer"]["file"]
        files = linked["files"]
        ensure(linked["schema"] == 2 and linked["lock_sha256"] == standalone["lock_sha256"]
               and linked["file_order"] == [f"{PROOF_PRELUDE}.v", provider_file, client_file],
               "linked bundle changed its locked closure or build order")
        [operation] = re.findall(r"^Definition (\w+_Read) :", files[provider_file], re.MULTILINE)
        ensure(f"Opaque {operation}." in files[client_file]
               and f"Definition {operation} " not in files[client_file],
               "linked importer lost provider opacity or copied its body")
        for owner, unit in (("SetPair", provider_file), ("SetBoth", client_file)):
            for index, field in enumerate(("first", "second")):
                [signature] = re.findall(rf"^Definition \w+_{owner}_ensures_{index} : (.*) :=", files[unit], re.MULTILINE)
                ensure(signature.count("_post_") == 1 and f"_{owner}_post_{field} " in signature,
                       f"{owner} lost the distinct post-state for {field}: {signature}")
        units = [(name, files[name].encode("utf-8")) for name in linked["file_order"]]
        ensure(sum(len(source) for _, source in units) < sum(len(source) for source in standalone["modules"].values()),
               "the linked proof graph duplicated standalone support")
        proof_dir = workspace / "proofs"
        proof_dir.mkdir()
        rocq_cache.materialize_units(proof_dir, units, use_default_cache=False)
        rocq_cache.check_kernel(proof_dir, [Path(filename).stem for filename, _ in units])


def cases() -> list[Case]:
    return [Case("module-local deterministic locked binder identities", _in_memory),
            Case("kernel composes stable locked providers with different binder types", _native_replay,
                 slow=True, lane="toolchain"),
            Case("locked public contracts retain provider-inferred result constructors", _locked_inferred_contract,
                 lane="toolchain"),
            Case("locked static text survives replay and refuses stale dependency and target", _locked_static_text,
                 slow=True, lane="toolchain")]
