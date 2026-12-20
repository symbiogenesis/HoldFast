# SPDX-License-Identifier: Apache-2.0
"""Offline mapping, locked provenance and checked imports."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import assurance_presets, content_mapping, packages, scip
from toolchain.hashing import sha256_bytes

ROOT = TOOLS.parent
INPUT = b'{ "\\u0053ize": 64, "Ready": true, "Other": 64 }\n'
MANIFEST = b"""name = "data"
revision = "v1"
edition = "math-2"
target = "rocq-gallina"
inputs = ["facts.json"]
modules = {}
dependencies = {}
[mappings]
"Data.Config" = {input = "facts.json", decoder = "scalar-json-v1"}
"""


def _workspace(workspace: Path) -> Path:
    data = workspace / "data" / "v1"
    data.mkdir(parents=True)
    (data / packages.MANIFEST).write_bytes(MANIFEST)
    (data / "facts.json").write_bytes(INPUT)
    client = workspace / "client" / "v1"
    client.mkdir(parents=True)
    (client / packages.MANIFEST).write_bytes(b"""name = "client"
revision = "v1"
edition = "math-2"
target = "rocq-gallina"
inputs = []
modules = {"Use.Config" = "Client.hf"}
dependencies = {data = "v1"}
""")
    (client / "Client.hf").write_bytes(b"""module Use.Config;

import Data.Config;

/// The retained configuration describes this client.
public lemma Configuration()
    ensures Config.Size() == 64
    ensures Config.Ready()
proof
{
    assert Config.Size() == 64;
    assert Config.Ready();
}
""")
    return data


def _replay() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory) / "original"
        _workspace(workspace)
        initial = packages.resolve(workspace, "client", "v1", {})
        mapped = initial.mappings["Data.Config"]
        ensure(mapped.raw == INPUT and b"public definition Nat Size() => 64;" in mapped.source
               and b"public definition bool Ready() => true;" in mapped.source,
               "mapping lost the declared scalar types")
        ensure(mapped.origins["Size"][0] == INPUT.index(b"64") and mapped.origins["Other"][0] == INPUT.rindex(b"64"),
               "equal values lost their distinct origins")
        ensure(initial.scopes["Use.Config"].modules == {"Use.Config", "Data.Config"}
               and initial.scopes["Data.Config"].modules == {"Data.Config"}, "mapping escaped its direct scope")
        lock = json.loads(packages._encode(initial.lock))
        receipt = lock["packages"]["data"]["mappings"]["Data.Config"]
        ensure(receipt["source_sha256"] == sha256_bytes(mapped.source), "unbound generated source")
        relocated = workspace.rename(Path(directory) / "offline")
        replay = packages.resolve(relocated, "client", "v1", {}, locked=lock)
        ensure(replay.sources == initial.sources and replay.lock == initial.lock, "offline replay changed the build")
        for key, bad in (("decoder", "future"), ("origins", {"Size": [1, 5]}), ("source_sha256", "0" * 64)):
            with patch.dict(receipt, {key: bad}), raises(ValueError, msg=f"accepted forged {key}"):
                packages.resolve(relocated, "client", "v1", {}, locked=lock)
        path = relocated / "data" / "v1" / "facts.json"
        path.write_bytes(INPUT.replace(b"64", b"65", 1))
        with patch.object(packages, "map_input", side_effect=AssertionError("decoded before checking digest")), \
                raises(ValueError, msg="accepted changed mapped input"):
            packages.resolve(relocated, "client", "v1", {}, locked=lock)
        updated = packages.resolve(relocated, "client", "v1", {})
        ensure(updated.scopes["Use.Config"].instance != initial.scopes["Use.Config"].instance,
               "dependent identity survived a changed mapped input")
        path.unlink()
        with raises(ValueError, msg="accepted removed mapped input"):
            packages.resolve(relocated, "client", "v1", {}, locked=lock)


def _refusals() -> None:
    for raw in (b"{}", b'{"Size":-1}', b'{"Size":1.5}', b'{"Size":NaN}', b'{"Size":"64"}',
                b'{"Size":4294967296}', b'{"Size":64,"\\u0053ize":65}', b'{"Size();":64}',
                b'{"Size":false} []', b'{"Size":"\\ud800"}', b'{"Size":\xff}',
                b"[" * 25 + b"]" * 25, b" " * 65536 + INPUT,
                json.dumps({f"K{i}": i for i in range(129)}).encode()):
        with raises(ValueError, msg=f"accepted malformed or excessive JSON: {raw[:20]!r}"):
            content_mapping.map_input("Data.Config", "scalar-json-v1", Path("example.json"), raw)
    with TemporaryDirectory() as directory:
        workspace = Path(directory)
        data = _workspace(workspace)
        (data / "other.json").write_bytes(INPUT)
        for request in (MANIFEST.replace(b'input = "facts', b'input = "other'),
                        MANIFEST.replace(b"scalar-json-v1", b"shell"),
                        MANIFEST.replace(b"scalar-json-v1", b"scalar-json-v2"),
                        MANIFEST.replace(b"input =", b'program = "tool", input ='),
                        MANIFEST.replace(b"Data.Config", b"HoldFast.Numerics"),
                        MANIFEST.replace(b"Data.Config", b"Use.Config"),
                        MANIFEST.replace(b"facts.json", b"../facts.json"),
                        MANIFEST.replace(b"modules = {}", b'modules = {"Data.Config" = "Config.hf"}'),
                        MANIFEST + b'"Data.More" = {input = "facts.json", decoder = "scalar-json-v1"}\n'):
            (data / packages.MANIFEST).write_bytes(request)
            with raises(ValueError, msg="accepted invalid module, decoder or undeclared input"):
                packages.resolve(workspace, "client", "v1", {})


def _checked() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory)
        data = _workspace(workspace)
        lock = workspace / "config.lock"
        bundle = workspace / "out.json"
        packages.lock_package(ROOT, workspace, "client", "v1", lock)
        result = packages.build_package(ROOT, workspace, lock, bundle, linked_proofs=True)
        ensure(result["build_order"] == ["Data.Config", "Use.Config"], "missing virtual dependency")
        policy = assurance_presets.parse_policy({"preset": "safe"})
        report = assurance_presets.evaluate_package_assurance(ROOT, workspace, lock, policy, replay=True)
        ensure(report.status == "accepted" and report.coverage["kernel_checked"] is True
               and not report.coverage["assumptions"], f"mapped import proof failed: {report.violations}")
        index = workspace / "index"
        scip.export(ROOT, workspace, lock, index)
        ensure((index / "__generated__" / "Data.Config.hf").is_file(), "index lost generated definitions")
        before = bundle.read_bytes()
        (data / "facts.json").write_bytes(INPUT.replace(b"64", b"65"))
        with raises(ValueError, msg="published a stale package"):
            packages.build_package(ROOT, workspace, lock, bundle)
        ensure(bundle.read_bytes() == before, "failed build modified the last good bundle")


def cases() -> list[Case]:
    return [
        Case("offline replay, origin integrity and dependent invalidation", _replay),
        Case("bounded scalar mapping and closed decoder selection", _refusals),
        Case("kernel replay and indexed definitions from a mapped dependency", _checked, lane="toolchain"),
    ]
