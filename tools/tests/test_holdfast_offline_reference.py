# SPDX-License-Identifier: Apache-2.0
"""Read the published library without compiler state and challenge the documentation checks."""

import json
import re
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import offline_reference as reference
from toolchain import package_cases, packages
from toolchain.ast import HoldFastError
from toolchain.hashing import file_sha256

ROOT = TOOLS.parent


def _reference() -> None:
    with TemporaryDirectory() as directory:
        bundle = Path(directory)
        workspace = bundle / reference.WORKSPACE
        shutil.copytree(ROOT / reference.WORKSPACE, workspace)
        lock = bundle / reference.LOCK
        catalog = workspace / "guide/v1/catalog.toml"
        original = catalog.read_bytes()
        provider = workspace / "sequences/v1/Order.hf"
        provider.write_bytes(provider.read_bytes().replace(
            b"Slice a sequence", b"<script>bad()</script> Slice a sequence",
        ))
        reference.publish(ROOT, bundle, replay_rocq=False)
        page = (bundle / reference.PAGE).read_text(encoding="utf-8")
        ids = re.findall(r'<article id="([^"]+)">', page)
        ensure(len(ids) == len(set(ids)) and {"Math.Common.Length", "Client.Slices.SliceIndex",
               "Sequences.Order.SliceIndex", "Guide.Buffer.Fill", "Settings.Lookup.Locate"} <= set(ids),
               "missing or ambiguous offline entries")
        ensure("PairedSort.SwapPairs" not in ids and "Math.Common.Cancel" not in ids, "private declarations indexed")
        move = page.partition('<article id="Collections.Bytes.MoveFifo">')[2].partition("</article>")[0]
        ensure("src.Disjoint(dst)" in move and 'href="#Collections.Bytes.Dequeue"' in move
               and "Collections.Bytes.CopyFifoRun" not in ids, "incorrect FIFO relocation contract or links")
        ensure(set(re.findall(r'href="#([^"]+)"', page)) == set(ids), "a link or index entry is missing")
        reverse = page.partition('<article id="Math.Selection.ReversePair">')[2].partition("</article>")[0]
        ensure(all(f'href="#{name}"' in reverse for name in (
            "Math.Selection.Gather", "Math.Selection.ReverseTwice", "Math.Wire.TranscodeInto",
        )), "byte reversal lost its selection, round-trip proof or wire example")
        ensure('href="http' not in page and "<script>bad()" not in page and "&lt;script&gt;bad()" in page,
               "attached documentation must remain local plain text")
        ensure(file_sha256(lock) in page and "kernel replay skipped" in page
               and "Checked refusal" in page and "return Search.LowerBound" in page,
               "example verdicts or input identity lost")
        ensure("import Sequences.Search;" in page and "public usize LowerBound(in Span&lt;byte&gt;" in page,
               "wrong import or signature")
        api = json.loads((bundle / reference.SIGNATURES).read_bytes())["locks"][reference.LOCK]
        names = {f"{module}.{name}" for module, item in api["modules"].items() for name in item["declarations"]}
        ensure(names == set(ids) and api["lock_sha256"] == file_sha256(lock),
               "offline signatures and reference entries disagree")
        example = json.loads((bundle / reference.UPGRADE / "api-diff.json").read_bytes())
        ensure(example["endpoint"] == "diagnostic-only" and not example["kernel_replayed"]
               and "Kernel replay was skipped" in (bundle / reference.UPGRADE / "UPGRADE.md").read_text(encoding="utf-8"),
               "diagnostic upgrade claimed kernel evidence")
        catalog.write_bytes(original + b"\n")
        with raises(ValueError) as stale:
            reference.render(ROOT, bundle, replay_rocq=False)
        ensure("stale package lock" in str(stale.exception), str(stale.exception))
        for old, new, message in (
            (b'"Length", "IntersectsAt"', b'"IntersectsAt"', "export mismatch"),
            (b'["Math.Common.InRange"]', b'["Math.Common.Gone"]', "stale laws link"),
            (b'["Math.Common.InRange"]', b'["Math.Common.Min"]', "stale laws link"),
            (b'kind = "type"', b'kind = "name"', "wrong example refusal"),
        ):
            ensure(original.count(old) == 1, f"ambiguous catalog mutation {old!r}")
            catalog.write_bytes(original.replace(old, new))
            packages.lock_package(ROOT, workspace, "guide", "v1", lock)
            with raises(ValueError) as refusal:
                reference.render(ROOT, bundle, replay_rocq=False)
            ensure(message in str(refusal.exception), str(refusal.exception))


def _starter() -> None:
    with TemporaryDirectory() as directory:
        base = Path(directory)
        workspace = base / "math-packages"
        for name in ("common", "sequences", "settings"):
            shutil.copytree(ROOT / reference.WORKSPACE / name, workspace / name)
        for file in ("lookup.c", "lookup.cases.toml"):
            shutil.copyfile(ROOT / "examples" / file, base / file)
        lock = base / Path(reference.STARTER_LOCK).name
        manifest = base / "lookup.cases.toml"
        packages.lock_package(ROOT, workspace, "settings", "v1", lock)
        report = package_cases.run_manifest(ROOT, manifest)
        native, proof = cast("list[dict[str, object]]", report["cases"])
        ensure(native["endpoint"] == "native-c11-observation"
               and "First 8 at index 1" in str(native["observations"]), "wrong native lookup")
        ensure(proof["endpoint"] == "source-verified" and not proof["kernel_assumptions"]
               and proof["lock_sha256"] == file_sha256(lock), "lookup proof lost its lock or gained assumptions")
        provider = workspace / "sequences/v1/Search.hf"
        original = provider.read_bytes()
        provider.write_bytes(original.replace(b"LowerBound", b"NewCut"))
        with raises(ValueError) as stale:
            package_cases.run_manifest(ROOT, manifest, names=("lookup-proof",))
        ensure("stale package lock" in str(stale.exception), str(stale.exception))
        edited = base / "edited.lock.json"
        packages.lock_package(ROOT, workspace, "settings", "v1", edited)
        with raises(HoldFastError) as broken:
            packages.checked_modules(ROOT, workspace, edited, linked_proofs=True)
        error = broken.exception
        caller = (workspace / "settings/v1/Lookup.hf").read_text(encoding="utf-8").splitlines()
        ensure(error.kind == "name" and "Settings.Lookup" in error.message and "Search.LowerBound" in error.message
               and caller[error.line - 1][error.column - 1:].startswith("LowerBound"),
               str(broken.exception))
        with TemporaryDirectory() as recovered:
            fresh = Path(recovered) / "lesson"
            shutil.copytree(base, fresh)
            (fresh / provider.relative_to(base)).write_bytes(original)
            rerun = package_cases.run_manifest(ROOT, fresh / manifest.name)
            test, replay = cast("list[dict[str, object]]", rerun["cases"])
            ensure(proof == replay and test["source_sha256"] == native["source_sha256"]
                   and test["observations"] == native["observations"], "recovered example differs")


def cases() -> list[Case]:
    return [
        Case("offline locked library reference and stale catalog controls", _reference, lane="toolchain"),
        Case("lookup exercise in a clean directory and a breaking provider change", _starter, lane="toolchain"),
    ]
