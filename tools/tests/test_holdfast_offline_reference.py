# SPDX-License-Identifier: Apache-2.0
"""Read the published library without compiler state and challenge the documentation checks."""

import json
import re
import shutil
import subprocess
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import offline_reference as reference
from toolchain import package_cases, packages
from toolchain.ast import HoldFastError
from toolchain.cli import holdfast_parser
from toolchain.hashing import file_sha256

ROOT = TOOLS.parent


def _search(bundle: Path, page: str, ids: list[str]) -> None:
    lock = bundle / reference.LOCK
    index = bundle / reference.INDEX
    engine = bundle / reference.SEARCH
    data = json.loads(index.read_bytes())
    ensure(data["lock_sha256"] == file_sha256(lock) and data["kernel_replayed"] is False
           and [row["id"] for row in data["declarations"]] == ids, "search inventory lost identity")
    ensure(engine.read_text(encoding="utf-8") in page and
           index.read_text(encoding="ascii").replace("<", r"\u003c") in page, "browser and CLI indexes differ")
    lower = next(row for row in data["declarations"] if row["id"] == "Sequences.Search.LowerBound")
    provider = bundle / reference.WORKSPACE / lower["path"]
    ensure(lower["instance"] == json.loads(lock.read_bytes())["packages"]["sequences"]["instance"]
           and lower["source_sha256"] == file_sha256(provider)
           and provider.read_bytes()[slice(*lower["span"])].startswith(b"public usize LowerBound("),
           "wrong provider or declaration location")
    ensure(lower["effects"] == ["reads(keys)"] and lower["contracts"]["requires"][0] == "keys.CanRead"
           and lower["contracts"]["ensures"][0] == "result <= keys.Length"
           and lower["parameters"][0] == {"type": "Span<byte>", "modes": ["in"], "spelling": "in Span<byte>"},
           f"missing structured signature or contract: {lower}")
    node = shutil.which("node")
    topics = ["contracts", "errors", "ownership", "proofs", "traps"]
    ensure(sorted(data["guides"]) == topics, "missing offline guide")
    for item in data["guides"].values():
        row = next(row for row in data["declarations"] if row["id"] == item["example"])
        source = (bundle / reference.WORKSPACE / row["path"]).read_bytes()[slice(*row["span"])]
        ensure(item["source"] == source.decode() and item["title"] in page,
               "guide detached from the checked example or missing from the page")
    if node is None:
        return

    def guide(*args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([node, str(engine), "--guide", *args], capture_output=True,
                              encoding="utf-8", timeout=10, check=False)

    ensure([line.split()[0] for line in guide().stdout.splitlines()] == topics, "missing topic list")
    for topic in topics:
        answer = guide(topic)
        item = data["guides"][topic]
        ensure(answer.returncode == 0 and len(answer.stdout.splitlines()) <= 24
               and all(value in answer.stdout for value in item.values())
               and "kernel replay skipped" in answer.stdout, "guide omitted source, lesson or scope")
    ensure(guide("constructor").returncode != 0, "unexpected guide accepted")

    def query(value: str, *, error: str | None = None) -> list[str]:
        result = subprocess.run([node, str(engine), value], capture_output=True, encoding="utf-8", timeout=10, check=False)
        if error is not None:
            ensure(result.returncode != 0 and not result.stdout and error in result.stderr, str(result))
            return []
        ensure(result.returncode == 0 and not result.stderr, str(result))
        report = json.loads(result.stdout)
        ensure(report["lock_sha256"] == file_sha256(lock) and report["kernel_replayed"] is False,
               "detached search result or diagnostic overclaim")
        return [row["id"] for row in report["matches"]]

    lookup = 'module:Sequences.Search sig:"(in Span<byte>, byte) -> usize" effect:reads'
    ordered = lookup + " requires:forall"
    both = ["Sequences.Search.BinarySearch", "Sequences.Search.LowerBound"]
    ensure(query(ordered) == both and query(lookup) == [both[0], "Sequences.Search.Find", both[1]],
           "sortedness must distinguish linear search from the two binary searches")
    ensure(query(ordered + ' ensures:"result<=keys.Length"') == both[1:]
           and query(ordered + " ensures:LowerBound") == both[:1], "postconditions mixed or matched a body")
    ensure(query("package:sequences@v1 mode:in type:Span<byte> returns:usize effect:reads(keys) requires:forall")
           == both, "wrong library filter")
    for wrong in ("package:sequences@v2", "mode:ref", "effect:writes", "effect:read", "type:u8",
                  "ensures:CanRead", "requires:result", "requires:for", "kind:lemma"):
        ensure(not query(ordered + " " + wrong), f"incorrect {wrong} match")
    ensure(not query(lookup.replace("in Span", "ref Span")), "wrong loan mode in signature")
    generic = 'sig:"(Option<?x>,Fn(?x)->?y)->Option<?y>"'
    ensure(query(generic) == ["Math.Values.MapOption"] and not query(generic.replace("?y", "?x")),
           "inconsistent generic variable matching")
    ensure(query('sig:"(Option<Result<?v,?e>>)->Result<Option<?v>,?e>"') == ["Math.Values.Transpose"],
           "nested optional results lost their generic signature")
    ensure(query('sig:"(Nat,NonZero)->Nat"') == ["Math.Bounds.DivCeil", "Math.Bounds.Divide"],
           "checked division signatures missing from the library")
    ensure(query('sig:"(Nat,NonZero)->(Nat,Nat)"') == ["Math.Bounds.DivRem"],
           "missing checked quotient and remainder pair")
    ensure(query("sliceindex") == ["Client.Slices.SliceIndex", "Sequences.Order.SliceIndex"],
           "text search collapsed qualified declarations")
    query('sig:"(byte', error="matching double quotes")
    query("misspelled:reads", error="Unknown search field")
    for path, message in ((lock, "lock has changed"), (index, "index differs")):
        original = path.read_bytes()
        path.write_bytes(original + b"\n")
        query(lookup, error=message)
        ensure(guide("contracts").returncode != 0, "stale guide accepted")
        path.write_bytes(original)


def _build() -> None:
    with TemporaryDirectory() as directory:
        parent = Path(directory)
        output = parent / "guide"
        with redirect_stdout(report := StringIO()):
            ensure(holdfast_parser.main(["build-reference", str(output)]) == 0, "reference build failed")
        result = json.loads(report.getvalue())
        ensure(result["kernel_replayed"] is False and result["endpoint"] == "diagnostic-only"
               and Path(result["page"]) == output / reference.PAGE
               and Path(result["search"]) == output / reference.SEARCH, "incorrect publication report")
        for path in (*reference.FILES, "examples/lookup.md", "examples/lookup.c", "examples/lookup.cases.toml"):
            ensure((output / path).is_file(), f"missing reference file: {path}")
        ensure(not (output / reference.WORKSPACE / "bindings").exists(), "copied unrelated package")
        page = (output / reference.PAGE).read_text(encoding="utf-8")
        _search(output, page, re.findall(r'<article id="([^"]+)">', page))
        with raises(ValueError):
            reference.build(ROOT, output, replay_rocq=False)
        alias = parent / "alias"
        alias.symlink_to(output, target_is_directory=True)
        with raises(ValueError):
            reference.build(ROOT, alias / "new", replay_rocq=False)
        with patch.object(reference, "publish", side_effect=ValueError("replay failed")) as publish:
            with raises(ValueError):
                reference.build(ROOT, parent / "failed", replay_rocq=True)
            ensure(publish.call_args.kwargs["replay_rocq"] is True, "kernel replay was not requested")
        ensure(set(parent.iterdir()) == {output, alias}, "failed build left a partial reference")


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
            b"Slice a sequence", b"</script><script>bad()</script> Slice a sequence",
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
               and "Checked refusal" in page and "unproved precondition at <code>Search.LowerBound" in page
               and 'href="#Sequences.Search.LowerBound">Sequences.Search.LowerBound</a> requires '
                   '<code>(forall (usize i, usize j) when i &lt;= j &lt; keys.Length =&gt; keys[i] &lt;= keys[j])</code>' in page,
               "example verdicts or input identity lost")
        ensure("import Sequences.Search;" in page and "public usize LowerBound(in Span&lt;byte&gt;" in page,
               "wrong import or signature")
        api = json.loads((bundle / reference.SIGNATURES).read_bytes())["locks"][reference.LOCK]
        names = {f"{module}.{name}" for module, item in api["modules"].items() for name in item["declarations"]}
        ensure(names == set(ids) and api["lock_sha256"] == file_sha256(lock),
               "offline signatures and reference entries disagree")
        ensure(page.count("</script>") == 1, "documentation escaped the data embedded in the reader")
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
            (b'at = "Search.LowerBound', b'at = "LowerBound', "wrong example refusal"),
            (b'provider = "Sequences.Search.LowerBound"', b'provider = "Sequences.Search.BinarySearch"',
             "wrong example refusal"),
            (b'requirement = "requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])"',
             b'requirement = "requires keys.CanRead"', "wrong example refusal"),
            (b"[guides.proofs]", b"[guides.more]", "incomplete quick guide"),
            (b'example = "Math.Common.InRange"', b'example = "Gone"', "invalid quick guide"),
            (b"Use a lemma", b"x" * 100, "display limits"),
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
        Case("standalone reference CLI, structured search and safe publication", _build, lane="toolchain"),
        Case("offline locked library reference and stale catalog controls", _reference, lane="toolchain"),
        Case("lookup exercise in a clean directory and a breaking provider change", _starter, lane="toolchain"),
    ]
