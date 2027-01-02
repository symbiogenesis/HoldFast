# SPDX-License-Identifier: Apache-2.0
"""Read the published library without compiler state and challenge the documentation checks."""

import json
import re
import shutil
import subprocess
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

import starter
from tests.harness import TOOLS, Case, ensure, raises, temporary_directory
from toolchain import lookup_lesson as lesson
from toolchain import offline_reference as reference
from toolchain import packages, testing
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
    provider = bundle / lower["path"]
    ensure(lower["path"] == "stdlib/sequences/byte-sequences/Search.hf" and 'href="../stdlib/sequences/byte-sequences/Search.hf"' in page
           and 'href="../examples/library-clients/settings/Lookup.hf"' in page, "incorrect library or example link")
    ensure(lower["instance"] == json.loads(lock.read_bytes())["packages"]["byte-sequences"]["instance"]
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
        source = (bundle / row["path"]).read_bytes()[slice(*row["span"])]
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
    ensure(query("package:byte-sequences@v1 mode:in type:Span<byte> returns:usize effect:reads(keys) requires:forall")
           == both, "wrong library filter")
    for wrong in ("package:byte-sequences@v2", "mode:ref", "effect:writes", "effect:read", "type:u8",
                  "ensures:CanRead", "requires:result", "requires:for", "kind:lemma"):
        ensure(not query(ordered + " " + wrong), f"incorrect {wrong} match")
    ensure(not query(lookup.replace("in Span", "ref Span")), "wrong loan mode in signature")
    generic = 'sig:"(Option<?x>,Fn(?x)->?y)->Option<?y>"'
    ensure(query(generic) == ["Core.Values.MapOption"] and not query(generic.replace("?y", "?x")),
           "inconsistent generic variable matching")
    ensure(query('sig:"(Option<Result<?v,?e>>)->Result<Option<?v>,?e>"') == ["Core.Values.Transpose"],
           "nested optional results lost their generic signature")
    ensure(query('sig:"(Option<?x>,Fn(?x)->Option<?y>)->Option<?y>"') == ["Core.Values.BindOption"],
           "optional chaining lost its generic signature")
    ensure(query('sig:"(Nat,NonZero)->Nat"') == ["Core.Bounds.DivCeil", "Core.Bounds.Divide"],
           "checked division signatures missing from the library")
    ensure(query('sig:"(Nat,NonZero)->(Nat,Nat)"') == ["Core.Bounds.DivRem"],
           "missing checked quotient and remainder pair")
    ensure(query("package:finite-maps@v1 ReadOutside") == ["Math.Maps.ReadOutside"],
           "the reference lost the roster's map revision")
    ensure(query('package:word-search@v1 sig:"(in Span<i64>, i64) -> usize"') == ["Sequences.WordSearch.LowerBoundI64"],
           "missing signed lower bound search")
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
    with temporary_directory() as parent:
        output = parent / "guide"
        with redirect_stdout(report := StringIO()):
            ensure(holdfast_parser.main(["build-reference", str(output)]) == 0, "reference build failed")
        result = json.loads(report.getvalue())
        ensure(result["kernel_replayed"] is False and result["endpoint"] == "diagnostic-only"
               and Path(result["page"]) == output / reference.PAGE
               and Path(result["search"]) == output / reference.SEARCH, "incorrect publication report")
        for path in (*reference.FILES, starter.GUIDE, "examples/lookup/lookup.c", "holdfast.tests.toml",
                     "stdlib/math/finite-maps/Maps.hf", "stdlib/math/finite-maps/v2/Maps.hf"):
            ensure((output / path).is_file(), f"missing reference file: {path}")
        ensure(not (output / "examples/library-clients/bindings").exists(), "copied unrelated package")
        ensure((output / packages.WORKSPACE_MANIFEST).read_bytes() == (ROOT / packages.WORKSPACE_MANIFEST).read_bytes(),
               "missing or altered package roots")
        page = (output / reference.PAGE).read_text(encoding="utf-8")
        ensure(f'href="../{starter.GUIDE}"' in page and not (output / starter.TEMPLATE).exists(),
               "starter guide link or suite layout changed")
        report = testing.run(ROOT, output, testing.Options(list_only=True))
        ensure(report["target_sha256"] == file_sha256(ROOT / starter.TEMPLATE)
               and [row["name"] for row in lesson.cases(report)] == list(lesson.CASES),
               "the standalone reference did not publish the lesson suite")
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
    with temporary_directory() as bundle:
        for directory in ("stdlib", "examples/library-clients"):
            shutil.copytree(ROOT / directory, bundle / directory)
        shutil.copyfile(ROOT / packages.WORKSPACE_MANIFEST, bundle / packages.WORKSPACE_MANIFEST)
        lock = bundle / reference.LOCK
        catalog = bundle / "examples/library-clients/guide/catalog.toml"
        original = catalog.read_bytes()
        provider = bundle / "stdlib/sequences/byte-sequences/Order.hf"
        provider.write_bytes(provider.read_bytes().replace(
            b"Slice a sequence", b"</script><script>bad()</script> Slice a sequence",
        ))
        reference.publish(ROOT, bundle, replay_rocq=False)
        page = (bundle / reference.PAGE).read_text(encoding="utf-8")
        ids = re.findall(r'<article id="([^"]+)">', page)
        ensure(len(ids) == len(set(ids)) and {"Core.Ranges.Length", "Client.Slices.SliceIndex",
               "Sequences.Order.SliceIndex", "Guide.Buffer.Fill", "Settings.Lookup.Locate"} <= set(ids),
               "missing or ambiguous offline entries")
        ensure("Sequences.PairedSort.SwapPairs" not in ids and "Core.Ranges.CancelCommonStart" not in ids, "private declarations indexed")
        for operation, related in (
            ("Core.ArenaPlacement.Address", ("Core.ArenaPlacement.Extent", "Core.ArenaPlacement.Claim",
                                             "Core.ArenaPlacement.Current")),
            ("Math.Arithmetic.Offset", ("Math.Arithmetic.RecoverCoordinates", "Math.NumberTheory.WrapGrid")),
            ("Math.TriangularNumbers.SumTo", ("Math.TriangularNumbers.SumToClosedForm", "Math.TriangularNumbers.SumToAddition")),
            ("Core.Ranges.InRange", ("Core.Ranges.Contains", "Core.Ranges.InIntersection")),
            ("Sequences.SortedRanges.EqualRange", ("Sequences.Search.LowerBound", "Sequences.SortedRanges.CountEqual")),
            ("Collections.FenwickTree.SelectByRank", ("Collections.FenwickTree.PrefixSum", "Client.Quantiles.UpperMedian")),
            ("Core.UInt32Codec.ReadLittleEndian32", ("Collections.HashMap.Lookup", "Collections.FenwickTree.PrefixSum")),
            ("Core.UInt32Codec.WriteLittleEndian32", ("Collections.HashMap.Put", "Collections.FenwickTree.Add")),
            ("Math.Chains.Length", ("Math.Chains.AppendLength", "Math.Queues.ChainLength", "Graded.Demands.Size")),
            ("Math.Queues.EnqueueAll", ("Math.Queues.EnqueueAllContents", "Math.Queues.EnqueueAllLength")),
            ("Core.Values.FirstSome", ("Core.Values.FirstSomeAssociative", "Math.Tries.Prefer")),
            ("Math.Queues.Work", ("Math.Queues.LinearWork", "Tasks.Worklist.ForkWork")),
            ("Math.Tries.LongestPrefix", ("Math.Tries.LongestPrefixCorrect", "Routing.Table.Forward")),
            ("Math.Matrices.Contract", ("Math.Matrices.ContractMappedInputs", "Graph.Connections.Via")),
            ("Tensor.Conversion.SameNormalForm", ("Tensor.Conversion.SameNormalFormSound", "Tensor.Equivalence.Compare")),
            ("Tensor.Equivalence.Compare", ("Tensor.Equivalence.Sound", "Tensor.Conversion.SameNormalFormSound")),
            ("Tensor.Typing.CheckRows", ("Tensor.Typing.PreserveRows", "Tensor.Types.Demand")),
            ("Graded.Substitution.Substitute", ("Graded.Substitution.SubstituteAfterShift", "Graded.Renaming.Rename")),
            ("Graded.Evaluation.PureFinished", ("Graded.Evaluation.Visit", "Graded.Erasure.Pure")),
        ):
            article = page.partition(f'<article id="{operation}">')[2].partition("</article>")[0]
            ensure(all(f'href="#{name}"' in article for name in related), f"missing links for {operation}")
        move = page.partition('<article id="Collections.Bytes.MoveFifo">')[2].partition("</article>")[0]
        ensure("src.Disjoint(dst)" in move and 'href="#Collections.Bytes.Dequeue"' in move
               and "Collections.Bytes.CopyFifoRun" not in ids, "incorrect FIFO relocation contract or links")
        ensure(set(re.findall(r'href="#([^"]+)"', page)) == set(ids), "a link or index entry is missing")
        fold = page.partition('<article id="Math.Chains.Fold">')[2].partition("</article>")[0]
        ensure(all(f'href="#{name}"' in fold for name in (
            "Math.Chains.FoldAppend", "Math.Chains.FoldFlatten", "Stream.Digest.Update",
        )), "fold lost its laws or importing checksum example")
        reverse = page.partition('<article id="Sequences.Selection.ReversePair">')[2].partition("</article>")[0]
        ensure(all(f'href="#{name}"' in reverse for name in (
            "Sequences.Selection.Gather", "Sequences.Selection.ReverseTwice", "Core.UInt16Codec.Transcode16Into",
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
        contains_law = b'"Core.Ranges.Contains" = ["Core.Ranges.InRange"]'
        for old, new, message in (
            (b'"Length", "IntersectsAt"', b'"IntersectsAt"', "export mismatch"),
            (contains_law, contains_law.replace(b"InRange", b"Gone"), "stale laws link"),
            (contains_law, contains_law.replace(b"InRange", b"Min"), "stale laws link"),
            (b'kind = "type"', b'kind = "name"', "wrong example refusal"),
            (b'at = "Search.LowerBound', b'at = "LowerBound', "wrong example refusal"),
            (b'provider = "Sequences.Search.LowerBound"', b'provider = "Sequences.Search.BinarySearch"',
             "wrong example refusal"),
            (b'requirement = "requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])"',
             b'requirement = "requires keys.CanRead"', "wrong example refusal"),
            (b"[guides.proofs]", b"[guides.more]", "incomplete quick guide"),
            (b'example = "Core.Ranges.InRange"', b'example = "Gone"', "invalid quick guide"),
            (b"Use a lemma", b"x" * 100, "display limits"),
        ):
            ensure(original.count(old) == 1, f"ambiguous catalog mutation {old!r}")
            catalog.write_bytes(original.replace(old, new))
            packages.lock_package(ROOT, bundle, "guide", "v1", lock)
            with raises(ValueError) as refusal:
                reference.render(ROOT, bundle, replay_rocq=False)
            ensure(message in str(refusal.exception), str(refusal.exception))


def _starter() -> None:
    with temporary_directory() as base:
        lesson.stage(ROOT, base)
        lock = base / lesson.LOCK
        packages.lock_package(ROOT, base, "settings", "v1", lock)
        report = testing.run(ROOT, base, testing.Options())
        ensure(report["passed"] == 2, str(report))
        native, proof = lesson.cases(report)
        ensure(native["endpoint"] == "native-c11-observation"
               and "First 8 at index 1" in str(native["observations"]), "wrong native lookup")
        ensure(proof["endpoint"] == "source-verified" and not proof["kernel_assumptions"]
               and set(cast("dict[str, str]", proof["claim_sha256"])) == {"Settings.Lookup.FirstMatch", "Settings.Lookup.Locate"}
               and proof["lock_sha256"] == file_sha256(lock), "lookup proof lost its lock or gained assumptions")
        provider = base / lesson.SEARCH
        original = provider.read_bytes()
        provider.write_bytes(original.replace(b"LowerBound", b"NewCut"))
        stale, = lesson.cases(testing.run(ROOT, base, testing.Options(kinds=("proof",)), verify=True))
        ensure(stale["status"] == "failed" and "stale package lock" in str(stale["detail"]), str(stale))
        edited = base / "edited.lock.json"
        packages.lock_package(ROOT, base, "settings", "v1", edited)
        with raises(HoldFastError) as broken:
            packages.checked_modules(ROOT, base, edited, linked_proofs=True)
        error = broken.exception
        caller = (base / lesson.CALLER).read_text(encoding="utf-8").splitlines()
        ensure(error.kind == "name" and "Settings.Lookup" in error.message and "Search.LowerBound" in error.message
               and caller[error.line - 1][error.column - 1:].startswith("LowerBound"),
               str(broken.exception))
        with temporary_directory() as recovered:
            fresh = recovered / "lesson"
            shutil.copytree(base, fresh)
            (fresh / provider.relative_to(base)).write_bytes(original)
            rerun = testing.run(ROOT, fresh, testing.Options())
            ensure(lesson.cases(rerun) == [native, proof], "recovered example differs")


def cases() -> list[Case]:
    return [
        Case("standalone reference CLI, structured search and safe publication", _build, lane="toolchain"),
        Case("offline locked library reference and stale catalog controls", _reference, lane="toolchain"),
        Case("lookup exercise in a clean directory and a breaking provider change", _starter, lane="toolchain"),
    ]
