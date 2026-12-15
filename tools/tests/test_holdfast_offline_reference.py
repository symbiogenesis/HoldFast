# SPDX-License-Identifier: Apache-2.0
"""Read the published library without compiler state and challenge the documentation checks."""

import re
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import offline_reference as reference
from toolchain import packages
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
        ensure(set(re.findall(r'href="#([^"]+)"', page)) == set(ids), "a link or index entry is missing")
        ensure('href="http' not in page and "<script>bad()" not in page and "&lt;script&gt;bad()" in page,
               "attached documentation must remain local plain text")
        ensure(file_sha256(lock) in page and "kernel replay skipped" in page
               and "Checked refusal" in page and "return Search.LowerBound" in page,
               "example verdicts or input identity lost")
        ensure("import Sequences.Search;" in page and "public usize LowerBound(in Span&lt;byte&gt;" in page,
               "wrong import or signature")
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


def cases() -> list[Case]:
    return [Case("offline locked library reference and stale catalog controls", _reference, lane="toolchain")]
