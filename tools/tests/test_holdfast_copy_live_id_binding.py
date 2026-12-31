# SPDX-License-Identifier: Apache-2.0
"""Check the [live-ID projection](../toolchain/copy_live_id_binding.py) against parsed source edits."""

from __future__ import annotations

import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import copy_live_id_binding, parser, proofenv, rocq_cache

ROOT = TOOLS.parent
LAWS = TOOLS / "rocq" / "copy_service_laws.v"


def _source_bindings() -> None:
    source = parser.read_source(ROOT / "examples" / "copy_service.hf")
    with parser.cached_build(ROOT) as build:
        def render(raw: bytes) -> str:
            return copy_live_id_binding.render_binding(parser.parse_source(build, raw, surface=True))

        baseline = render(source)
        ensure(render(source.replace(b"var bool found", b"// unchanged scan\n    var bool found")) == baseline,
               "a comment changed the source semantics")
        for old, new in (
            (b"0u32..occ", b"1u32..occ"),
            (b"let sub = buf.Slice(off, 4usize)", b"let sub = buf.Slice(off, 2usize)"),
            (b"public const usize META_BYTES = 1024usize", b"public const usize META_BYTES = 32usize"),
            (b"if (liveId == requestId)", b"if (liveId == requestId || true)"),
            (b"var bool found = false;", b"let unused = ReadU32(in meta, 1024usize);\n    var bool found = false;"),
        ):
            ensure(source.count(old) == 1, f"expected one source site for {old!r}")
            with raises(ValueError, msg=f"unsupported reader edit accepted: {new!r}"):
                render(source.replace(old, new))

        compiler = [*proofenv.rocq_command(), "-q"]
        with tempfile.TemporaryDirectory(prefix="live-id-projection-") as tmp:
            work = Path(tmp)
            rocq_cache.materialize_units(work, [("copy_service_laws.v", LAWS.read_bytes())], compiler=compiler)
            for old, new in (
                (b"found = true;", b"found = false;"),
                (b"let st = DecodeSlotState(metaSlice[12usize])", b"let st = DecodeSlotState(metaSlice[13usize])"),
                (b"let b2 = (u32.From(sub[2usize])).ShiftLeft(16usize)",
                 b"let b2 = (u32.From(sub[2usize])).ShiftLeft(8usize)"),
                (b"index & 63u32", b"index & 31u32"),
                (b"if (code == 3u8) { return Accepted; }", b"if (code == 3u8) { return Free; }"),
                (b"let raw = (produced.WrappingSub(consumed))", b"let raw = (consumed.WrappingSub(produced))"),
                (b"public const u32 CAPACITY = 64u32", b"public const u32 CAPACITY = 63u32"),
            ):
                ensure(source.count(old) == 1, f"expected one source site for {old!r}")
                mutated = render(source.replace(old, new))
                ensure(mutated != baseline, f"reader edit did not change generated Gallina: {new!r}")
                result = rocq_cache.compile_cached_unit(work, "Mutant.v", mutated.encode(), compiler=compiler)
                ensure(result.returncode != 0 and "Unable to unify" in result.stderr,
                       f"expected a failed correspondence proof for {new!r}: {result.stderr}")

        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("copy_service_laws.v", LAWS.read_bytes()), ("CopyLiveIdBinding.v", baseline.encode())],
            audit_imports=("CopyLiveIdBinding",),
            theorem_refs=[f"CopyLiveIdBinding.{name}" for name in copy_live_id_binding.BINDING_THEOREMS],
            module_name="CopyLiveIdBinding",
        )
        ensure(not axioms, f"unexpected live-ID reader assumptions: {axioms}")


def cases() -> list[Case]:
    return [Case("source-bound live-ID scan and mutated transitive helpers", _source_bindings, lane="toolchain")]
