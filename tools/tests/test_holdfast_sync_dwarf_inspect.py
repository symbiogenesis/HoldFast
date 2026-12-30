# SPDX-License-Identifier: Apache-2.0
"""Behavioral and refusal tests for Q25cq sync DWARF sidecars and Q25dt lowering inspection."""

from __future__ import annotations

import copy
import hashlib
import json
import shutil
import struct
import subprocess
import tempfile
from collections.abc import Callable
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from cheriasm import image
from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    dwarf_debug,
    elaborate,
    env,
    first_slice,
    lowering_inspection,
    parser,
    sync_dwarf,
    sync_lowering,
)
from toolchain.cli import holdfast_parser
from toolchain.hashing import sha256_bytes
from toolchain.jsonutil import canonical_bytes, json_digest
from toolchain.source import SourceIndex

INDEPENDENT_CASES = True
ROOT = TOOLS.parent

MULTI_FEATURE_PROOF_SOURCE = b"""module SyncDwarfInspectFixture;

public record Pair(u32 Left, u32 Right);

public definition Nat SpecSum(Nat a, Nat b) => a + b;

public theorem LawZeroRight(Nat x)
    ensures x + 0 == x
    proof
    {
        assert x + 0 == x;
    }

public Result<u32, ArithmeticError> CheckedCombine(u32 a, u32 b)
    requires a <= 1000u32 && b <= 1000u32
{
    let checked_total = u32.CheckedAdd(a, b)?;
    let exact_sum = a + b;
    assert exact_sum == a + b;
    proof
    {
        assert exact_sum == a + b;
    }
    let doubled = checked_total.WrappingAdd(exact_sum);
    return Ok(doubled);
}

public u32 NarrowAndSum(Span<byte> buf, u32 x, u32 y)
    requires buf.CanRead && buf.CanWrite && buf.Length >= 4usize
    requires x <= 500u32 && y <= 500u32
{
    var b = buf;
    b[0usize] = 0x2Au8;
    let ro = b.Slice(0usize, 2usize).ReadOnly();
    assert ro.Length == 2usize;
    let p = Pair(x, y);
    return p.Left.WrappingAdd(p.Right);
}
"""


def _readelf() -> Path:
    found = sync_dwarf.default_readelf() or shutil.which("readelf")
    if found is None:
        raise AssertionError("readelf is required for sync DWARF verification tests")
    return Path(found)


def _refusal(action: Callable[[], object], expected_fragment: str) -> None:
    with raises(ValueError) as caught:
        action()
    ensure(
        expected_fragment in str(caught.exception),
        f"expected refusal containing {expected_fragment!r}, got {caught.exception!r}",
    )


def _rewrite_elf_section(
    elf_bytes: bytes,
    section_name: str,
    new_data: bytes,
    *,
    new_flags: int | None = None,
) -> bytes:
    e_shoff = struct.unpack_from("<Q", elf_bytes, 40)[0]
    e_shnum, e_shstrndx = struct.unpack_from("<HH", elf_bytes, 60)
    _, _, _, _, str_off, str_size, *_ = struct.unpack_from(
        "<IIQQQQIIQQ", elf_bytes, e_shoff + e_shstrndx * image.SHDR_SIZE
    )
    shstrtab = elf_bytes[str_off : str_off + str_size]
    target_idx = -1
    target_off = 0
    for idx in range(e_shnum):
        sh_name, _sh_type, _sh_flags, _sh_addr, sh_offset, _sh_size, *_ = struct.unpack_from(
            "<IIQQQQIIQQ", elf_bytes, e_shoff + idx * image.SHDR_SIZE
        )
        end = shstrtab.find(b"\0", sh_name)
        if shstrtab[sh_name:end].decode("ascii") == section_name:
            target_idx = idx
            target_off = sh_offset
            break
    ensure(target_idx >= 0, f"missing ELF section {section_name!r}")

    out = bytearray(elf_bytes)
    hdr_off = e_shoff + target_idx * image.SHDR_SIZE
    if len(new_data) <= len(elf_bytes) - target_off:
        out[target_off : target_off + len(new_data)] = new_data
    else:
        new_offset = len(out)
        out += new_data
        struct.pack_into("<Q", out, hdr_off + 24, new_offset)
    struct.pack_into("<Q", out, hdr_off + 32, len(new_data))
    if new_flags is not None:
        struct.pack_into("<Q", out, hdr_off + 8, new_flags)
    return bytes(out)


def _rebind_manifest_sidecar(manifest_path: Path, sidecar_path: Path, sidecar_bytes: bytes) -> None:
    sidecar_path.write_bytes(sidecar_bytes)
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest["sidecar"]["size"] = len(sidecar_bytes)
    manifest["sidecar"]["sha256"] = hashlib.sha256(sidecar_bytes).hexdigest()
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def _lower_bytes(source: bytes) -> sync_lowering.LoweredModule:
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    return sync_lowering.lower_module(source, parsed, checked=checked)


def _sync_dwarf_first_slice_and_multifeature() -> None:
    readelf = _readelf()
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)

        # 1. examples/first_slice.hf
        fs_out = tmp_dir / "first_slice"
        fs_bundle = sync_dwarf.emit_sync_debug_bundle(ROOT, ROOT / first_slice.EXAMPLE, fs_out)
        ensure(fs_bundle["schema"] == sync_dwarf.MANIFEST_SCHEMA, f"wrong schema: {fs_bundle['schema']}")
        ensure(fs_bundle["language_code"] == 0x8048, f"wrong language code: {fs_bundle['language_code']}")
        ensure(fs_bundle["build_id"] == fs_bundle["executable_sha256"], "build-id mismatch")
        fs_verified = cast("dict[str, object]", fs_bundle["verified"])
        ensure(fs_verified["pyelftools_verified"] is True, "missing structured DWARF reader verdict")
        ensure(fs_verified["readelf_verified"] is True, "readelf verification did not run on first_slice")
        fs_sps = {cast("str", s["name"]) for s in cast("list[dict[str, object]]", fs_verified["subprograms"])}
        ensure(
            {"WritePacket8", "CopyPacketToDst", "PrepareAndValidatePacket"}.issubset(fs_sps),
            f"missing lowered subprograms in first_slice DWARF: {fs_sps}",
        )
        fs_erased = cast("list[str]", fs_verified["erased_variables"])
        ensure(len(fs_erased) >= 20, f"expected erased theorems/defs from first_slice, got {len(fs_erased)}")
        fs_readelf = cast("str", fs_verified["readelf_output"])
        ensure("0x8048" in fs_readelf and f"Build ID: {fs_bundle['build_id']}" in fs_readelf,
               "readelf output missing language or Build ID")

        # 2. Multi-feature module with inline assert/proof and module theorem/definition.
        mf_src_path = tmp_dir / "multi_feature_proof.hf"
        prefix = "    /* 😀\u2028 */ "
        authored = MULTI_FEATURE_PROOF_SOURCE.replace(b"\n", b"\r\n").replace(
            b"\r\npublic Result", b"\rpublic Result"
        ).replace(b"    return Ok(doubled);", prefix.encode() + b"return Ok(doubled);")
        mf_src_path.write_bytes(authored)
        mf_out = tmp_dir / "multi_feature"
        mf_bundle = sync_dwarf.emit_sync_debug_bundle(ROOT, mf_src_path, mf_out)
        mf_verified = cast("dict[str, object]", mf_bundle["verified"])
        ensure(mf_verified["readelf_verified"] is True, "readelf verification did not run on multi-feature")
        mf_sps = {cast("str", s["name"]) for s in cast("list[dict[str, object]]", mf_verified["subprograms"])}
        ensure(mf_sps == {"CheckedCombine", "NarrowAndSum"}, f"unexpected subprograms: {mf_sps}")
        lines = authored.splitlines()
        manifest = json.loads((mf_out / "manifest.json").read_bytes())
        ensure(manifest["source"]["lines"] == len(lines), "DWARF invented a Unicode-separator line")
        decl = next(i for i, line in enumerate(lines, 1) if line.startswith(b"public Result"))
        result = lines.index(prefix.encode() + b"return Ok(doubled);") + 1
        declarations = cast("list[dict[str, object]]", mf_bundle["subprograms"])
        ensure(next(row["decl_line"] for row in declarations if row["name"] == "CheckedCombine") == decl,
               "mixed line endings moved the DWARF declaration")
        entries = cast("list[dict[str, object]]", mf_verified["line_entries"])
        ensure(any((row["line"], row["column"]) == (result, len(prefix) + 1) for row in entries),
               "DWARF statement column does not count authored Unicode code points")
        mf_vars = cast("list[dict[str, object]]", mf_verified["variables"])
        erased_names = {cast("str", v["name"]) for v in mf_vars if v["erased"] is True}
        ensure(any("SpecSum" in n for n in erased_names), f"missing erased definition SpecSum: {erased_names}")
        ensure(any("LawZeroRight" in n for n in erased_names), f"missing erased theorem LawZeroRight: {erased_names}")
        ensure(any("CheckedCombine" in n and "assert" in n for n in erased_names),
               f"missing inline erased assert in CheckedCombine: {erased_names}")
        ensure(any("CheckedCombine" in n and "proof" in n for n in erased_names),
               f"missing inline erased proof in CheckedCombine: {erased_names}")
        ensure(all(v["erased"] is True for v in mf_vars), "erased proof DIE unexpectedly carried DW_AT_location")

        # 3. Optional ccomp integration with an explicit mock ccomp executable.
        fake_ccomp = tmp_dir / "fake-ccomp"
        fake_ccomp.write_text(
            """#!/bin/sh
out=""
mode="compile"
while [ $# -gt 0 ]; do
  case "$1" in
    -E) mode="pp" ;;
    -S) mode="asm" ;;
    -o) out="$2" ; shift ;;
    *) src="$1" ;;
  esac
  shift
done
if [ "$mode" = "pp" ]; then
  cp "$src" "$out"
else
  printf '\\t.text\\nCheckedCombine:\\n\\taddi a0, zero, 0\\n\\tret\\n' > "$out"
fi
""",
            encoding="utf-8",
        )
        fake_ccomp.chmod(0o700)
        cc_bundle = sync_dwarf.emit_sync_debug_bundle(
            ROOT, mf_src_path, tmp_dir / "with_ccomp", ccomp_path=fake_ccomp
        )
        cc_meta = cast("dict[str, object]", cc_bundle["ccomp"])
        expected_asm = b"\t.text\nCheckedCombine:\n\taddi a0, zero, 0\n\tret\n"
        ensure(
            cc_meta["available"] is True
            and cc_meta["assembly_sha256"] == sha256_bytes(expected_asm)
            and cc_meta["instruction_count"] == 2
            and cc_meta["mnemonics"] == {"addi": 1, "ret": 1},
            f"unexpected ccomp metadata: {cc_meta}",
        )

        # Re-verify explicitly with readelf.
        rechecked = sync_dwarf.verify_sync_dwarf_sidecar(
            Path(cast("str", mf_bundle["sidecar_path"])),
            Path(cast("str", mf_bundle["manifest_path"])),
            Path(cast("str", mf_bundle["executable_path"])),
            readelf_path=readelf,
        )
        ensure(rechecked["build_id"] == mf_bundle["executable_sha256"], "rechecked build-id mismatch")


def _indexed_lowering() -> None:
    source = MULTI_FEATURE_PROOF_SOURCE
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = elaborate.elaborate(source, parsed)
    expected = sync_lowering.lower_module(source, parsed, checked=checked)
    indexed = sync_lowering.lower_module(SourceIndex(source), parsed, checked=checked)
    ensure(indexed == expected, "indexed lowering changed C, source maps or receipts")
    stale = SourceIndex(source.replace(b"\n", b"\r\n"))
    _refusal(lambda: sync_lowering.lower_module(stale, parsed, checked=checked), "different source")


def _sync_dwarf_refusal_controls() -> None:
    readelf = _readelf()
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        src_path = tmp_dir / "refusal_fixture.hf"
        src_path.write_bytes(MULTI_FEATURE_PROOF_SOURCE)

        # 1. Stale executable (1-byte flip invalidates manifest + build-id).
        b1 = sync_dwarf.emit_sync_debug_bundle(ROOT, src_path, tmp_dir / "stale_exe")
        exe1 = Path(cast("str", b1["executable_path"]))
        dbg1 = Path(cast("str", b1["sidecar_path"]))
        man1 = Path(cast("str", b1["manifest_path"]))
        exe_mut = bytearray(exe1.read_bytes())
        exe_mut[-1] ^= 0x01
        exe1.write_bytes(bytes(exe_mut))
        _refusal(
            lambda: sync_dwarf.verify_executable_build_id(dbg1, exe1),
            "build-id does not match",
        )
        _refusal(
            lambda: sync_dwarf.verify_sync_dwarf_sidecar(dbg1, man1, exe1, readelf_path=readelf),
            "executable ELF bytes do not match",
        )

        # 2. SHF_ALLOC != 0 on .debug_info section refused.
        b2 = sync_dwarf.emit_sync_debug_bundle(ROOT, src_path, tmp_dir / "alloc_dbg")
        dbg2 = Path(cast("str", b2["sidecar_path"]))
        man2 = Path(cast("str", b2["manifest_path"]))
        exe2 = Path(cast("str", b2["executable_path"]))
        orig_dbg = dbg2.read_bytes()
        _, _, secs = dwarf_debug._parse_elf_sections(orig_dbg, "sidecar")
        alloc_dbg = _rewrite_elf_section(
            orig_dbg, ".debug_info", secs[".debug_info"].data, new_flags=image.SHF_ALLOC
        )
        _rebind_manifest_sidecar(man2, dbg2, alloc_dbg)
        _refusal(lambda: sync_dwarf.verify_no_alloc_debug_sections(dbg2), "SHF_ALLOC")
        _refusal(
            lambda: sync_dwarf.verify_sync_dwarf_sidecar(dbg2, man2, exe2, readelf_path=readelf),
            "SHF_ALLOC",
        )

        # 3. Malformed sidecar sections refused (truncated .debug_info, bad DWARF version, out-of-.text PC).
        b3 = sync_dwarf.emit_sync_debug_bundle(ROOT, src_path, tmp_dir / "trunc_info")
        dbg3 = Path(cast("str", b3["sidecar_path"]))
        man3 = Path(cast("str", b3["manifest_path"]))
        exe3 = Path(cast("str", b3["executable_path"]))
        _rebind_manifest_sidecar(
            man3, dbg3, _rewrite_elf_section(orig_dbg, ".debug_info", secs[".debug_info"].data[:-5])
        )
        _refusal(
            lambda: sync_dwarf.verify_sync_dwarf_sidecar(dbg3, man3, exe3, readelf_path=readelf),
            "unit_length",
        )

        b4 = sync_dwarf.emit_sync_debug_bundle(ROOT, src_path, tmp_dir / "bad_ver")
        dbg4 = Path(cast("str", b4["sidecar_path"]))
        man4 = Path(cast("str", b4["manifest_path"]))
        exe4 = Path(cast("str", b4["executable_path"]))
        bad_line = bytearray(secs[".debug_line"].data)
        struct.pack_into("<H", bad_line, 4, 6)
        _rebind_manifest_sidecar(man4, dbg4, _rewrite_elf_section(orig_dbg, ".debug_line", bytes(bad_line)))
        _refusal(
            lambda: sync_dwarf.verify_sync_dwarf_sidecar(dbg4, man4, exe4, readelf_path=readelf),
            "DWARF version",
        )

        b5 = sync_dwarf.emit_sync_debug_bundle(ROOT, src_path, tmp_dir / "bad_pc")
        dbg5 = Path(cast("str", b5["sidecar_path"]))
        man5 = Path(cast("str", b5["manifest_path"]))
        exe5 = Path(cast("str", b5["executable_path"]))
        line_bad_pc = bytearray(secs[".debug_line"].data)
        header_len = struct.unpack_from("<I", line_bad_pc, 6)[0]
        set_addr_off = 10 + header_len + 3
        struct.pack_into("<Q", line_bad_pc, set_addr_off, 0x9000_0000)
        _rebind_manifest_sidecar(man5, dbg5, _rewrite_elf_section(orig_dbg, ".debug_line", bytes(line_bad_pc)))
        _refusal(
            lambda: sync_dwarf.verify_sync_dwarf_sidecar(dbg5, man5, exe5, readelf_path=readelf),
            "outside .text",
        )

        b6 = sync_dwarf.emit_sync_debug_bundle(ROOT, src_path, tmp_dir / "bad_frame")
        dbg6 = Path(cast("str", b6["sidecar_path"]))
        man6 = Path(cast("str", b6["manifest_path"]))
        exe6 = Path(cast("str", b6["executable_path"]))
        frame_bad = bytearray(secs[".debug_frame"].data)
        cie_len = struct.unpack_from("<I", frame_bad, 0)[0]
        struct.pack_into("<Q", frame_bad, 4 + cie_len + 8, 0x9000_0000)
        _rebind_manifest_sidecar(man6, dbg6, _rewrite_elf_section(orig_dbg, ".debug_frame", bytes(frame_bad)))
        _refusal(
            lambda: sync_dwarf.verify_sync_dwarf_sidecar(dbg6, man6, exe6, readelf_path=readelf),
            "outside .text",
        )


def _replay_sync_dwarf() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "sample.hf"
        source.write_bytes(MULTI_FEATURE_PROOF_SOURCE)
        directory = Path(tmp) / "debug"
        with patch.object(sync_lowering, "lower_module", wraps=sync_lowering.lower_module) as lower:
            bundle = sync_dwarf.emit_sync_debug_bundle(ROOT, source, directory)
            ensure(lower.call_count == 1, "emission repeated checked lowering")
            with patch.object(env, "resolve_ccomp", side_effect=AssertionError("unexpected ccomp lookup")):
                status, report = _invoke_lowering_cli("verify-sync-dwarf", str(source), str(directory))
            ensure(status == 0 and lower.call_count == 2 and report["scope"] == "synchronous-mapping-control"
                   and report["readelf_verified"] is True, "verification did not replay the exact source and reader")
        variables = cast("list[dict[str, object]]", report["variables"])
        scopes = {row["name"]: row["scope"] for row in variables}
        ensure(scopes.get("erased_theorem_LawZeroRight") == scopes.get("erased_definition_SpecSum") == "<unit>",
               "unit-level proof inherited the preceding subprogram scope")
        ensure(any(row["scope"] == "CheckedCombine" and "assert" in str(row["name"]) for row in variables),
               "inline proof lost its function scope")

        sidecar = Path(cast("str", bundle["sidecar_path"]))
        manifest = Path(cast("str", bundle["manifest_path"]))
        executable = Path(cast("str", bundle["executable_path"]))
        c_path = Path(cast("str", bundle["c_path"]))
        original = manifest.read_bytes()
        debug_bytes = sidecar.read_bytes()
        _, _, sections = dwarf_debug._parse_elf_sections(debug_bytes, "sidecar")
        text_start = cast("int", report["text_addr"])
        text_end = text_start + cast("int", report["text_size"])
        _, dies = sync_dwarf._decode_sync_debug_info(
            sections[".debug_info"].data, sections[".debug_abbrev"].data, sections[".debug_str"].data,
            text_start, text_end,
        )
        reader = cast("str", report["readelf_output"])
        low, high = [int(row["low_pc"]) for row in cast("list[dict[str, int]]", report["subprograms"])]
        wrong_owner = reader.replace(f"{low:#x}", f"{high:#x}", 1)
        _refusal(lambda: sync_dwarf._check_readelf_dies(wrong_owner, dies), "low_pc differs")

        def verify() -> None:
            sync_dwarf.verify_sync_dwarf_sidecar(sidecar, manifest, executable, source_path=source)

        for field, key, value, reason in (
            ("line_mappings", "declaration", "WrongOwner", "line_mappings"),
            ("line_mappings", "c_start_line", 0, "line_mappings"),
            ("line_mappings", "source_column", True, "line_mappings"),
            ("subprograms", "decl_line", 1, "subprogram ranges"),
            ("erased_variables", "scope", "WrongScope", "erased proof scope"),
        ):
            records = json.loads(original)
            records[field][0][key] = value
            manifest.write_bytes(canonical_bytes(records))
            _refusal(verify, reason)

        records = json.loads(original)
        records["source"]["name"] = "../sample.hf"
        manifest.write_bytes(canonical_bytes(records))
        _refusal(verify, "invalid bound HoldFast source name")
        manifest.write_bytes(original)
        old_c = c_path.read_bytes()
        c_path.write_bytes(old_c + b"\n")
        _refusal(verify, "retained C differs")
        c_path.write_bytes(old_c)
        source.write_bytes(MULTI_FEATURE_PROOF_SOURCE + b"\n")
        _refusal(verify, "source differs from the retained copy")
        source.write_bytes(MULTI_FEATURE_PROOF_SOURCE)

        # Rebind both the line table and its manifest to the same wrong but well-formed coordinate.
        entries = dwarf_debug._decode_debug_line(sections[".debug_line"].data, text_start, text_end)
        first = entries[0]
        entries[0] = dwarf_debug.LineEntry(first.pc, first.line, first.column + 1)
        debug_line = dwarf_debug._build_debug_line(source.name, len(MULTI_FEATURE_PROOF_SOURCE), tuple(entries), text_end)
        records = json.loads(original)
        records["line_mappings"][0]["source_column"] += 1
        manifest.write_bytes(canonical_bytes(records))
        _rebind_manifest_sidecar(manifest, sidecar, _rewrite_elf_section(debug_bytes, ".debug_line", debug_line))
        _refusal(verify, "sidecar differs from regenerated mapping control")

        # Rebinding all three image digests must still leave the independent source replay in charge.
        changed = bytearray(executable.read_bytes())
        changed[-1] ^= 1
        executable.write_bytes(changed)
        new_id = sha256_bytes(bytes(changed))
        records = json.loads(original)
        records["executable"]["sha256"] = records["build_id"] = new_id
        manifest.write_bytes(canonical_bytes(records))
        note = dwarf_debug._build_gnu_build_id(new_id)
        _rebind_manifest_sidecar(manifest, sidecar, _rewrite_elf_section(debug_bytes, ".note.gnu.build-id", note))
        _refusal(verify, "executable ELF differs from the regenerated mapping control")


def _lowering_inspection_queries_and_refusals() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)

        # 1. Exercise examples/first_slice.hf through export + all 5 query ops.
        fs_path = ROOT / first_slice.EXAMPLE
        fs_source = fs_path.read_bytes()
        fs_low = _lower_bytes(fs_source)
        fs_c_bytes = fs_low.c_source.encode("utf-8")
        fs_snap_file = tmp_dir / "first_slice.lowering.json"
        fs_snap = lowering_inspection.export_lowering_snapshot(ROOT, fs_path, output_path=fs_snap_file)
        ensure(fs_snap_file.is_file(), "export_lowering_snapshot did not write output_path")
        ensure(fs_snap["schema"] == 2 and fs_snap["view"] == "lowering", "wrong snapshot schema/view")
        ensure(
            fs_snap["source_sha256"] == fs_low.receipt["source_sha256"]
            and fs_snap["syntax_sha256"] == fs_low.receipt["syntax_sha256"]
            and fs_snap["gallina_sha256"] == fs_low.receipt["gallina_sha256"]
            and fs_snap["lowered_c_sha256"] == fs_low.receipt["lowered_c_sha256"]
            and fs_snap["source_map_sha256"] == fs_low.receipt["source_map_sha256"],
            "lowering snapshot digests disagree with lower_module receipt",
        )

        # Find a C line in PrepareAndValidatePacket that executes holdfast_span_slice.
        slice_op = next(
            op
            for op in cast("list[dict[str, object]]", fs_low.receipt["operation_receipts"])
            if op["declaration"] == "PrepareAndValidatePacket" and op["c_symbol"] == "holdfast_span_slice"
        )
        c_line_target = cast("int", slice_op["c_start_line"])
        c_origin_resp = lowering_inspection.query_lowering_snapshot(
            fs_snap,
            fs_source,
            fs_c_bytes,
            {"schema": 2, "view": "lowering", "operation": "c-line-origin", "c_line": c_line_target},
        )
        ensure(c_origin_resp["status"] == "checked" and c_origin_resp["complete"] is True,
               f"c-line-origin failed: {c_origin_resp}")
        origin_items = cast("list[dict[str, object]]", c_origin_resp["items"])
        ensure(len(origin_items) == 1, f"expected 1 origin item, got {origin_items}")
        origin_item = origin_items[0]
        ensure(
            origin_item["declaration"] == "PrepareAndValidatePacket"
            and origin_item["source_line"] == slice_op["source_line"]
            and "PacketSpanLayout.represented_slice" in cast("list[str]", origin_item["rocq_theorems"]),
            f"unexpected c-line-origin item: {origin_item}",
        )

        # source-to-c by declaration and by source line.
        s2c_decl = lowering_inspection.query_lowering_snapshot(
            fs_snap,
            fs_source,
            fs_c_bytes,
            {"operation": "source-to-c", "declaration": "PrepareAndValidatePacket"},
        )
        ensure(s2c_decl["status"] == "checked" and cast("int", s2c_decl["total"]) > 0, f"source-to-c failed: {s2c_decl}")
        s2c_line = lowering_inspection.query_lowering_snapshot(
            fs_snap,
            fs_source,
            fs_c_bytes,
            {"operation": "source-to-c", "line": slice_op["source_line"]},
        )
        s2c_line_items = cast("list[dict[str, object]]", s2c_line["items"])
        ensure(
            any("holdfast_span_slice" in cast("list[str]", item["c_symbols"]) for item in s2c_line_items),
            f"source-to-c missed holdfast_span_slice symbol: {s2c_line_items}",
        )

        # erased-proofs on first_slice.hf
        fs_erased = lowering_inspection.query_lowering_snapshot(
            fs_snap, fs_source, fs_c_bytes, {"operation": "erased-proofs"}
        )
        fs_erased_items = cast("list[dict[str, object]]", fs_erased["items"])
        ensure(
            len(fs_erased_items) >= 20 and all(item["c_start_line"] == 0 for item in fs_erased_items),
            f"erased-proofs failed: {fs_erased}",
        )

        # operation-receipts on first_slice.hf
        fs_ops = lowering_inspection.query_lowering_snapshot(
            fs_snap, fs_source, fs_c_bytes, {"operation": "operation-receipts"}
        )
        fs_ops_items = cast("list[dict[str, object]]", fs_ops["items"])
        ensure(
            any(
                op["c_symbol"] == "holdfast_span_readonly"
                and op["rocq_theorem"] == "PacketSpanLayout.restricted_metadata_authority"
                for op in fs_ops_items
            ),
            f"operation-receipts missing holdfast_span_readonly: {fs_ops_items}",
        )

        # lowering-receipt on first_slice.hf
        fs_rec = lowering_inspection.query_lowering_snapshot(
            fs_snap, fs_source, fs_c_bytes, {"operation": "lowering-receipt"}
        )
        rec_items = cast("list[dict[str, object]]", fs_rec["items"])
        ensure(len(rec_items) == 1, f"expected 1 lowering-receipt item, got {rec_items}")
        rec_item = rec_items[0]
        ensure(
            rec_item["lowered_c_sha256"] == fs_low.receipt["lowered_c_sha256"]
            and set(cast("dict[str, str]", rec_item["pending_external_producers"])) == {"Q25am", "Q25an", "Q25ao", "Q25aq"}
            and isinstance(rec_item["pending_external_producers_sha256"], str),
            f"unexpected lowering-receipt summary: {rec_item}",
        )

        # 2. Multi-feature module with inline assert/proof blocks.
        mf_path = tmp_dir / "multi_feature_proof.hf"
        mf_path.write_bytes(MULTI_FEATURE_PROOF_SOURCE)
        mf_low = _lower_bytes(MULTI_FEATURE_PROOF_SOURCE)
        mf_c_bytes = mf_low.c_source.encode("utf-8")
        mf_snap = lowering_inspection.export_lowering_snapshot(ROOT, mf_path)

        mf_erased = lowering_inspection.query_lowering_snapshot(
            mf_snap, MULTI_FEATURE_PROOF_SOURCE, mf_c_bytes, {"operation": "erased-proofs"}
        )
        mf_erased_items = cast("list[dict[str, object]]", mf_erased["items"])
        ensure(
            any(item["kind"] == "assert" and item["declaration"] == "CheckedCombine" and item["c_start_line"] == 0
                for item in mf_erased_items)
            and any(item["kind"] == "proof" and item["declaration"] == "CheckedCombine" and item["c_start_line"] == 0
                    for item in mf_erased_items),
            f"missing inline erased assert/proof in multi-feature erased-proofs: {mf_erased_items}",
        )

        # Querying erased declaration via source-to-c reports c_start_line == 0.
        mf_erased_s2c = lowering_inspection.query_lowering_snapshot(
            mf_snap, MULTI_FEATURE_PROOF_SOURCE, mf_c_bytes, {"operation": "source-to-c", "declaration": "LawZeroRight"}
        )
        erased_s2c_items = cast("list[dict[str, object]]", mf_erased_s2c["items"])
        ensure(
            len(erased_s2c_items) == 1
            and erased_s2c_items[0]["c_start_line"] == 0
            and erased_s2c_items[0]["c_symbols"] == [],
            f"erased theorem source-to-c unexpected: {erased_s2c_items}",
        )

        # Truncated limit -> status == "partial", complete is False.
        limited = lowering_inspection.query_lowering_snapshot(
            mf_snap, MULTI_FEATURE_PROOF_SOURCE, mf_c_bytes, {"operation": "operation-receipts", "limit": 1}
        )
        ensure(
            limited["status"] == "partial"
            and limited["complete"] is False
            and limited["truncated"] is True
            and len(cast("list[object]", limited["items"])) == 1,
            f"limit truncation did not report partial: {limited}",
        )

        # 3. Strict stale-input refusals (1-byte flip in source OR lowered C).
        mut_src = bytearray(MULTI_FEATURE_PROOF_SOURCE)
        mut_src[-1] ^= 0x20
        stale_src = lowering_inspection.query_lowering_snapshot(
            mf_snap, bytes(mut_src), mf_c_bytes, {"operation": "lowering-receipt"}
        )
        ensure(
            stale_src["status"] == "refused" and stale_src["code"] == "stale-input",
            f"1-byte HoldFast source edit not refused: {stale_src}",
        )

        mut_c = bytearray(mf_c_bytes)
        mut_c[-1] ^= 0x01
        stale_c = lowering_inspection.query_lowering_snapshot(
            mf_snap, MULTI_FEATURE_PROOF_SOURCE, bytes(mut_c), {"operation": "lowering-receipt"}
        )
        ensure(
            stale_c["status"] == "refused" and stale_c["code"] == "stale-input",
            f"1-byte lowered C edit not refused: {stale_c}",
        )

        # 4. Unsupported view / operation / malformed request / tampered snapshot refusals.
        bad_view = lowering_inspection.query_lowering_snapshot(
            mf_snap, MULTI_FEATURE_PROOF_SOURCE, mf_c_bytes, {"view": "elaboration", "operation": "lowering-receipt"}
        )
        ensure(
            bad_view["status"] == "refused" and bad_view["code"] == "unsupported-view",
            f"unsupported view not refused: {bad_view}",
        )

        bad_op = lowering_inspection.query_lowering_snapshot(
            mf_snap, MULTI_FEATURE_PROOF_SOURCE, mf_c_bytes, {"operation": "nonexistent-op"}
        )
        ensure(
            bad_op["status"] == "refused" and bad_op["code"] == "unsupported-operation",
            f"unsupported op not refused: {bad_op}",
        )

        tampered = copy.deepcopy(mf_snap)
        cast("dict[str, object]", tampered["binding"])["source_sha256"] = "0" * 64
        bad_snap = lowering_inspection.query_lowering_snapshot(
            tampered, MULTI_FEATURE_PROOF_SOURCE, mf_c_bytes, {"operation": "lowering-receipt"}
        )
        ensure(
            bad_snap["status"] == "refused" and bad_snap["code"] == "tampered-snapshot",
            f"tampered snapshot not refused: {bad_snap}",
        )


def _invoke_lowering_cli(*arguments: str) -> tuple[int, dict[str, object]]:
    with redirect_stdout(StringIO()) as stdout:
        status = holdfast_parser.main([*arguments])
    return status, cast("dict[str, object]", json.loads(stdout.getvalue()))


def _retained_lowering_inspection_cli() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / "keep.hf"
        commented_assertion = "    /* café */ assert exact_sum == a + b;".encode()
        source_bytes = MULTI_FEATURE_PROOF_SOURCE.replace(
            b"    assert exact_sum == a + b;", commented_assertion, 1,
        ).replace(b"\n", b"\r\n")
        source.write_bytes(source_bytes)
        c_source = directory / "keep.c"
        snapshot = directory / "keep.json"

        invoke = _invoke_lowering_cli
        status, _ = invoke("lower-sync", str(source), "--output", str(c_source))
        ensure(status == 0 and c_source.is_file(), "lower-sync did not publish exact C bytes")
        status, exported = invoke("inspect-lowering", str(source), "--output", str(snapshot))
        ensure(status == 0 and snapshot.is_file(), "inspect-lowering did not publish snapshot bytes")
        exported_binding = cast("dict[str, object]", exported["binding"])
        arguments = ("inspect-lowering", str(source), "--snapshot", str(snapshot), "--c-source", str(c_source))
        query = {
            "schema": 2,
            "snapshot": exported_binding["snapshot_sha256"],
            "operation": "erased-proofs",
            "declaration": "LawZeroRight",
        }
        refused_compiler = AssertionError("retained inspection invoked a compiler stage")
        with (
            patch.object(parser, "cached_build", side_effect=refused_compiler),
            patch.object(elaborate, "elaborate", side_effect=refused_compiler),
            patch.object(sync_lowering, "lower_module", side_effect=refused_compiler),
        ):
            status, checked = invoke(*arguments)
            ensure(status == 0 and checked == exported, f"offline validation failed: {checked}")
            status, result = invoke(*arguments, "--query-json", json.dumps(query))
            items = cast("list[dict[str, object]]", result["items"])
            ensure(status == 0 and len(items) == 1, f"offline query failed: {result}")
            start, end = cast("list[int]", items[0]["source_span"])
            ensure(
                items[0]["c_start_line"] == 0
                and source_bytes[start:end].startswith(b"public theorem LawZeroRight(Nat x)"),
                f"incorrect source origin for erased theorem: {items[0]}",
            )

            assertion_query = {**query, "declaration": "CheckedCombine", "kind": "assert"}
            status, result = invoke(*arguments, "--query-json", json.dumps(assertion_query))
            assertions = cast("list[dict[str, object]]", result["items"])
            assertion_line = source_bytes.split(b"\r\n").index(commented_assertion) + 1
            ensure(
                status == 0 and len(assertions) == 1
                and (assertions[0]["source_line"], assertions[0]["source_column"]) == (assertion_line, 16),
                f"incorrect CRLF or Unicode assertion coordinates: {result}",
            )

            stale_query = {**query, "snapshot": "0" * 64}
            status, result = invoke(*arguments, "--query-json", json.dumps(stale_query))
            ensure(status == 1 and result["code"] == "stale-snapshot", f"stale query accepted: {result}")

            c_bytes = c_source.read_bytes()
            c_source.write_bytes(c_bytes + b"\n")
            status, result = invoke(*arguments)
            ensure(status == 1 and result["code"] == "stale-input", f"stale C accepted: {result}")
            c_source.write_bytes(c_bytes)

            tampered = copy.deepcopy(exported)
            receipt = cast("dict[str, object]", tampered["receipt"])
            receipt["pending_external_producers"] = {}
            snapshot.write_bytes(canonical_bytes(tampered))
            status, result = invoke(*arguments)
            ensure(status == 1 and result["code"] == "tampered-snapshot", f"changed receipt accepted: {result}")

            binding = cast("dict[str, object]", tampered["binding"])
            del binding["snapshot_sha256"]
            binding["snapshot_sha256"] = json_digest(tampered)
            snapshot.write_bytes(canonical_bytes(tampered))
            status, result = invoke(*arguments)
            ensure(status == 1 and result["code"] == "tampered-snapshot", f"mismatched projection accepted: {result}")

            for row, field in (
                ("source_map", "source_line"),
                ("erased_proof_sites", "source_column"),
                ("operation_receipts", "source_column"),
            ):
                tampered = copy.deepcopy(exported)
                binding = cast("dict[str, object]", tampered["binding"])
                receipt = cast("dict[str, object]", tampered["receipt"])
                rows = cast("list[dict[str, object]]", (tampered if row == "source_map" else receipt)[row])
                rows[0][field] = cast("int", rows[0][field]) + 1
                if row == "source_map":
                    source_map_digest = json_digest(rows)
                    for bound_record in (tampered, binding, receipt):
                        bound_record["source_map_sha256"] = source_map_digest
                else:
                    cast("dict[str, object]", tampered["lowering"])[row] = rows
                del binding["snapshot_sha256"]
                binding["snapshot_sha256"] = json_digest(tampered)
                snapshot.write_bytes(canonical_bytes(tampered))
                status, result = invoke(*arguments)
                ensure(
                    status == 1 and result.get("code") == "malformed-snapshot",
                    f"incorrect {row} {field} accepted after rebinding: {result.get('status')}",
                )

            snapshot.write_bytes(b'{"schema": 2, "schema": 2}')
            status, result = invoke(*arguments)
            ensure(status == 1 and result["code"] == "malformed-json", f"duplicate keys accepted: {result}")


def _retained_operation_origins() -> None:
    authored = MULTI_FEATURE_PROOF_SOURCE
    operation = b"checked_total.WrappingAdd(exact_sum)"
    start = authored.index(operation)
    span = [start, start + len(operation)]
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / "operations.hf"
        c_source = directory / "operations.c"
        snapshot = directory / "operations.json"
        source.write_bytes(authored)
        invoke = _invoke_lowering_cli
        status, _ = invoke("lower-sync", str(source), "--output", str(c_source))
        ensure(status == 0, "lower-sync refused the operations fixture")
        status, exported = invoke("inspect-lowering", str(source), "--output", str(snapshot))
        ensure(status == 0, "inspect-lowering refused the operations fixture")
        args = ("inspect-lowering", str(source), "--snapshot", str(snapshot), "--c-source", str(c_source))
        query = {"operation": "operation-receipts", "declaration": "CheckedCombine"}
        refused_compiler = AssertionError("retained operation query invoked a compiler stage")
        with (
            patch.object(parser, "cached_build", side_effect=refused_compiler),
            patch.object(elaborate, "elaborate", side_effect=refused_compiler),
            patch.object(sync_lowering, "lower_module", side_effect=refused_compiler),
        ):
            status, result = invoke(*args, "--query-json", json.dumps(query))
            ensure(status == 0, f"offline operation query failed: {result}")
            items = cast("list[dict[str, object]]", result["items"])
            wrapped = next(item for item in items if item["span"] == span)
            other = next(item for item in items if item["span"] != span)
            c_line = cast("int", wrapped["c_start_line"])
            statement = b"let doubled = " + operation + b";"
            origin_query = {"operation": "c-line-origin", "c_line": c_line}
            status, result = invoke(*args, "--query-json", json.dumps(origin_query))
            ensure(status == 0, f"offline operation source lookup failed: {result}")
            origins = cast("list[dict[str, object]]", result["items"])
            ensure(
                len(origins) == 1 and origins[0]["source_text"] == statement.decode("ascii")
                and wrapped in cast("list[dict[str, object]]", origins[0]["operation_receipts"]),
                f"incorrect enclosing operation origin: {origins}",
            )

            for changes in (
                {"declaration": "NarrowAndSum"},
                {key: other[key] for key in ("span", "source_line", "source_column")},
                {key: other[key] for key in ("c_start_line", "c_end_line")},
            ):
                rebound = copy.deepcopy(exported)
                binding = cast("dict[str, object]", rebound["binding"])
                receipt = cast("dict[str, object]", rebound["receipt"])
                operations = cast("list[dict[str, object]]", receipt["operation_receipts"])
                next(item for item in operations if item["span"] == span).update(changes)
                cast("dict[str, object]", rebound["lowering"])["operation_receipts"] = operations
                del binding["snapshot_sha256"]
                binding["snapshot_sha256"] = json_digest(rebound)
                snapshot.write_bytes(canonical_bytes(rebound))
                status, result = invoke(*args, "--query-json", json.dumps({**query, "snapshot": binding["snapshot_sha256"]}))
                ensure(
                    status == 1 and result["code"] == "malformed-snapshot"
                    and "operation receipt origins" in cast("str", result["message"]),
                    f"rehashed operation mutation accepted: {changes}, {result}",
                )


def _retained_inline_erasure() -> None:
    authored = MULTI_FEATURE_PROOF_SOURCE
    assertion = b"assert exact_sum == a + b;"
    start = authored.index(assertion)
    span = [start, start + len(assertion)]
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / "proofs.hf"
        c_source = directory / "proofs.c"
        snapshot_path = directory / "proofs.json"
        source.write_bytes(authored)
        status, _ = _invoke_lowering_cli("lower-sync", str(source), "--output", str(c_source))
        ensure(status == 0, "lower-sync refused the proof fixture")
        status, exported = _invoke_lowering_cli("inspect-lowering", str(source), "--output", str(snapshot_path))
        ensure(status == 0, "inspect-lowering refused the proof fixture")
        args = ("inspect-lowering", str(source), "--snapshot", str(snapshot_path), "--c-source", str(c_source))

        def query(operation: str, **selectors: object) -> tuple[int, dict[str, object]]:
            return _invoke_lowering_cli(*args, "--query-json", json.dumps({"operation": operation, **selectors}))

        refused_compiler = AssertionError("retained erasure query invoked a compiler stage")
        with (
            patch.object(parser, "cached_build", side_effect=refused_compiler),
            patch.object(elaborate, "elaborate", side_effect=refused_compiler),
            patch.object(sync_lowering, "lower_module", side_effect=refused_compiler),
        ):
            for operation, selectors in (
                ("erased-proofs", {"declaration": "CheckedCombine", "kind": "assert"}),
                ("source-to-c", {"source_offset": start}),
            ):
                status, result = query(operation, **selectors)
                items = cast("list[dict[str, object]]", result["items"])
                ensure(
                    status == 0 and len(items) == 1 and items[0]["source_span"] == span
                    and items[0]["declaration"] == "CheckedCombine"
                    and (items[0]["c_start_line"], items[0]["c_end_line"]) == (0, 0),
                    f"incorrect erased assertion for {operation}: {result}",
                )
            status, result = query("erased-proofs", declaration="LawZeroRight", kind="theorem")
            ensure(status == 0 and result["total"] == 1, f"standalone theorem did not survive: {result}")

            for change in ("missing-receipt", "missing-map", "wrong-owner", "wrong-kind", "duplicate"):
                rebound = copy.deepcopy(exported)
                binding = cast("dict[str, object]", rebound["binding"])
                receipt = cast("dict[str, object]", rebound["receipt"])
                proof_sites = cast("list[dict[str, object]]", receipt["erased_proof_sites"])
                proof = next(site for site in proof_sites if site["span"] == span)
                source_map = cast("list[dict[str, object]]", rebound["source_map"])
                origin = next(entry for entry in source_map if entry["source_span"] == span)
                match change:
                    case "missing-receipt":
                        proof_sites.remove(proof)
                    case "missing-map":
                        source_map.remove(origin)
                    case "wrong-owner":
                        proof["declaration"] = "NarrowAndSum"
                    case "wrong-kind":
                        proof["kind"] = "proof"
                    case "duplicate":
                        proof_sites.append(proof)
                        source_map.append(origin)
                cast("dict[str, object]", rebound["lowering"])["erased_proof_sites"] = proof_sites
                for section in (rebound, binding, receipt):
                    section["source_map_sha256"] = json_digest(source_map)
                del binding["snapshot_sha256"]
                binding["snapshot_sha256"] = json_digest(rebound)
                snapshot_path.write_bytes(canonical_bytes(rebound))
                status, result = query("erased-proofs", snapshot=binding["snapshot_sha256"])
                ensure(
                    status == 1 and result["code"] == "malformed-snapshot"
                    and "erased proof" in cast("str", result["message"]),
                    f"rehashed {change} snapshot did not reach the erasure check: {result.get('code')}",
                )


def _retained_toplevel_erasure() -> None:
    authored = b"""module ToplevelErasure;

public /* spec def */ definition Nat SpecBase(Nat a, Nat b) => a + b;

public /* main law */ theorem LawComm(Nat a, Nat b)
    ensures a + b == b + a
    proof
    {
        assert a + b == b + a;
    }

private /* helper */ lemma LemmaRefl(Nat x)
    ensures x == x
    proof
    {
        assert x == x;
    }

public u32 ExecAdd(u32 a, u32 b)
    requires a <= 100u32 && b <= 100u32
{
    return a.WrappingAdd(b);
}
"""
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / "toplevel_erasure.hf"
        c_source = directory / "toplevel_erasure.c"
        snapshot_path = directory / "toplevel_erasure.json"
        source.write_bytes(authored)
        status, _ = _invoke_lowering_cli("lower-sync", str(source), "--output", str(c_source))
        ensure(status == 0, "lower-sync refused the top-level erasure fixture")
        status, exported = _invoke_lowering_cli("inspect-lowering", str(source), "--output", str(snapshot_path))
        ensure(status == 0, "inspect-lowering refused the top-level erasure fixture")
        c_bytes = c_source.read_bytes()
        args = ("inspect-lowering", str(source), "--snapshot", str(snapshot_path), "--c-source", str(c_source))

        def query(operation: str, **selectors: object) -> tuple[int, dict[str, object]]:
            return _invoke_lowering_cli(*args, "--query-json", json.dumps({"operation": operation, **selectors}))

        def rehash(rebound: dict[str, object], new_c: bytes | None = None) -> str:
            binding = cast("dict[str, object]", rebound["binding"])
            receipt = cast("dict[str, object]", rebound["receipt"])
            cast("dict[str, object]", rebound["lowering"])["erased_proof_sites"] = receipt["erased_proof_sites"]
            source_map = cast("list[dict[str, object]]", rebound["source_map"])
            for section in (rebound, binding, receipt):
                section["source_map_sha256"] = json_digest(source_map)
            if new_c is not None:
                c_digest = sha256_bytes(new_c)
                for section in (rebound, binding, receipt):
                    section["lowered_c_sha256"] = c_digest
                c_source.write_bytes(new_c)
            else:
                c_source.write_bytes(c_bytes)
            del binding["snapshot_sha256"]
            digest = json_digest(rebound)
            binding["snapshot_sha256"] = digest
            snapshot_path.write_bytes(canonical_bytes(rebound))
            return digest

        refused_compiler = AssertionError("retained top-level erasure query invoked a compiler stage")
        with (
            patch.object(parser, "cached_build", side_effect=refused_compiler),
            patch.object(elaborate, "elaborate", side_effect=refused_compiler),
            patch.object(sync_lowering, "lower_module", side_effect=refused_compiler),
        ):
            status, result = query("erased-proofs")
            ensure(status == 0 and result["total"] == 3, f"expected 3 top-level erased proofs: {result}")
            items = cast("list[dict[str, object]]", result["items"])
            by_name = {cast("str", item["declaration"]): item for item in items}
            ensure(
                by_name["SpecBase"]["kind"] == "definition"
                and by_name["LawComm"]["kind"] == "theorem"
                and by_name["LemmaRefl"]["kind"] == "lemma",
                f"unexpected top-level erased proof kinds: {items}",
            )

            # A comment mentioning the erased theorem name in lowered C must still be accepted.
            commented_c = c_bytes + b"\n/* erased theorem LawComm */\n// static inline void LawComm(void);\n"
            rebound_comment = copy.deepcopy(exported)
            rebound_comment["c_line_count"] = len(commented_c.decode("utf-8").splitlines())
            comment_digest = rehash(rebound_comment, commented_c)
            status, result = query("erased-proofs", snapshot=comment_digest)
            ensure(
                status == 0 and result["total"] == 3,
                f"comment mentioning erased theorem in C was refused: {result}",
            )

            exec_sig = next(
                sig
                for sig in cast("list[dict[str, object]]", cast("dict[str, object]", exported["receipt"])["executable_signatures"])
                if sig["name"] == "ExecAdd"
            )
            exec_span = cast("list[int]", exec_sig["span"])
            exec_line = authored.count(b"\n", 0, exec_span[0]) + 1

            cases_spec: tuple[tuple[str, Callable[[dict[str, object], list[dict[str, object]]], bytes | None]], ...] = (
                (
                    "theorem-wrong-kind",
                    lambda _r, sites: (
                        next(s for s in sites if s["declaration"] == "LawComm").__setitem__("kind", "lemma"),
                        None,
                    )[1],
                ),
                (
                    "theorem-wrong-declaration",
                    lambda _r, sites: (
                        next(s for s in sites if s["declaration"] == "LawComm").__setitem__("declaration", "OtherLaw"),
                        None,
                    )[1],
                ),
                (
                    "duplicate-toplevel",
                    lambda _r, sites: (
                        sites.append(dict(next(s for s in sites if s["declaration"] == "LawComm"))),
                        None,
                    )[1],
                ),
                (
                    "span-points-at-executable",
                    lambda _r, sites: (
                        next(s for s in sites if s["declaration"] == "LawComm").update(
                            {"span": exec_span, "source_line": exec_line, "source_column": 1},
                        ),
                        None,
                    )[1],
                ),
                (
                    "declaration-collides-with-executable",
                    lambda _r, sites: (
                        next(s for s in sites if s["declaration"] == "LawComm").__setitem__("declaration", "ExecAdd"),
                        None,
                    )[1],
                ),
                (
                    "empty-span",
                    lambda _r, sites: (
                        next(s for s in sites if s["declaration"] == "LawComm").__setitem__(
                            "span",
                            [
                                cast("list[int]", next(s for s in sites if s["declaration"] == "LawComm")["span"])[0],
                                cast("list[int]", next(s for s in sites if s["declaration"] == "LawComm")["span"])[0],
                            ],
                        ),
                        None,
                    )[1],
                ),
                (
                    "definition-wrong-declaration",
                    lambda _r, sites: (
                        next(s for s in sites if s["declaration"] == "SpecBase").__setitem__("declaration", "OtherDef"),
                        None,
                    )[1],
                ),
                (
                    "definition-wrong-kind",
                    lambda _r, sites: (
                        next(s for s in sites if s["declaration"] == "SpecBase").__setitem__("kind", "theorem"),
                        None,
                    )[1],
                ),
                (
                    "tampered-c-header-emits-theorem",
                    lambda rebound, _sites: (
                        tampered_c := c_bytes + b"\nstatic inline void LawComm(void);\n",
                        rebound.__setitem__("c_line_count", len(tampered_c.decode("utf-8").splitlines())),
                        tampered_c,
                    )[2],
                ),
            )

            for label, mutate in cases_spec:
                rebound = copy.deepcopy(exported)
                receipt = cast("dict[str, object]", rebound["receipt"])
                sites = cast("list[dict[str, object]]", receipt["erased_proof_sites"])
                new_c = mutate(rebound, sites)
                digest = rehash(rebound, new_c)
                status, result = query("erased-proofs", snapshot=digest)
                ensure(
                    status == 1
                    and result["code"] == "malformed-snapshot"
                    and "erased proof" in cast("str", result["message"]),
                    f"rehashed {label} snapshot was not refused as malformed erased proof: {result}",
                )


def _retained_source_offset_query() -> None:
    statement = b"let exact_sum = a + b;"
    assertion = b"assert exact_sum == a + b;"
    supplementary = "\U0001f642"
    comment = f"/* café {supplementary} */".encode()
    authored = MULTI_FEATURE_PROOF_SOURCE.replace(
        b"    " + statement + b"\n    " + assertion, b"    " + statement + b" " + comment + b" " + assertion, 1,
    ).replace(b"\n", b"\r\n")
    statement_start, assertion_start = authored.index(statement), authored.index(assertion)
    source_line = authored.count(b"\r\n", 0, statement_start) + 1
    crlf_interior = authored.index(b"\r\n", assertion_start) + 1

    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / "offset.hf"
        c_path = directory / "offset.c"
        snapshot_path = directory / "offset.json"
        source.write_bytes(authored)
        status, _ = _invoke_lowering_cli("lower-sync", str(source), "--output", str(c_path))
        ensure(status == 0, "source offset fixture failed to lower")
        status, snapshot = _invoke_lowering_cli("inspect-lowering", str(source), "--output", str(snapshot_path))
        ensure(status == 0, "source offset fixture failed to export")
        c_bytes = c_path.read_bytes()
        c_lines = c_bytes.splitlines()
        binding = cast("dict[str, object]", snapshot["binding"])
        arguments = ("inspect-lowering", str(source), "--snapshot", str(snapshot_path), "--c-source", str(c_path))
        request = {"operation": "source-to-c", "snapshot": binding["snapshot_sha256"]}

        def query(**fields: object) -> tuple[int, dict[str, object]]:
            return _invoke_lowering_cli(*arguments, "--query-json", json.dumps({**request, **fields}))

        compiler_call = AssertionError("offline source offset query invoked a compiler stage")
        with (
            patch.object(parser, "cached_build", side_effect=compiler_call),
            patch.object(elaborate, "elaborate", side_effect=compiler_call),
            patch.object(sync_lowering, "lower_module", side_effect=compiler_call),
        ):
            status, result = query(source_offset=statement_start)
            items = cast("list[dict[str, object]]", result["items"])
            ensure(status == 0 and len(items) == 1, f"runtime offset: {result}")
            runtime = items[0]
            start, end = cast("list[int]", runtime["source_span"])
            c_start = cast("int", runtime["c_start_line"])
            c_end = cast("int", runtime["c_end_line"])
            ensure(
                authored[start:end] == statement and runtime["source_line"] == source_line
                and 0 < c_start <= c_end and b"exact_sum =" in b"\n".join(c_lines[c_start - 1:c_end]),
                f"incorrect runtime span or C assignment: {runtime}",
            )
            status, result = query(source_offset=assertion_start, line=source_line, declaration="CheckedCombine")
            items = cast("list[dict[str, object]]", result["items"])
            ensure(status == 0 and len(items) == 1, f"assertion offset: {result}")
            erased = items[0]
            proof_start, proof_end = cast("list[int]", erased["source_span"])
            ensure(
                authored[proof_start:proof_end] == assertion and erased["source_line"] == source_line
                and erased["rule_family"] == "erased_proof" and erased["c_start_line"] == erased["c_end_line"] == 0,
                f"incorrect erased proof span: {erased}",
            )
            status, result = query(line=source_line)
            ensure(status == 0 and result["items"] == [runtime, erased], f"line query changed: {result}")
            status, result = query(source_offset=assertion_start, line=source_line + 1)
            ensure(status == 0 and result["items"] == [], f"combined filters did not intersect: {result}")
            status, result = query(source_offset=authored.index(b"LawZeroRight"))
            items = cast("list[dict[str, object]]", result["items"])
            ensure(
                status == 0 and len(items) == 1 and items[0]["declaration"] == "LawZeroRight"
                and items[0]["rule_family"] == "erased_proof" and items[0]["c_function"] is None,
                f"erased theorem missing at authored offset: {result}",
            )
            for offset in (end, authored.index(comment), len(authored)):
                status, result = query(source_offset=offset)
                ensure(status == 0 and result["items"] == [], f"unmapped offset {offset}: {result}")
            utf8_interior = authored.index(supplementary.encode()) + 1
            for offset in (None, True, -1, len(authored) + 1, utf8_interior, crlf_interior):
                status, result = query(source_offset=offset)
                ensure(status == 1 and result["code"] == "invalid-source-offset", f"invalid offset {offset}: {result}")

            status, result = query(source_offset=statement_start, snapshot="0" * 64)
            ensure(status == 1 and result["code"] == "stale-snapshot", str(result))
            for path, original in ((source, authored), (c_path, c_bytes)):
                path.write_bytes(original + b"\n")
                status, result = query(source_offset=statement_start)
                ensure(status == 1 and result["code"] == "stale-input", str(result))
                path.write_bytes(original)

            source_map = cast("list[dict[str, object]]", snapshot["source_map"])
            row = next(row for row in source_map if row["source_span"] == runtime["source_span"])
            row["source_span"] = [start, crlf_interior]
            for section in (snapshot, binding, cast("dict[str, object]", snapshot["receipt"])):
                section["source_map_sha256"] = json_digest(source_map)
            del binding["snapshot_sha256"]
            binding["snapshot_sha256"] = json_digest(snapshot)
            snapshot_path.write_bytes(canonical_bytes(snapshot))
            status, result = query(source_offset=statement_start, snapshot=binding["snapshot_sha256"])
            ensure(status == 1 and result["code"] == "malformed-snapshot", str(result))


def _retained_lowering_call_queries() -> None:
    invoke = _invoke_lowering_cli
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        fixtures = (
            (ROOT / first_slice.EXAMPLE, "resolved-calls", "PrepareAndValidatePacket", "CopyPacketToDst"),
            (
                TOOLS / "tests" / "fixtures" / "compound-receiver-view.hf",
                "two-phase-calls", "ReadBeforeActivation", "hf_method_Buffer__SetBoth",
            ),
        )
        for source, operation, caller, callee in fixtures:
            c_source = directory / f"{source.stem}.c"
            snapshot = directory / f"{source.stem}.json"
            status, _ = invoke("lower-sync", str(source), "--output", str(c_source))
            ensure(status == 0, f"lowering failed for {source}")
            status, exported = invoke("inspect-lowering", str(source), "--output", str(snapshot))
            ensure(status == 0, f"inspection export failed for {source}")
            binding = cast("dict[str, object]", exported["binding"])
            request = {"schema": 2, "snapshot": binding["snapshot_sha256"], "operation": operation, "caller": caller}
            arguments = ("inspect-lowering", str(source), "--snapshot", str(snapshot), "--c-source", str(c_source))
            refused_compiler = AssertionError("offline call inspection invoked a compiler stage")
            with (
                patch.object(parser, "cached_build", side_effect=refused_compiler),
                patch.object(elaborate, "elaborate", side_effect=refused_compiler),
                patch.object(sync_lowering, "lower_module", side_effect=refused_compiler),
            ):
                status, result = invoke(*arguments, "--query-json", json.dumps({**request, "callee": callee}))
                items = cast("list[dict[str, object]]", result["items"])
                ensure(status == 0 and len(items) == 1 and result["complete"] is True, f"call not found: {result}")
                call = items[0]
                c_start = cast("int", call["c_start_line"])
                c_end = cast("int", call["c_end_line"])
                c_region = "\n".join(c_source.read_text(encoding="utf-8").splitlines()[c_start - 1:c_end])
                ensure(f"{callee}(" in c_region, f"wrong C call range: {c_region}")

                if operation == "resolved-calls":
                    start, end = cast("list[int]", call["callee_span"])
                    ensure(
                        call["source_text"] == "CopyPacketToDst(ref dst, in pkt, payloadLen)"
                        and source.read_bytes()[start:end].startswith(b"private Unit CopyPacketToDst("),
                        f"wrong resolved runtime call: {call}",
                    )
                    row_key, changes = "resolved_calls", {"callee_span": [0, 1]}
                else:
                    ensure(
                        call["source_text"] == "buf.SetBoth(buf.Total())"
                        and call["receiver_expr"] == "buf"
                        and call["method"] == "SetBoth"
                        and call["mode"] == "ref"
                        and call["field_path"] == ["Left", "Right"]
                        and c_region.index("_hf_recv_0 = buf;") < c_region.index("hf_method_Buffer__Total(")
                        < c_region.index("hf_method_Buffer__SetBoth("),
                        f"wrong receiver or evaluation order: {call}, {c_region}",
                    )
                    status, result = invoke(*arguments, "--query-json", json.dumps({**request, "limit": 1}))
                    ensure(
                        status == 0 and result["status"] == "partial" and result["total"] == 2,
                        f"nested receiver call truncation not reported: {result}",
                    )
                    status, result = invoke(
                        *arguments, "--query-json", json.dumps({"operation": "source-to-c", "declaration": callee}),
                    )
                    method_sites = cast("list[dict[str, object]]", result["items"])
                    ensure(
                        status == 0 and any(site["c_function"] == callee for site in method_sites),
                        f"generated method lost its statement origins: {result}",
                    )
                    row_key, changes = "two_phase_calls", {"caller": "UnrelatedCaller", "callee": "UnrelatedMethod"}

                status, result = invoke(*arguments, "--query-json", json.dumps({**request, "callee": 3}))
                ensure(status == 1 and result["code"] == "malformed-request", f"invalid call filter accepted: {result}")
                status, result = invoke(*arguments, "--query-json", json.dumps({**request, "snapshot": "0" * 64}))
                ensure(status == 1 and result["code"] == "stale-snapshot", f"foreign snapshot accepted: {result}")

                for field, replacement in changes.items():
                    tampered = copy.deepcopy(exported)
                    receipt = cast("dict[str, object]", tampered["receipt"])
                    rows = cast("list[dict[str, object]]", receipt[row_key])
                    row = next(row for row in rows if row["caller"] == caller and row["callee"] == callee)
                    row[field] = replacement
                    if row_key == "resolved_calls":
                        cast("dict[str, object]", tampered["lowering"])[row_key] = rows
                    tampered_binding = cast("dict[str, object]", tampered["binding"])
                    del tampered_binding["snapshot_sha256"]
                    tampered_binding["snapshot_sha256"] = json_digest(tampered)
                    snapshot.write_bytes(canonical_bytes(tampered))
                    status, result = invoke(*arguments)
                    ensure(
                        status == 1 and result["code"] == "malformed-snapshot",
                        f"inconsistent call {field} accepted: {result}",
                    )

                original_lines = c_source.read_text(encoding="utf-8").splitlines(keepends=True)
                call_line, = (
                    index for index in range(c_start - 1, c_end) if f"{callee}(" in original_lines[index]
                )
                for previous_suffix, call_site, expected_status in (
                    ("", f"    extern void {callee}(void);\n", 1),
                    ("", f"    other.{callee}();\n", 1),
                    ("", f"    (void)0; // {callee}(\n", 1),
                    ("", f"    (void)0; /* {callee}( */\n", 1),
                    ("", f'    (void)"escaped \\" {callee}(";\n', 1),
                    ("", f"    (void)'{callee}(';\n", 1),
                    (" // \\", f"    {callee}(\n", 1),
                    (" /\\", f"* {callee}( */\n", 1),
                    (" /* \\", f"    */ {original_lines[call_line].lstrip()}", 0),
                ):
                    changed_lines = original_lines.copy()
                    if previous_suffix:
                        previous_line = changed_lines[call_line - 1].removesuffix("\n")
                        changed_lines[call_line - 1] = f"{previous_line}{previous_suffix}\n"
                    changed_lines[call_line] = call_site
                    changed_c = "".join(changed_lines).encode("utf-8")
                    c_source.write_bytes(changed_c)
                    rebound = copy.deepcopy(exported)
                    rebound_binding = cast("dict[str, object]", rebound["binding"])
                    changed_digest = sha256_bytes(changed_c)
                    for section in (rebound, rebound_binding, cast("dict[str, object]", rebound["receipt"])):
                        section["lowered_c_sha256"] = changed_digest
                    del rebound_binding["snapshot_sha256"]
                    rebound_binding["snapshot_sha256"] = json_digest(rebound)
                    snapshot.write_bytes(canonical_bytes(rebound))
                    status, response = invoke(
                        *arguments, "--query-json", json.dumps({"operation": operation, "caller": caller, "callee": callee}),
                    )
                    ensure(
                        status == expected_status,
                        f"unexpected call verification for {(previous_suffix + call_site).strip()}: "
                        f"{status}, {response.get('code')}, {response.get('message')}",
                    )
                    if status:
                        ensure(
                            response["code"] == "malformed-snapshot"
                            and "lowered calls disagree" in cast("str", response["message"]),
                            f"wrong call-site refusal: {response.get('message')}",
                        )
                    else:
                        ensure(response["items"] == [call], "continued comment changed the reported call")


def _retained_lowering_distinct_calls() -> None:
    invoke = _invoke_lowering_cli
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / "distinct-calls.hf"
        source.write_bytes(b"""module DistinctCalls;

public record Buffer(byte Value) {
    public view Payload = Value;

    public byte Combine(in this.Payload, byte value) {
        return this.Value.WrappingAdd(value);
    }
}

private Unit Touch(ref Buffer buf, byte value) {
    buf.Value = value;
}

public byte CallBoth(ref Buffer buf) {
    Touch(ref buf, 1u8);
    Touch(ref buf, 2u8);
    return buf.Combine(buf.Combine(3u8));
}
""")
        c_source = directory / "distinct-calls.c"
        snapshot = directory / "distinct-calls.json"
        status, _ = invoke("lower-sync", str(source), "--output", str(c_source))
        ensure(status == 0, "lowering refused the distinct call fixture")
        status, exported = invoke("inspect-lowering", str(source), "--output", str(snapshot))
        ensure(status == 0, "inspection export refused the distinct call fixture")
        arguments = ("inspect-lowering", str(source), "--snapshot", str(snapshot), "--c-source", str(c_source))
        refused_compiler = AssertionError("offline call inspection invoked a compiler stage")
        with (
            patch.object(parser, "cached_build", side_effect=refused_compiler),
            patch.object(elaborate, "elaborate", side_effect=refused_compiler),
            patch.object(sync_lowering, "lower_module", side_effect=refused_compiler),
        ):
            for operation, callee in (("resolved-calls", "Touch"), ("two-phase-calls", "hf_method_Buffer__Combine")):
                status, result = invoke(*arguments, "--query-json", json.dumps({"operation": operation, "callee": callee}))
                ensure(status == 0 and result["total"] == 2, f"distinct calls to {callee} were lost: {result}")

            duplicated = copy.deepcopy(exported)
            receipt = cast("dict[str, object]", duplicated["receipt"])
            direct = cast("list[dict[str, object]]", receipt["resolved_calls"])
            direct.append(dict(direct[0]))
            cast("dict[str, object]", duplicated["lowering"])["resolved_calls"] = direct
            binding = cast("dict[str, object]", duplicated["binding"])
            del binding["snapshot_sha256"]
            binding["snapshot_sha256"] = json_digest(duplicated)
            snapshot.write_bytes(canonical_bytes(duplicated))
            status, result = invoke(*arguments)
            ensure(
                status == 1 and result["code"] == "malformed-snapshot" and "lowered calls disagree" in str(result["message"]),
                f"duplicated statement call was accepted: {result}",
            )

            skipped_outer = copy.deepcopy(exported)
            receipt = cast("dict[str, object]", skipped_outer["receipt"])
            receiver = cast("list[dict[str, object]]", receipt["two_phase_calls"])
            outer = max(receiver, key=lambda call: cast("int", call["c_end_line"]))
            lines = c_source.read_bytes().splitlines(keepends=True)
            outer_line = cast("int", outer["c_end_line"]) - 1
            ensure(b"hf_method_Buffer__Combine(" in lines[outer_line], "outer call was not on the final receiver line")
            lines[outer_line] = b"    (void)0;\n"
            changed_c = b"".join(lines)
            c_source.write_bytes(changed_c)
            binding = cast("dict[str, object]", skipped_outer["binding"])
            for section in (skipped_outer, binding, receipt):
                section["lowered_c_sha256"] = sha256_bytes(changed_c)
            del binding["snapshot_sha256"]
            binding["snapshot_sha256"] = json_digest(skipped_outer)
            snapshot.write_bytes(canonical_bytes(skipped_outer))
            status, result = invoke(*arguments, "--query-json", json.dumps({"operation": "two-phase-calls"}))
            ensure(
                status == 1 and result["code"] == "malformed-snapshot" and "lowered calls disagree" in str(result["message"]),
                f"one C call supplied two nested receiver sites: {result}",
            )


def _retained_c_signatures() -> None:
    source = ROOT / first_slice.EXAMPLE
    name = "PrepareAndValidatePacket"
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        c_path = directory / "packet.c"
        snapshot_path = directory / "packet.json"
        status, _ = _invoke_lowering_cli("lower-sync", str(source), "--output", str(c_path))
        ensure(status == 0, "packet lowering failed")
        status, exported = _invoke_lowering_cli("inspect-lowering", str(source), "--output", str(snapshot_path))
        ensure(status == 0, "packet snapshot export failed")
        binding = cast("dict[str, object]", exported["binding"])
        request = {"operation": "c-signatures", "snapshot": binding["snapshot_sha256"]}
        arguments = ("inspect-lowering", str(source), "--snapshot", str(snapshot_path), "--c-source", str(c_path))
        compiler_call = AssertionError("offline C signature query invoked a compiler stage")
        with (
            patch.object(parser, "cached_build", side_effect=compiler_call),
            patch.object(elaborate, "elaborate", side_effect=compiler_call),
            patch.object(sync_lowering, "lower_module", side_effect=compiler_call),
        ):
            status, response = _invoke_lowering_cli(*arguments, "--query-json", json.dumps({**request, "declaration": name}))
            items = cast("list[dict[str, object]]", response["items"])
            ensure(status == 0 and len(items) == 1 and response["complete"] is True, f"missing C signature: {response}")
            item = items[0]
            start, end = cast("list[int]", item["source_span"])
            span = source.read_bytes()[start:end]
            ensure(span.startswith(b"public Result<ValidatedPacket<'dst>, ValidationError> PrepareAndValidatePacket"), str(span))
            c_bytes = c_path.read_bytes()
            c_lines = c_bytes.decode("utf-8").splitlines()
            prototype = cast("int", item["c_prototype_line"])
            definition = cast("int", item["c_definition_line"])
            signature = (
                "static inline void PrepareAndValidatePacket(unsigned char *backing, "
                "struct holdfast_result_ValidatedPacket__ValidationError *out, "
                "struct holdfast_span_byte *dst, struct holdfast_span_byte *pkt)"
            )
            ensure(
                prototype < definition and item["c_signature"] == signature
                and c_lines[prototype - 1] == f"{signature};" and c_lines[definition - 1] == f"{signature} {{",
                f"incorrect C header: {item}",
            )
            authored = cast("dict[str, object]", item["source_signature"])
            ensure(
                authored["parameters"] == [["dst", "Span"], ["pkt", "Span"]],
                f"unexpected runtime parameter inventory: {authored}",
            )

            status, response = _invoke_lowering_cli(*arguments, "--query-json", json.dumps({**request, "limit": 1}))
            ensure(status == 0 and response["status"] == "partial" and response["total"] == 5, str(response))
            status, response = _invoke_lowering_cli(
                *arguments, "--query-json", json.dumps({**request, "declaration": "SpecPacketOutcome"}),
            )
            ensure(status == 0 and response["items"] == [], f"erased declaration had a C signature: {response}")
            status, response = _invoke_lowering_cli(
                *arguments, "--query-json", json.dumps({**request, "declaration": 4}),
            )
            ensure(status == 1 and response["code"] == "malformed-request", str(response))

            mutated_c = c_bytes.replace(f"{signature};".encode(), f"{signature.replace('backing', 'backing_mutated')};".encode(), 1)
            c_path.write_bytes(mutated_c)
            status, response = _invoke_lowering_cli(*arguments, "--query-json", json.dumps(request))
            ensure(status == 1 and response["code"] == "stale-input", str(response))
            rebound = copy.deepcopy(exported)
            rebound_binding = cast("dict[str, object]", rebound["binding"])
            new_c_digest = sha256_bytes(mutated_c)
            for section in (rebound, rebound_binding, cast("dict[str, object]", rebound["receipt"])):
                section["lowered_c_sha256"] = new_c_digest
            del rebound_binding["snapshot_sha256"]
            rebound_binding["snapshot_sha256"] = json_digest(rebound)
            snapshot_path.write_bytes(canonical_bytes(rebound))
            status, response = _invoke_lowering_cli(*arguments, "--query-json", json.dumps({"operation": "c-signatures"}))
            ensure(
                status == 1 and response["code"] == "malformed-snapshot" and name in cast("str", response["message"]),
                f"mismatched C prototype survived rebinding: {response}",
            )

        c_path.write_bytes(c_bytes)
        caller = directory / "caller.c"
        caller.write_text(
            '#include "packet.c"\n'
            'typedef void (*PacketAbi)(unsigned char *, struct holdfast_result_ValidatedPacket__ValidationError *,\n'
            '                          struct holdfast_span_byte *, struct holdfast_span_byte *);\n'
            '_Static_assert(_Generic(&PrepareAndValidatePacket, PacketAbi: 1, default: 0), "packet ABI");\n',
            encoding="utf-8",
        )
        subprocess.run(["cc", "-std=c11", "-Werror", "-fsyntax-only", str(caller)], check=True, timeout=30)


def _retained_c_function_at() -> None:
    authored = b"""module FunctionLookup;

public u32 Select(bool clear, u32 value)
{
    if (clear) { return 0u32; }
    return value;
}

public u32 Increment(u32 value) => value.WrappingAdd(1u32);
"""
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / "lookup.hf"
        c_path = directory / "lookup.c"
        snapshot_path = directory / "lookup.json"
        source.write_bytes(authored)
        status, _ = _invoke_lowering_cli("lower-sync", str(source), "--output", str(c_path))
        ensure(status == 0, "function lookup fixture failed to lower")
        status, exported = _invoke_lowering_cli("inspect-lowering", str(source), "--output", str(snapshot_path))
        ensure(status == 0, "function lookup fixture failed to export")
        c_bytes = c_path.read_bytes()
        c_lines = c_bytes.decode("utf-8").splitlines()
        prototype = next(number for number, line in enumerate(c_lines, 1) if " Select(" in line and line.endswith(";"))
        definition = next(number for number, line in enumerate(c_lines, 1) if " Select(" in line and line.endswith("{"))
        nested_close = c_lines.index("    }", definition) + 1
        closing = c_lines.index("}", nested_close) + 1
        following = next(number for number, line in enumerate(c_lines, 1) if " Increment(" in line and line.endswith("{"))
        binding = cast("dict[str, object]", exported["binding"])
        arguments = ("inspect-lowering", str(source), "--snapshot", str(snapshot_path), "--c-source", str(c_path))
        request = {"schema": 2, "snapshot": binding["snapshot_sha256"], "operation": "c-function-at"}

        def query(**fields: object) -> tuple[int, dict[str, object]]:
            return _invoke_lowering_cli(*arguments, "--query-json", json.dumps({**request, **fields}))

        compiler_call = AssertionError("offline C function lookup invoked a compiler stage")
        with (
            patch.object(parser, "cached_build", side_effect=compiler_call),
            patch.object(elaborate, "elaborate", side_effect=compiler_call),
            patch.object(sync_lowering, "lower_module", side_effect=compiler_call),
        ):
            status, result = _invoke_lowering_cli(*arguments)
            ensure(status == 0 and result == exported, f"valid retained snapshot refused: {result}")
            for c_line, site in ((prototype, "prototype"), (definition, "definition"), (nested_close, "definition"),
                                 (closing, "definition")):
                status, result = query(c_line=c_line)
                matches = cast("list[dict[str, object]]", result["items"])
                ensure(status == 0 and result["complete"] is True and len(matches) == 1, str(result))
                match = matches[0]
                start, end = cast("list[int]", match["source_span"])
                ensure(
                    match["declaration"] == "Select" and match["c_site"] == site
                    and match["c_prototype_line"] == prototype and match["c_definition_line"] == definition
                    and match["c_definition_end_line"] == closing and match["c_text"] == c_lines[c_line - 1]
                    and authored[start:end] == b"public u32 Select(bool clear, u32 value)\n"
                    b"{\n    if (clear) { return 0u32; }\n    return value;\n}",
                    f"incorrect function context for line {c_line}: {match}",
                )

            status, result = query(c_line=closing, operation="c-line-origin")
            ensure(status == 0 and result["items"] == [], f"closing line unexpectedly had a statement: {result}")
            for c_line in (1, closing + 1):
                status, result = query(c_line=c_line)
                ensure(status == 0 and result["items"] == [], f"nonfunction line {c_line} was assigned: {result}")
            status, result = query(c_line=following)
            matches = cast("list[dict[str, object]]", result["items"])
            ensure(status == 0 and len(matches) == 1 and matches[0]["declaration"] == "Increment", str(result))

            for bad_line in (None, True, 0, len(c_lines) + 1):
                status, result = query(c_line=bad_line)
                ensure(status == 1 and result["code"] == "invalid-c-line", str(result))
            status, result = query(c_line=closing, snapshot="0" * 64)
            ensure(status == 1 and result["code"] == "stale-snapshot", str(result))
            source.write_bytes(authored + b"\n")
            status, result = query(c_line=closing)
            ensure(status == 1 and result["code"] == "stale-input", str(result))
            source.write_bytes(authored)

            ensure(c_lines[prototype - 2] == c_lines[definition - 2] == c_lines[closing] == "", "missing C layout gaps")
            for changes, message in (
                ({closing - 1: "    return 1 + ;"}, "invalid C syntax"),
                ({closing: "    }"}, "closing line"),
                ({prototype - 1: "/*", definition - 1: "*/"}, "C prototype and definition disagree"),
                ({definition - 1: "/*", closing + 1: "*/"}, "C prototype and definition disagree"),
                ({definition - 1: "// \\"}, "C prototype and definition disagree"),
                ({closing - 1: "    /*", closing + 1: "*/"}, "closing line"),
            ):
                changed_lines = c_lines.copy()
                for line, replacement in changes.items():
                    changed_lines[line - 1] = replacement
                changed_c = ("\n".join(changed_lines) + "\n").encode("utf-8")
                c_path.write_bytes(changed_c)
                status, result = query(c_line=closing)
                ensure(status == 1 and result["code"] == "stale-input", str(result))
                rebound = copy.deepcopy(exported)
                rebound_binding = cast("dict[str, object]", rebound["binding"])
                for section in (rebound, rebound_binding, cast("dict[str, object]", rebound["receipt"])):
                    section["lowered_c_sha256"] = sha256_bytes(changed_c)
                del rebound_binding["snapshot_sha256"]
                rebound_binding["snapshot_sha256"] = json_digest(rebound)
                snapshot_path.write_bytes(canonical_bytes(rebound))
                for request_fields in (None, {"operation": "c-signatures"}, {"c_line": closing}):
                    if request_fields is None:
                        status, result = _invoke_lowering_cli(*arguments)
                    else:
                        status, result = query(**request_fields, snapshot=rebound_binding["snapshot_sha256"])
                    ensure(
                        status == 1 and result["code"] == "malformed-snapshot"
                        and message in cast("str", result["message"]),
                        f"inconsistent C function verdict for {changes}, {request_fields}: "
                        f"{status}, {result.get('code')}, {result.get('message')}",
                    )
                snapshot_path.write_bytes(canonical_bytes(exported))

            c_path.write_bytes(c_bytes)
            for changes, message in (
                ({"c_start_line": following + 1, "c_end_line": following + 1}, "outside the definition of Select"),
                ({"declaration": "MissingOwner"}, "C prototype and definition disagree for MissingOwner"),
                (
                    {"declaration": "Increment", "c_start_line": following + 1, "c_end_line": following + 1},
                    "source-map sites disagree with authored declaration of Increment",
                ),
            ):
                rebound = copy.deepcopy(exported)
                rebound_binding = cast("dict[str, object]", rebound["binding"])
                source_map = cast("list[dict[str, object]]", rebound["source_map"])
                row = next(row for row in source_map if row["declaration"] == "Select" and row["rule_family"] == "branch")
                row.update(changes)
                for section in (rebound, rebound_binding, cast("dict[str, object]", rebound["receipt"])):
                    section["source_map_sha256"] = json_digest(source_map)
                del rebound_binding["snapshot_sha256"]
                rebound_binding["snapshot_sha256"] = json_digest(rebound)
                snapshot_path.write_bytes(canonical_bytes(rebound))

                for request_fields in (
                    None,
                    {"operation": "source-to-c", "declaration": "Select"},
                    {"operation": "c-line-origin", "c_line": following + 1},
                    {"operation": "c-function-at", "c_line": closing},
                ):
                    selectors = () if request_fields is None else (
                        "--query-json", json.dumps({**request_fields, "snapshot": rebound_binding["snapshot_sha256"]}),
                    )
                    status, result = _invoke_lowering_cli(*arguments, *selectors)
                    ensure(
                        status == 1 and result["code"] == "malformed-snapshot"
                        and message in cast("str", result["message"]),
                        f"inconsistent ownership accepted for {request_fields}: {result}",
                    )


def cases() -> list[Case]:
    return [
        Case("sync-dwarf-replay-checked-control-and-source-origins", _replay_sync_dwarf, lane="toolchain"),
        Case("lowering-indexed-source-binding", _indexed_lowering, lane="toolchain"),
        Case(
            "sync-dwarf-first-slice-and-multifeature-readelf",
            _sync_dwarf_first_slice_and_multifeature,
            lane="toolchain",
        ),
        Case(
            "sync-dwarf-stale-image-malformed-and-shf-alloc-refusals",
            _sync_dwarf_refusal_controls,
            lane="toolchain",
        ),
        Case(
            "lowering-inspection-all-views-and-stale-refusals",
            _lowering_inspection_queries_and_refusals,
            lane="toolchain",
        ),
        Case("lowering-inspection-retained-cli", _retained_lowering_inspection_cli, lane="toolchain"),
        Case("lowering-inspection-retained-operation-origins", _retained_operation_origins, lane="toolchain"),
        Case("lowering-inspection-retained-inline-erasure", _retained_inline_erasure, lane="toolchain"),
        Case("lowering-inspection-retained-toplevel-erasure", _retained_toplevel_erasure, lane="toolchain"),
        Case("lowering-inspection-retained-source-offset", _retained_source_offset_query, lane="toolchain"),
        Case("lowering-inspection-retained-calls", _retained_lowering_call_queries, lane="toolchain"),
        Case("lowering-inspection-distinct-call-sites", _retained_lowering_distinct_calls, lane="toolchain"),
        Case("lowering-inspection-retained-c-signatures", _retained_c_signatures, lane="toolchain"),
        Case("lowering-inspection-retained-c-function-at", _retained_c_function_at, lane="toolchain"),
    ]
