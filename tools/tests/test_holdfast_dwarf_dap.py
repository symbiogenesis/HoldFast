# SPDX-License-Identifier: Apache-2.0
"""Behavioral and adversarial controls for exact-image DWARF v4 sidecars and read-only Sail DAP."""

import hashlib
import json
import shutil
import struct
import subprocess
import sys
import tempfile
from collections.abc import Callable
from io import BytesIO
from pathlib import Path
from typing import cast

from cheriasm import image
from tests.harness import TOOLS, Case, ensure, raises
from toolchain import dap_server, dwarf_debug, env
from toolchain.dap_server import DapClient, DapServer
from toolchain.protocol_json import FrameError

INDEPENDENT_CASES = True

def _line_matching(source: str, text: str) -> int:
    matches = [num for num, row in enumerate(source.splitlines(), 1) if row.strip() == text]
    ensure(len(matches) == 1, f"expected unique source line matching {text!r}, got {matches}")
    return matches[0]


def _refusal(action: Callable[[], object], expected_fragment: str) -> None:
    with raises(ValueError) as caught:
        action()
    ensure(
        expected_fragment in str(caught.exception),
        f"expected refusal containing {expected_fragment!r}, got {caught.exception!r}",
    )


def _rewrite_elf_section(elf_bytes: bytes, section_name: str, new_data: bytes, *,
                         new_flags: int | None = None) -> bytes:
    """Copy an ELF64 sidecar with one section's payload and optionally flags changed."""
    e_shoff = struct.unpack_from("<Q", elf_bytes, 40)[0]
    e_shnum, e_shstrndx = struct.unpack_from("<HH", elf_bytes, 60)
    _, _, _, _, str_off, str_size, *_ = struct.unpack_from(
        "<IIQQQQIIQQ", elf_bytes, e_shoff + e_shstrndx * image.SHDR_SIZE
    )
    shstrtab = elf_bytes[str_off:str_off + str_size]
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
        out[target_off:target_off + len(new_data)] = new_data
    else:
        new_offset = len(out)
        out += new_data
        struct.pack_into("<Q", out, hdr_off + 24, new_offset)
    struct.pack_into("<Q", out, hdr_off + 32, len(new_data))
    if new_flags is not None:
        struct.pack_into("<Q", out, hdr_off + 8, new_flags)
    return bytes(out)


def _rebind_sidecar_manifest(bundle: dwarf_debug.DwarfBundle, sidecar_bytes: bytes) -> None:
    """Update the digest with mutated sidecar bytes to reach the DWARF parser."""
    bundle.sidecar_path.write_bytes(sidecar_bytes)
    manifest = json.loads(bundle.manifest_path.read_text(encoding="utf-8"))
    manifest["sidecar"]["size"] = len(sidecar_bytes)
    manifest["sidecar"]["sha256"] = hashlib.sha256(sidecar_bytes).hexdigest()
    bundle.manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def _assert_adversarial_dwarf_refusals(control: str, *, readelf_path: Path | None) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)

        # 1. 1-byte modified executable ELF.
        b1 = dwarf_debug.emit_packet_debug_bundle(control, root / "mod_exe")
        exe_mut = bytearray(b1.executable_path.read_bytes())
        exe_mut[-1] ^= 0x01
        b1.executable_path.write_bytes(bytes(exe_mut))
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b1.sidecar_path, b1.manifest_path, b1.executable_path, readelf_path=readelf_path
            ),
            "executable ELF bytes do not match",
        )

        # 2. Mismatched source digest.
        b2 = dwarf_debug.emit_packet_debug_bundle(control, root / "mod_src")
        src_mut = b2.source_path.read_bytes() + b" "
        b2.source_path.write_bytes(src_mut)
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b2.sidecar_path, b2.manifest_path, b2.executable_path, readelf_path=readelf_path
            ),
            "assembly source does not match",
        )

        # 3. Truncated .debug_info and truncated .debug_line.
        b3 = dwarf_debug.emit_packet_debug_bundle(control, root / "trunc_info")
        _, _, secs = dwarf_debug._parse_elf_sections(b3.sidecar_path.read_bytes(), "sidecar")
        orig_dbg = b3.sidecar_path.read_bytes()
        trunc_info = _rewrite_elf_section(orig_dbg, ".debug_info", secs[".debug_info"].data[:-5])
        _rebind_sidecar_manifest(b3, trunc_info)
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b3.sidecar_path, b3.manifest_path, b3.executable_path, readelf_path=readelf_path
            ),
            "unit_length",
        )

        b4 = dwarf_debug.emit_packet_debug_bundle(control, root / "trunc_line")
        trunc_line = _rewrite_elf_section(
            orig_dbg, ".debug_line", secs[".debug_line"].data[:-4]
        )
        _rebind_sidecar_manifest(b4, trunc_line)
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b4.sidecar_path, b4.manifest_path, b4.executable_path, readelf_path=readelf_path
            ),
            "unit_length",
        )

        # 4. Bad DWARF version header in .debug_info and .debug_line.
        b5 = dwarf_debug.emit_packet_debug_bundle(control, root / "bad_ver_info")
        info_ver = bytearray(secs[".debug_info"].data)
        struct.pack_into("<H", info_ver, 4, 9)
        _rebind_sidecar_manifest(b5, _rewrite_elf_section(orig_dbg, ".debug_info", bytes(info_ver)))
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b5.sidecar_path, b5.manifest_path, b5.executable_path, readelf_path=readelf_path
            ),
            "DWARF version",
        )

        b6 = dwarf_debug.emit_packet_debug_bundle(control, root / "bad_ver_line")
        line_ver = bytearray(secs[".debug_line"].data)
        struct.pack_into("<H", line_ver, 4, 5)
        _rebind_sidecar_manifest(b6, _rewrite_elf_section(orig_dbg, ".debug_line", bytes(line_ver)))
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b6.sidecar_path, b6.manifest_path, b6.executable_path, readelf_path=readelf_path
            ),
            "DWARF version",
        )

        # 5. Out-of-.text PC in .debug_line and .debug_frame.
        b7 = dwarf_debug.emit_packet_debug_bundle(control, root / "bad_pc_line")
        line_bad_pc = bytearray(secs[".debug_line"].data)
        # First DW_LNE_set_address payload immediately follows the header + 3-byte extended prefix.
        header_len = struct.unpack_from("<I", line_bad_pc, 6)[0]
        set_addr_off = 10 + header_len + 3
        struct.pack_into("<Q", line_bad_pc, set_addr_off, 0x9000_0000)
        _rebind_sidecar_manifest(b7, _rewrite_elf_section(orig_dbg, ".debug_line", bytes(line_bad_pc)))
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b7.sidecar_path, b7.manifest_path, b7.executable_path, readelf_path=readelf_path
            ),
            "outside .text",
        )

        b8 = dwarf_debug.emit_packet_debug_bundle(control, root / "bad_pc_frame")
        frame_bad = bytearray(secs[".debug_frame"].data)
        cie_len = struct.unpack_from("<I", frame_bad, 0)[0]
        first_fde_off = 4 + cie_len
        struct.pack_into("<Q", frame_bad, first_fde_off + 8, 0x9000_0000)
        _rebind_sidecar_manifest(b8, _rewrite_elf_section(orig_dbg, ".debug_frame", bytes(frame_bad)))
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b8.sidecar_path, b8.manifest_path, b8.executable_path, readelf_path=readelf_path
            ),
            "outside .text",
        )

        # 6. SHF_ALLOC set on .debug_info (violates R-13-010c) and mismatched build-id.
        b9 = dwarf_debug.emit_packet_debug_bundle(control, root / "alloc_dbg")
        _rebind_sidecar_manifest(
            b9,
            _rewrite_elf_section(orig_dbg, ".debug_info", secs[".debug_info"].data, new_flags=image.SHF_ALLOC),
        )
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b9.sidecar_path, b9.manifest_path, b9.executable_path, readelf_path=readelf_path
            ),
            "SHF_ALLOC",
        )

        b10 = dwarf_debug.emit_packet_debug_bundle(control, root / "bad_build_id")
        note_mut = bytearray(secs[".note.gnu.build-id"].data)
        note_mut[-1] ^= 0xFF
        _rebind_sidecar_manifest(b10, _rewrite_elf_section(orig_dbg, ".note.gnu.build-id", bytes(note_mut)))
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b10.sidecar_path, b10.manifest_path, b10.executable_path, readelf_path=readelf_path
            ),
            "build-id",
        )

        # The line table itself is valid, but the compilation unit points past it.
        b11 = dwarf_debug.emit_packet_debug_bundle(control, root / "bad_line_reference")
        info = bytearray(secs[".debug_info"].data)
        _, dies = dwarf_debug._decode_debug_info(
            bytes(info), secs[".debug_abbrev"].data, secs[".debug_str"].data,
            b11.text_addr, b11.text_addr + b11.text_size,
        )
        struct.pack_into("<I", info, dies[1].offset - 4, len(secs[".debug_line"].data))
        _rebind_sidecar_manifest(b11, _rewrite_elf_section(orig_dbg, ".debug_info", bytes(info)))
        _refusal(
            lambda: dwarf_debug.verify_dwarf_sidecar(
                b11.sidecar_path, b11.manifest_path, b11.executable_path, readelf_path=readelf_path
            ),
            "pyelftools",
        )


def _dwarf_encoder_and_corruption_any() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for control in dwarf_debug.CONTROLS:
            bundle = dwarf_debug.emit_packet_debug_bundle(control, root / control)
            verified = dwarf_debug.verify_dwarf_sidecar(
                bundle.sidecar_path, bundle.manifest_path, bundle.executable_path
            )
            ensure(verified["language_code"] == 0x8048, "wrong DWARF language code")
            ensure(verified["build_id"] == bundle.executable_sha256, "build-id mismatch")
            ensure(verified["pyelftools_verified"] is True, "missing independent DWARF verification")
            _, _, sidecar_secs = dwarf_debug._parse_elf_sections(
                bundle.sidecar_path.read_bytes(), "sidecar"
            )
            for name, sec in sidecar_secs.items():
                ensure((sec.sh_flags & image.SHF_ALLOC) == 0, f"{name} unexpectedly has SHF_ALLOC")
            erased = cast("list[str]", verified["erased_variables"])
            ensure("payload_proof" in erased and "erased_bounds_witness" in erased,
                   "erased ghost terms omitted from DWARF")
        _assert_adversarial_dwarf_refusals("pass", readelf_path=None)


class _FragmentedStream:
    """Binary reader yielding at most `step` bytes per `read`/`readline` call."""

    def __init__(self, payload: bytes, step: int = 1) -> None:
        self._data = payload
        self._pos = 0
        self._step = step

    def read(self, n: int = -1) -> bytes:
        if self._pos >= len(self._data):
            return b""
        limit = len(self._data) - self._pos if n < 0 else min(n, self._step)
        chunk = self._data[self._pos:self._pos + limit]
        self._pos += len(chunk)
        return chunk

    def readline(self, limit: int = -1) -> bytes:
        if self._pos >= len(self._data):
            return b""
        nl = self._data.find(b"\n", self._pos)
        end = len(self._data) if nl < 0 else nl + 1
        if limit >= 0:
            end = min(end, self._pos + limit)
        end = min(end, self._pos + self._step)
        chunk = self._data[self._pos:end]
        self._pos += len(chunk)
        return chunk


def _dap_transport_and_protocol_controls_any() -> None:
    # 1. Fragmented & coalesced frames with multibyte UTF-8 in Content-Length byte units.
    msg1: dict[str, object] = {
        "seq": 1,
        "type": "request",
        "command": "initialize",
        "arguments": {"clientID": "λ-🚀-client", "linesStartAt1": True, "columnsStartAt1": True},
    }
    msg2: dict[str, object] = {
        "seq": 2,
        "type": "request",
        "command": "setVariable",
        "arguments": {"name": "c13", "value": "0"},
    }
    msg3: dict[str, object] = {"seq": 3, "type": "request", "command": "unknownInspectOp"}
    msg4: dict[str, object] = {"seq": 4, "type": "request", "command": "disconnect"}
    coalesced = (
        dap_server.encode_dap_message(msg1)
        + dap_server.encode_dap_message(msg2)
        + dap_server.encode_dap_message(msg3)
        + dap_server.encode_dap_message(msg4)
    )
    out = BytesIO()
    exit_code = dap_server.serve_streams(_FragmentedStream(coalesced, step=3), out)
    ensure(exit_code == 0, f"fragmented/coalesced DAP stream exited {exit_code}")

    out.seek(0)
    client = DapClient(out, BytesIO())
    replies: list[dict[str, object]] = []
    while (reply := client.read_message()) is not None:
        replies.append(reply)

    init_resp = next(r for r in replies if r.get("type") == "response" and r.get("command") == "initialize")
    ensure(init_resp["success"] is True, "initialize failed")
    caps = cast("dict[str, object]", init_resp["body"])
    ensure(caps["supportsSetVariable"] is False and caps["supportsRestartRequest"] is False
           and caps["supportsDataBreakpoints"] is False and caps["supportsSetExpression"] is False,
           f"read-only capabilities violated: {caps}")

    setvar_resp = next(r for r in replies if r.get("type") == "response" and r.get("command") == "setVariable")
    ensure(setvar_resp["success"] is False, "setVariable must be refused on read-only adapter")

    unknown_resp = next(r for r in replies if r.get("type") == "response" and r.get("command") == "unknownInspectOp")
    ensure(unknown_resp["success"] is False, "unknown DAP request must be refused")

    disc_resp = next(r for r in replies if r.get("type") == "response" and r.get("command") == "disconnect")
    ensure(disc_resp["success"] is True, "disconnect failed")

    # 2. Malformed JSON body returns bounded error response without losing framing.
    bad_body = b'{"seq": 1, "type": "request",'
    malformed_wire = f"Content-Length: {len(bad_body)}\r\n\r\n".encode("ascii") + bad_body + dap_server.encode_dap_message(msg4)
    out2 = BytesIO()
    ensure(dap_server.serve_streams(BytesIO(malformed_wire), out2) == 0, "malformed JSON crashed server")
    out2.seek(0)
    err_reply = dap_server.decode_dap_message(cast("bytes", dap_server.read_dap_frame(out2)))
    ensure(err_reply["success"] is False, "malformed JSON must yield error response")

    # 3. Malformed framing header or wrong byte length fails cleanly.
    for bad_frame in (
        b"Content-Length: 5\r\n\r\nabc",
        b"Content-Length: -1\r\n\r\n{}",
        b"X-Header: 2\r\n\r\n{}",
        b"Content-Length: 2\r\ncontent-length: 2\r\n\r\n{}",
    ):
        with raises(FrameError):
            dap_server.read_dap_frame(BytesIO(bad_frame))
        ensure(dap_server.serve_streams(BytesIO(bad_frame), BytesIO()) == 1,
               "bad framing did not exit with code 1")


def _dap_lifecycle_refusals_any() -> None:
    server = DapServer()
    init_msgs = server.handle_message({"seq": 1, "type": "request", "command": "initialize"})
    ensure(len(init_msgs) == 1 and init_msgs[0]["success"] is True,
           "initialize announced breakpoint readiness before launch")

    # R-15-078: production target refused.
    prod = server.handle_message({
        "seq": 2,
        "type": "request",
        "command": "launch",
        "arguments": {
            "control": "pass",
            "targetKind": "production",
            "simulator": "/nonexistent/sim",
            "profile": "/nonexistent/prof.json",
            "directory": ".",
        },
    })
    ensure(prod[0]["success"] is False and "R-15-078" in str(prod[0].get("message", "")),
           f"production target was not refused under R-15-078: {prod}")

    # R-15-079a: hardware trigger breakpoints refused.
    trig = server.handle_message({
        "seq": 3,
        "type": "request",
        "command": "launch",
        "arguments": {
            "control": "pass",
            "useHardwareTriggers": True,
            "simulator": "/nonexistent/sim",
            "profile": "/nonexistent/prof.json",
            "directory": ".",
        },
    })
    ensure(trig[0]["success"] is False and "R-15-079a" in str(trig[0].get("message", "")),
           f"hardware trigger was not refused under R-15-079a: {trig}")

    # Corrupted ELF bundle refused at launch before touching Simulator.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        bundle = dwarf_debug.emit_packet_debug_bundle("pass", root)
        raw = bytearray(bundle.executable_path.read_bytes())
        raw[0] ^= 0xFF
        bundle.executable_path.write_bytes(bytes(raw))
        bad_launch = server.handle_message({
            "seq": 4,
            "type": "request",
            "command": "launch",
            "arguments": {
                "control": "pass",
                "simulator": str(root / "sim"),
                "profile": str(root / "prof.json"),
                "program": str(bundle.executable_path),
                "sidecar": str(bundle.sidecar_path),
                "manifest": str(bundle.manifest_path),
            },
        })
        ensure(bad_launch[0]["success"] is False, f"corrupted ELF launched: {bad_launch}")


def _readelf() -> Path:
    found = shutil.which("readelf")
    if found is None:
        raise AssertionError("readelf is required for this DWARF test")
    return Path(found)


def _dwarf_readelf_verification_toolchain() -> None:
    readelf = _readelf()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for control in ("pass", "tag-trap"):
            bundle = dwarf_debug.emit_packet_debug_bundle(control, root / control)
            verified = dwarf_debug.verify_dwarf_sidecar(
                bundle.sidecar_path,
                bundle.manifest_path,
                bundle.executable_path,
                readelf_path=readelf,
            )
            ensure(verified["readelf_verified"] is True, "readelf verification did not run")
            ensure(verified["language_code"] == 0x8048, "wrong language code")
            ensure(verified["build_id"] == bundle.executable_sha256, "build-id mismatch")

            if control == "pass":
                cgetlen_line = _line_matching(bundle.source, "cgetlen t0, c13")
                line_entries = cast("list[dwarf_debug.LineEntry]", verified["line_entries"])
                matching = [e for e in line_entries if e.pc == 0x80000164]
                ensure(len(matching) == 1 and matching[0].line == cgetlen_line,
                       f"0x80000164 mapped to {matching}, expected line {cgetlen_line}")
                readelf_out = cast("str", verified["readelf_output"])
                ensure(f"{cgetlen_line}" in readelf_out and "0x80000164" in readelf_out,
                       "readelf output missing 0x80000164 line mapping")

    _assert_adversarial_dwarf_refusals("pass", readelf_path=readelf)


def _start_dap_subprocess() -> tuple[subprocess.Popen[bytes], DapClient]:
    proc = subprocess.Popen(
        [
            sys.executable,
            "-I",
            "-c",
            "import sys; sys.path.insert(0, sys.argv.pop(1)); "
            "from toolchain.dap_server import serve_stdio; raise SystemExit(serve_stdio())",
            str(TOOLS),
        ],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if proc.stdin is None or proc.stdout is None:
        raise AssertionError("DAP subprocess pipes unavailable")
    return proc, DapClient(proc.stdout, proc.stdin)


def _dap_live_pass() -> None:
    loaded = env.load()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        bundle = dwarf_debug.emit_packet_debug_bundle("pass", root)
        cgetlen_line = _line_matching(bundle.source, "cgetlen t0, c13")
        comment_line = _line_matching(
            bundle.source, "# Narrow PayloadView capability c13 = Span.ReadOnly(Span.Slice(dst, 4, 4))"
        )

        proc, client = _start_dap_subprocess()
        try:
            init_resp, _ = client.request(
                "initialize", {"linesStartAt1": True, "columnsStartAt1": True}
            )
            ensure(init_resp["success"] is True, f"initialize failed: {init_resp}")
            caps = cast("dict[str, object]", init_resp["body"])
            ensure(caps["supportsSetVariable"] is False and caps["supportsRestartRequest"] is False
                   and caps["supportsDataBreakpoints"] is False and caps["supportsSetExpression"] is False,
                   "unexpected write/unsupported capability advertised")
            launch_resp, _ = client.request(
                "launch",
                {
                    "control": "pass",
                    "simulator": str(loaded.simulator),
                    "profile": str(loaded.profile),
                    "directory": str(root),
                    "program": str(bundle.executable_path),
                    "sidecar": str(bundle.sidecar_path),
                    "manifest": str(bundle.manifest_path),
                    "readelf": str(_readelf()),
                },
            )
            ensure(launch_resp["success"] is True, f"launch failed: {launch_resp}")
            client.wait_for_event("initialized")

            bp_resp, _ = client.request(
                "setBreakpoints",
                {
                    "source": {"path": str(bundle.source_path), "name": bundle.source_path.name},
                    "breakpoints": [{"line": cgetlen_line}, {"line": comment_line}],
                },
            )
            ensure(bp_resp["success"] is True, f"setBreakpoints failed: {bp_resp}")
            bps = cast("list[dict[str, object]]", cast("dict[str, object]", bp_resp["body"])["breakpoints"])
            ensure(len(bps) == 2, "expected 2 breakpoint entries")
            ensure(bps[0]["verified"] is True and bps[0]["line"] == cgetlen_line
                   and bps[0]["instructionReference"] == "0x80000164",
                   f"unexpected breakpoint 0: {bps[0]}")
            ensure(bps[1]["verified"] is False, f"comment line breakpoint must be unverified: {bps[1]}")

            cfg_resp, _ = client.request("configurationDone")
            ensure(cfg_resp["success"] is True, f"configurationDone failed: {cfg_resp}")
            entry_ev = client.wait_for_event("stopped")
            ensure(cast("dict[str, object]", entry_ev["body"])["reason"] == "entry",
                   f"configuration did not publish the entry stop: {entry_ev}")

            cont_resp, _ = client.request("continue", {"threadId": 1})
            ensure(cont_resp["success"] is True, f"continue failed: {cont_resp}")
            stopped_ev = client.wait_for_event("stopped")
            ensure(cast("dict[str, object]", stopped_ev["body"])["reason"] == "breakpoint",
                   f"expected breakpoint stopped event, got {stopped_ev}")

            threads_resp, _ = client.request("threads")
            threads = cast("list[dict[str, object]]", cast("dict[str, object]", threads_resp["body"])["threads"])
            ensure(threads == [{"id": 1, "name": "hart-0"}], f"unexpected threads: {threads}")

            stack_resp, _ = client.request("stackTrace", {"threadId": 1})
            frames = cast("list[dict[str, object]]", cast("dict[str, object]", stack_resp["body"])["stackFrames"])
            ensure([f["name"] for f in frames] == ["main", "_start"], f"unexpected stack: {frames}")
            ensure(frames[0]["instructionPointerReference"] == "0x80000164"
                   and frames[0]["line"] == cgetlen_line,
                   f"unexpected top frame: {frames[0]}")
            stale_frame_id = cast("int", frames[0]["id"])

            scopes_resp, _ = client.request("scopes", {"frameId": stale_frame_id})
            scopes = cast("list[dict[str, object]]", cast("dict[str, object]", scopes_resp["body"])["scopes"])
            scope_map = {cast("str", s["name"]): cast("int", s["variablesReference"]) for s in scopes}
            ensure(set(scope_map) == {"Registers", "CHERI Capability Observations", "Erased / Ghost Terms"},
                   f"unexpected scope names: {scope_map}")

            erased_resp, _ = client.request("variables", {"variablesReference": scope_map["Erased / Ghost Terms"]})
            erased_vars = cast("list[dict[str, object]]", cast("dict[str, object]", erased_resp["body"])["variables"])
            ensure(any(v["name"] == "payload_proof" and v["value"] == "<erased / optimized away>" for v in erased_vars),
                   f"missing erased ghost term in variables: {erased_vars}")

            cheri_resp, _ = client.request("variables", {"variablesReference": scope_map["CHERI Capability Observations"]})
            cheri_vars = cast("list[dict[str, object]]", cast("dict[str, object]", cheri_resp["body"])["variables"])
            c13_row = next(v for v in cheri_vars if v["name"] == "c13")
            c13_fields_resp, _ = client.request("variables", {"variablesReference": c13_row["variablesReference"]})
            c13_fields = {
                cast("str", row["name"]): row["value"]
                for row in cast("list[dict[str, object]]", cast("dict[str, object]", c13_fields_resp["body"])["variables"])
            }
            ensure(c13_fields["tag"] == "1" and c13_fields["length"] == "unavailable"
                   and c13_fields["base"] == "unavailable",
                   f"unexpected c13 pre-cgetlen fields: {c13_fields}")

            step_resp, _ = client.request("stepIn", {"threadId": 1})
            ensure(step_resp["success"] is True, f"stepIn failed: {step_resp}")
            step_stopped = client.wait_for_event("stopped")
            ensure(cast("dict[str, object]", step_stopped["body"])["reason"] == "step",
                   f"unexpected stepIn stopped event: {step_stopped}")

            eval_len, _ = client.request("evaluate", {"expression": "c13.length"})
            ensure(eval_len["success"] is True
                   and cast("dict[str, object]", eval_len["body"])["result"] == "4",
                   f"expected c13.length == '4', got {eval_len}")

            eval_base, _ = client.request("evaluate", {"expression": "c13.base"})
            ensure(eval_base["success"] is True
                   and cast("dict[str, object]", eval_base["body"])["result"] == "unavailable",
                   f"expected c13.base == 'unavailable', got {eval_base}")

            stale_resp, _ = client.request("scopes", {"frameId": stale_frame_id})
            ensure(stale_resp["success"] is False and "stale" in str(stale_resp.get("message", "")),
                   f"stale frame handle after stepIn was accepted: {stale_resp}")

            write_resp, _ = client.request("evaluate", {"expression": "x1 = 0"})
            ensure(write_resp["success"] is False and "read-only" in str(write_resp.get("message", "")),
                   f"write evaluate was accepted: {write_resp}")

            end_resp, _ = client.request("continue", {"threadId": 1})
            ensure(end_resp["success"] is True, f"final continue failed: {end_resp}")
            exited_ev = client.wait_for_event("exited")
            ensure(cast("dict[str, object]", exited_ev["body"])["exitCode"] == 0,
                   f"expected exited exitCode=0, got {exited_ev}")
            client.wait_for_event("terminated")

            disc_resp, _ = client.request("disconnect")
            ensure(disc_resp["success"] is True, f"disconnect failed: {disc_resp}")
        finally:
            if proc.stdin is not None:
                proc.stdin.close()
            rc = proc.wait(timeout=15)
            stderr = proc.stderr.read() if proc.stderr is not None else b""
            ensure(rc == 0 and not stderr, f"DAP server exited {rc} with stderr={stderr!r}")


def _dap_live_tag_trap() -> None:
    loaded = env.load()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        bundle = dwarf_debug.emit_packet_debug_bundle("tag-trap", root)
        handler_line = _line_matching(bundle.source, "csrr    t0, mcause")

        proc, client = _start_dap_subprocess()
        try:
            init_resp, _ = client.request("initialize")
            ensure(init_resp["success"] is True, "initialize failed")
            launch_resp, _ = client.request(
                "launch",
                {
                    "control": "tag-trap",
                    "simulator": str(loaded.simulator),
                    "profile": str(loaded.profile),
                    "directory": str(root),
                    "program": str(bundle.executable_path),
                    "sidecar": str(bundle.sidecar_path),
                    "manifest": str(bundle.manifest_path),
                    "readelf": str(_readelf()),
                },
            )
            ensure(launch_resp["success"] is True, f"tag-trap launch failed: {launch_resp}")
            client.wait_for_event("initialized")

            bp_resp, _ = client.request(
                "setBreakpoints",
                {"source": {"path": str(bundle.source_path)}, "breakpoints": [{"line": handler_line}]},
            )
            bps = cast("list[dict[str, object]]", cast("dict[str, object]", bp_resp["body"])["breakpoints"])
            ensure(bps[0]["verified"] is True and bps[0]["instructionReference"] == "0x80000088",
                   f"unexpected handler breakpoint: {bps}")

            ensure(client.request("configurationDone")[0]["success"] is True, "configurationDone failed")
            client.wait_for_event("stopped")
            cont_resp, _ = client.request("continue", {"threadId": 1})
            ensure(cont_resp["success"] is True, "continue failed")
            client.wait_for_event("stopped")

            stack_resp, _ = client.request("stackTrace", {"threadId": 1})
            frames = cast("list[dict[str, object]]", cast("dict[str, object]", stack_resp["body"])["stackFrames"])
            ensure([f["name"] for f in frames] == ["__holdfast_handler", "main", "_start"],
                   f"unexpected trap stack: {frames}")

            tag_resp, _ = client.request("evaluate", {"expression": "c13.tag"})
            ensure(tag_resp["success"] is True
                   and cast("dict[str, object]", tag_resp["body"])["result"] == "0",
                   f"expected cleared tag '0', got {tag_resp}")

            len_resp, _ = client.request("evaluate", {"expression": "c13.length"})
            ensure(len_resp["success"] is True
                   and cast("dict[str, object]", len_resp["body"])["result"] == "unavailable",
                   f"expected unavailable length on cleared cap, got {len_resp}")

            ensure(client.request("stepIn", {"threadId": 1})[0]["success"] is True, "stepIn failed")
            client.wait_for_event("stopped")
            mcause_resp, _ = client.request("evaluate", {"expression": "t0.bits"})
            ensure(mcause_resp["success"] is True
                   and cast("dict[str, object]", mcause_resp["body"])["result"] == "0x1c",
                   f"expected mcause 0x1c (28), got {mcause_resp}")

            client.request("continue", {"threadId": 1})
            exited_ev = client.wait_for_event("exited")
            ensure(cast("dict[str, object]", exited_ev["body"])["exitCode"] == 284,
                   f"expected trap exitCode=284, got {exited_ev}")
            client.wait_for_event("terminated")
            ensure(client.request("disconnect")[0]["success"] is True, "disconnect failed")
        finally:
            if proc.stdin is not None:
                proc.stdin.close()
            rc = proc.wait(timeout=15)
            stderr = proc.stderr.read() if proc.stderr is not None else b""
            ensure(rc == 0 and not stderr, f"DAP server exited {rc} with stderr={stderr!r}")


def cases() -> list[Case]:
    return [
        Case("dwarf-sidecar-encoder-and-corruption-controls", _dwarf_encoder_and_corruption_any, lane="any"),
        Case("dap-transport-fragmentation-and-read-only-refusals", _dap_transport_and_protocol_controls_any, lane="any"),
        Case("dap-lifecycle-production-and-corrupt-launch-refusals", _dap_lifecycle_refusals_any, lane="any"),
        Case("dwarf-sidecar-readelf-and-adversarial-verification", _dwarf_readelf_verification_toolchain, lane="toolchain"),
        Case("dap-live-sail-pass-session", _dap_live_pass, lane="target"),
        Case("dap-live-sail-tag-trap-session", _dap_live_tag_trap, lane="target"),
    ]
