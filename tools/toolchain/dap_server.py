# SPDX-License-Identifier: Apache-2.0
"""Bounded, read-only Debug Adapter Protocol (DAP) stdio server over Sail + DWARF.

Provides length-framed UTF-8 JSON DAP lifecycle, breakpoints, stack frames,
scopes, CHERI capability observations, erased ghost-term visibility, and
read-only evaluation over [simulator_debug.py](simulator_debug.py) and
[dwarf_debug.py](dwarf_debug.py).
"""

import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Final, Protocol, cast

from toolchain import dialect, dwarf_debug, protocol_json, simulator_debug
from toolchain.protocol_json import FrameError, MessageError

MAX_HEADER_BYTES: Final = protocol_json.MAX_HEADER_BYTES
MAX_BODY_BYTES: Final = protocol_json.MAX_BODY_BYTES
MAX_JSON_DEPTH: Final = protocol_json.MAX_JSON_DEPTH
MAX_BREAKPOINTS: Final = 64

_THREAD_ID: Final = 1
_CAPABILITY_FIELDS: Final[tuple[str, ...]] = (
    "tag",
    "bits",
    "length",
    "permissions",
    "base",
    "sealed",
    "provenance",
)


class _ByteReader(Protocol):
    def read(self, size: int = ..., /) -> bytes: ...
    def readline(self, size: int = ..., /) -> bytes: ...


class _ByteWriter(Protocol):
    def write(self, data: bytes, /) -> int: ...
    def flush(self) -> None: ...


def _read_exact_line(stream: _ByteReader, limit: int) -> bytes:
    """Read one CRLF-terminated header line, tolerating fragmented raw reads."""
    buf = bytearray()
    while len(buf) <= limit:
        chunk = stream.readline(limit + 1 - len(buf))
        if not chunk:
            return bytes(buf)
        buf += chunk
        if buf.endswith(b"\n"):
            return bytes(buf)
    return bytes(buf)


def read_dap_frame(stream: _ByteReader) -> bytes | None:
    """Read one bounded DAP `Content-Length` frame, supporting fragmented/coalesced streams."""
    headers: dict[str, str] = {}
    total = 0
    while True:
        line = _read_exact_line(stream, MAX_HEADER_BYTES - total)
        if not line and total == 0:
            return None
        total += len(line)
        if total > MAX_HEADER_BYTES or not line.endswith(b"\r\n"):
            raise FrameError("truncated or oversized DAP frame header")
        if line == b"\r\n":
            break
        try:
            name, separator, value = line[:-2].decode("ascii").partition(":")
        except UnicodeError as error:
            raise FrameError("non-ASCII DAP frame header") from error
        name, value = name.lower(), value.strip()
        if not separator or not name or name in headers:
            raise FrameError("malformed or duplicate DAP frame header")
        headers[name] = value

    length = headers.get("content-length", "")
    if not length.isascii() or not length.isdecimal() or len(length) > 8:
        raise FrameError("one decimal Content-Length is required")
    remaining = int(length)
    if remaining > MAX_BODY_BYTES:
        raise FrameError("DAP frame body exceeds limit")
    content_type = headers.get("content-type", "").lower().replace(" ", "")
    if "charset=" in content_type and content_type.split("charset=", 1)[1] not in {"utf-8", "utf8"}:
        raise FrameError("only UTF-8 DAP content is supported")

    chunks: list[bytes] = []
    while remaining:
        chunk = stream.read(remaining)
        if not chunk:
            raise FrameError("truncated DAP frame body")
        chunks.append(chunk)
        remaining -= len(chunk)
    return b"".join(chunks)


def encode_dap_message(message: dict[str, object]) -> bytes:
    """Serialize one DAP message with a UTF-8 byte `Content-Length` header."""
    return protocol_json.encode_message(message)


def decode_dap_message(raw: bytes) -> dict[str, object]:
    """Decode one bounded UTF-8 JSON DAP message object."""
    try:
        return protocol_json.decode_message(raw)
    except FrameError:
        raise
    except (UnicodeError, json.JSONDecodeError, ValueError) as error:
        raise MessageError(f"malformed DAP JSON payload: {error}") from error


@dataclass(frozen=True)
class _Breakpoint:
    bp_id: int
    pc: int
    line: int
    column: int


class DapServer:
    """Stateful, bounded, read-only DAP adapter over live Sail + DWARF sidecar."""

    def __init__(self) -> None:
        self._seq = 0
        self._initialized = False
        self._launched = False
        self._configured = False
        self._exited = False
        self._terminated = False
        self._disconnected = False
        self._lines_start_at_1 = True
        self._columns_start_at_1 = True

        self._session: simulator_debug.Session | None = None
        self._verified: dict[str, object] | None = None
        self._source_path: Path | None = None
        self._source_name = ""
        self._line_to_entries: dict[int, list[dwarf_debug.LineEntry]] = {}
        self._pc_to_entry: dict[int, dwarf_debug.LineEntry] = {}
        self._variables: list[dwarf_debug.DecodedVariable] = []

        self._breakpoints: dict[int, _Breakpoint] = {}
        self._next_bp_id = 1
        self._generation = 0
        self._next_handle_id = 1
        self._frame_handles: dict[int, tuple[int, dict[str, object]]] = {}
        self._var_handles: dict[int, tuple[int, str, object]] = {}

    @property
    def should_exit(self) -> bool:
        return self._disconnected

    def _next_seq(self) -> int:
        self._seq += 1
        return self._seq

    def _response(
        self,
        request_seq: int,
        command: str,
        *,
        success: bool,
        body: dict[str, object] | None = None,
        message: str | None = None,
    ) -> dict[str, object]:
        reply: dict[str, object] = {
            "seq": self._next_seq(),
            "type": "response",
            "request_seq": request_seq,
            "success": success,
            "command": command,
        }
        if body is not None:
            reply["body"] = body
        if message is not None:
            reply["message"] = message
        return reply

    def _event(self, event: str, body: dict[str, object] | None = None) -> dict[str, object]:
        msg: dict[str, object] = {
            "seq": self._next_seq(),
            "type": "event",
            "event": event,
        }
        if body is not None:
            msg["body"] = body
        return msg

    def _invalidate_handles(self) -> None:
        self._frame_handles.clear()
        self._var_handles.clear()

    def _advance_generation(self) -> None:
        self._invalidate_handles()
        self._generation += 1

    def _alloc_frame_handle(self, frame: dict[str, object]) -> int:
        self._next_handle_id += 1
        handle = self._next_handle_id
        self._frame_handles[handle] = (self._generation, frame)
        return handle

    def _alloc_var_handle(self, kind: str, payload: object) -> int:
        self._next_handle_id += 1
        handle = self._next_handle_id
        self._var_handles[handle] = (self._generation, kind, payload)
        return handle

    def _active_stopped_session(self) -> simulator_debug.Session:
        if self._disconnected or self._terminated or self._exited or self._session is None:
            raise ValueError("no active stopped target")
        if not self._configured:
            raise ValueError("DAP target configuration is incomplete")
        if self._session.handle is None or not self._session.connected:
            raise ValueError("stale or disconnected target handle")
        return self._session

    def _to_dap_line(self, one_based_line: int) -> int:
        return one_based_line if self._lines_start_at_1 else one_based_line - 1

    def _to_dap_col(self, one_based_col: int) -> int:
        return one_based_col if self._columns_start_at_1 else one_based_col - 1

    def _from_dap_line(self, line: int) -> int:
        return line if self._lines_start_at_1 else line + 1

    def handle_message(self, msg: dict[str, object]) -> list[dict[str, object]]:
        """Dispatch one validated DAP request object and return outgoing responses/events."""
        msg_type = msg.get("type")
        seq_obj = msg.get("seq")
        req_seq = seq_obj if type(seq_obj) is int and seq_obj >= 0 else 0
        cmd = msg.get("command")
        if msg_type != "request" or not isinstance(cmd, str) or not cmd:
            return [self._response(req_seq, str(cmd or "unknown"), success=False, message="invalid DAP request")]

        args_obj = msg.get("arguments")
        if args_obj is None:
            args: dict[str, object] = {}
        elif isinstance(args_obj, dict):
            args = cast("dict[str, object]", args_obj)
        else:
            return [self._response(req_seq, cmd, success=False, message="request arguments must be an object")]

        try:
            return self._dispatch(req_seq, cmd, args)
        except ValueError as error:
            return [self._response(req_seq, cmd, success=False, message=str(error))]

    def _dispatch(self, req_seq: int, cmd: str, args: dict[str, object]) -> list[dict[str, object]]:
        if cmd == "initialize":
            return self._on_initialize(req_seq, args)
        if cmd == "disconnect":
            return self._on_disconnect(req_seq, args)
        if not self._initialized:
            raise ValueError("DAP session must be initialized first")
        if cmd == "launch":
            return self._on_launch(req_seq, args)
        if not self._launched:
            raise ValueError("DAP target must be launched first")
        if cmd == "setBreakpoints":
            return self._on_set_breakpoints(req_seq, args)
        if cmd == "configurationDone":
            return self._on_configuration_done(req_seq)
        if cmd == "threads":
            return self._on_threads(req_seq)
        if cmd == "stackTrace":
            return self._on_stack_trace(req_seq, args)
        if cmd == "scopes":
            return self._on_scopes(req_seq, args)
        if cmd == "variables":
            return self._on_variables(req_seq, args)
        if cmd == "continue":
            return self._on_continue(req_seq, args)
        if cmd == "stepIn":
            return self._on_step_in(req_seq, args)
        if cmd == "next":
            return self._on_next(req_seq, args)
        if cmd == "stepOut":
            return self._on_step_out(req_seq, args)
        if cmd == "pause":
            return self._on_pause(req_seq, args)
        if cmd == "evaluate":
            return self._on_evaluate(req_seq, args)
        if cmd == "terminate":
            return self._on_terminate(req_seq)
        raise ValueError(f"unsupported read-only DAP request: {cmd}")

    def _on_initialize(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        if self._initialized:
            raise ValueError("DAP session is already initialized")
        lines_start = args.get("linesStartAt1", True)
        cols_start = args.get("columnsStartAt1", True)
        if type(lines_start) is not bool or type(cols_start) is not bool:
            raise ValueError("linesStartAt1 and columnsStartAt1 must be booleans")
        if args.get("pathFormat", "path") != "path":
            raise ValueError("only native DAP source paths are supported")
        self._lines_start_at_1 = lines_start
        self._columns_start_at_1 = cols_start
        self._initialized = True
        capabilities: dict[str, object] = {
            "supportsConfigurationDoneRequest": True,
            "supportsEvaluateForHovers": True,
            "supportsStepBack": False,
            "supportsSetVariable": False,
            "supportsRestartRequest": False,
            "supportsDataBreakpoints": False,
            "supportsSetExpression": False,
            "supportsFunctionBreakpoints": False,
            "supportsConditionalBreakpoints": False,
            "supportsHitConditionalBreakpoints": False,
            "supportsTerminateRequest": True,
            "supportsSingleThreadExecutionRequests": False,
            "supportsReadMemoryRequest": False,
            "supportsWriteMemoryRequest": False,
        }
        return [self._response(req_seq, "initialize", success=True, body=capabilities)]

    def _on_launch(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        if self._launched:
            raise ValueError("DAP session has already launched a target")
        target_kind = args.get("targetKind", "development")
        if target_kind == "production":
            raise ValueError("production target debug access is refused under R-15-078")
        if target_kind not in ("development", "rma"):
            raise ValueError(f"unsupported debug targetKind {target_kind!r}")
        if args.get("useHardwareTriggers") or args.get("hardwareBreakpoints"):
            raise ValueError("hardware trigger breakpoints are prohibited under R-15-079a")

        sim_raw = args.get("simulator")
        prof_raw = args.get("profile")
        if type(sim_raw) is not str or type(prof_raw) is not str:
            raise ValueError("launch requires simulator and profile paths")
        sim_path = Path(sim_raw)
        prof_path = Path(prof_raw)

        control_raw = args.get("control", "pass")
        if not isinstance(control_raw, str) or control_raw not in dwarf_debug.CONTROLS:
            raise ValueError(f"unsupported packet control {control_raw!r}")

        dir_raw = args.get("directory")
        prog_raw = args.get("program")
        sidecar_raw = args.get("sidecar")
        manifest_raw = args.get("manifest")
        source_raw = args.get("source")
        readelf_raw = args.get("readelf")

        if type(dir_raw) is str:
            work_dir = Path(dir_raw)
        elif type(prog_raw) is str:
            work_dir = Path(prog_raw).parent
        else:
            raise ValueError("launch requires directory or program path")

        exe_path = Path(prog_raw) if isinstance(prog_raw, str) else (work_dir / f"packet-{control_raw}.elf")
        dbg_path = (
            Path(sidecar_raw)
            if isinstance(sidecar_raw, str)
            else exe_path.with_name(f"{exe_path.name}.debug.elf")
        )
        man_path = Path(manifest_raw) if isinstance(manifest_raw, str) else (work_dir / "manifest.json")
        src_path = Path(source_raw) if isinstance(source_raw, str) else None
        readelf_path = Path(readelf_raw) if isinstance(readelf_raw, str) else None

        explicit_bundle = any(isinstance(v, str) for v in (prog_raw, sidecar_raw, manifest_raw))
        emit_if_missing = bool(args.get("emitIfMissing", not explicit_bundle))
        if emit_if_missing and not (exe_path.exists() and dbg_path.exists() and man_path.exists()):
            dwarf_debug.emit_packet_debug_bundle(
                control_raw,
                work_dir,
                executable_path=exe_path,
                sidecar_path=dbg_path,
                manifest_path=man_path,
                source_path=src_path,
            )

        verified = dwarf_debug.verify_dwarf_sidecar(
            dbg_path,
            man_path,
            exe_path,
            readelf_path=readelf_path,
            source_path=src_path,
        )
        if verified.get("control") != control_raw:
            raise ValueError("DWARF manifest control disagrees with launch control")

        session_dir = work_dir / "_sail_session" if explicit_bundle else work_dir
        session_dir.mkdir(parents=True, exist_ok=True)
        session = simulator_debug.Session(control_raw, sim_path, prof_path, session_dir)
        if session.identities["image"] != verified["executable_sha256"]:
            session.disconnect()
            raise ValueError("launched Sail image SHA-256 disagrees with verified DWARF bundle")
        if session.identities["source"] != verified["source_sha256"]:
            session.disconnect()
            raise ValueError("launched Sail source SHA-256 disagrees with verified DWARF bundle")

        self._session = session
        self._verified = verified
        self._source_path = Path(cast("str", verified["source_path"]))
        self._source_name = cast("str", verified["source_name"])
        line_entries = cast("list[dwarf_debug.LineEntry]", verified["line_entries"])
        self._line_to_entries = {}
        self._pc_to_entry = {}
        for entry in line_entries:
            self._line_to_entries.setdefault(entry.line, []).append(entry)
            self._pc_to_entry[entry.pc] = entry
        self._variables = cast("list[dwarf_debug.DecodedVariable]", verified["variables"])
        self._launched = True
        self._advance_generation()
        return [self._response(req_seq, "launch", success=True), self._event("initialized")]

    def _source_matches(self, source_obj: object) -> bool:
        if not isinstance(source_obj, dict) or self._source_path is None:
            return False
        path_val = source_obj.get("path")
        name_val = source_obj.get("name")
        if isinstance(path_val, str) and path_val:
            try:
                if Path(path_val).resolve() == self._source_path.resolve():
                    return True
            except OSError:
                pass
            if path_val == str(self._source_path) or Path(path_val).name == self._source_name:
                return Path(path_val).name == self._source_name and path_val == str(self._source_path)
            return False
        if isinstance(name_val, str) and name_val:
            return name_val == self._source_name
        return False

    def _on_set_breakpoints(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        if self._disconnected or self._terminated:
            raise ValueError("DAP session is terminated or disconnected")
        source_obj = args.get("source")
        matches_source = self._source_matches(source_obj)

        raw_bps = args.get("breakpoints")
        if raw_bps is None:
            raw_lines = args.get("lines", [])
            if not isinstance(raw_lines, list):
                raise ValueError("breakpoints lines must be a list")
            requests: list[int] = []
            for item in raw_lines:
                if type(item) is not int:
                    raise ValueError("breakpoint line must be an integer")
                requests.append(item)
        elif isinstance(raw_bps, list):
            requests = []
            for item in raw_bps:
                if not isinstance(item, dict) or type(item.get("line")) is not int:
                    raise ValueError("each breakpoint must have an integer line")
                requests.append(cast("int", item["line"]))
        else:
            raise ValueError("breakpoints must be a list")

        if len(requests) > MAX_BREAKPOINTS:
            raise ValueError(f"breakpoint count exceeds limit of {MAX_BREAKPOINTS}")

        self._breakpoints.clear()
        results: list[dict[str, object]] = []
        for req_line in requests:
            bp_id = self._next_bp_id
            self._next_bp_id += 1
            one_based = self._from_dap_line(req_line)
            if not matches_source:
                results.append(
                    {
                        "id": bp_id,
                        "verified": False,
                        "line": req_line,
                        "message": "source does not match verified DWARF unit",
                    }
                )
                continue
            entries = self._line_to_entries.get(one_based)
            if entries is None or not entries:
                results.append(
                    {
                        "id": bp_id,
                        "verified": False,
                        "line": req_line,
                        "message": "no executable instruction at source line",
                    }
                )
                continue
            chosen = entries[0]
            self._breakpoints[bp_id] = _Breakpoint(bp_id, chosen.pc, chosen.line, chosen.column)
            results.append(
                {
                    "id": bp_id,
                    "verified": True,
                    "line": self._to_dap_line(chosen.line),
                    "column": self._to_dap_col(chosen.column),
                    "instructionReference": hex(chosen.pc),
                }
            )
        return [self._response(req_seq, "setBreakpoints", success=True, body={"breakpoints": results})]

    def _on_configuration_done(self, req_seq: int) -> list[dict[str, object]]:
        if self._configured or self._terminated:
            raise ValueError("DAP target cannot be configured again")
        self._configured = True
        return [
            self._response(req_seq, "configurationDone", success=True),
            *self._stop_events("entry"),
        ]

    def _on_threads(self, req_seq: int) -> list[dict[str, object]]:
        if self._disconnected or self._terminated or self._session is None:
            raise ValueError("target is not active")
        return [
            self._response(
                req_seq,
                "threads",
                success=True,
                body={"threads": [{"id": _THREAD_ID, "name": "hart-0"}]},
            )
        ]

    def _on_stack_trace(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        session = self._active_stopped_session()
        if args.get("threadId") != _THREAD_ID:
            raise ValueError("unknown DAP threadId")
        raw_frames = session.stack(session.handle)
        start = args.get("startFrame", 0)
        levels = args.get("levels", 0)
        if type(start) is not int or start < 0 or type(levels) is not int or levels < 0:
            raise ValueError("startFrame and levels must be non-negative integers")

        sliced = raw_frames[start:] if levels == 0 else raw_frames[start:start + levels]
        dap_frames: list[dict[str, object]] = []
        for row in sliced:
            pc = cast("int", row["pc"])
            entry = self._pc_to_entry.get(pc)
            line = entry.line if entry is not None else cast("int", row["line"])
            col = entry.column if entry is not None else 1
            frame_id = self._alloc_frame_handle(row)
            dap_frames.append(
                {
                    "id": frame_id,
                    "name": row["name"],
                    "source": {"name": self._source_name, "path": str(self._source_path)},
                    "line": self._to_dap_line(line),
                    "column": self._to_dap_col(col),
                    "instructionPointerReference": hex(pc),
                }
            )
        return [
            self._response(
                req_seq,
                "stackTrace",
                success=True,
                body={"stackFrames": dap_frames, "totalFrames": len(raw_frames)},
            )
        ]

    def _require_frame(self, frame_id: object) -> dict[str, object]:
        self._active_stopped_session()
        if type(frame_id) is not int or frame_id not in self._frame_handles:
            raise ValueError("stale or invalid frame handle")
        gen, frame = self._frame_handles[frame_id]
        if gen != self._generation:
            raise ValueError("stale frame handle from an earlier stop")
        return frame

    def _on_scopes(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        frame = self._require_frame(args.get("frameId"))
        frame_name = cast("str", frame["name"])
        scopes = [
            {
                "name": "Registers",
                "variablesReference": self._alloc_var_handle("registers", frame_name),
                "expensive": False,
            },
            {
                "name": "CHERI Capability Observations",
                "variablesReference": self._alloc_var_handle("cheri", frame_name),
                "expensive": False,
            },
            {
                "name": "Erased / Ghost Terms",
                "variablesReference": self._alloc_var_handle("erased", frame_name),
                "expensive": False,
            },
        ]
        return [self._response(req_seq, "scopes", success=True, body={"scopes": scopes})]

    def _format_scalar(self, field: str, value: int) -> str:
        return hex(value) if field == "bits" else str(value)

    def _cap_fields(self, session: simulator_debug.Session, reg: str) -> list[dict[str, object]]:
        out: list[dict[str, object]] = []
        for field in _CAPABILITY_FIELDS:
            obs = session.evaluate(session.handle, f"{reg}.{field}")
            val = self._format_scalar(field, cast("int", obs["value"])) if obs["status"] == "available" else "unavailable"
            out.append({"name": field, "value": val, "variablesReference": 0})
        return out

    def _on_variables(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        session = self._active_stopped_session()
        var_ref = args.get("variablesReference")
        if type(var_ref) is not int or var_ref not in self._var_handles:
            raise ValueError("stale or invalid variables handle")
        gen, kind, payload = self._var_handles[var_ref]
        if gen != self._generation:
            raise ValueError("stale variables handle from an earlier stop")

        variables: list[dict[str, object]] = []
        if kind == "registers":
            frame_name = cast("str", payload)
            for var in self._variables:
                if var.erased or var.scope != frame_name or var.reg is None:
                    continue
                reg_name = f"c{var.reg}"
                obs = session.evaluate(session.handle, reg_name)
                if obs["status"] == "available":
                    val = f"tag={obs['tag']}, bits={hex(cast('int', obs['bits']))}"
                else:
                    val = "unavailable"
                variables.append(
                    {
                        "name": f"{var.name} ({reg_name})",
                        "value": val,
                        "type": var.type_name,
                        "variablesReference": 0,
                    }
                )
            for idx, abi in enumerate(dialect.ABI_NAMES):
                if idx == 0:
                    continue
                obs = session.evaluate(session.handle, f"c{idx}")
                if obs["status"] == "available":
                    variables.append(
                        {
                            "name": f"c{idx} ({abi})",
                            "value": f"tag={obs['tag']}, bits={hex(cast('int', obs['bits']))}",
                            "type": "cheri_cap128",
                            "variablesReference": 0,
                        }
                    )
        elif kind == "cheri":
            for reg_name in ("cra", "csp", "c4", "c12", "c13", "c14"):
                fields = self._cap_fields(session, reg_name)
                summary = ", ".join(
                    f"{row['name']}={row['value']}"
                    for row in fields
                    if row["name"] in ("tag", "bits", "length", "permissions")
                )
                child_ref = self._alloc_var_handle("cap_fields", reg_name)
                variables.append(
                    {
                        "name": reg_name,
                        "value": summary,
                        "type": "cheri_cap128",
                        "variablesReference": child_ref,
                    }
                )
        elif kind == "cap_fields":
            variables = self._cap_fields(session, cast("str", payload))
        elif kind == "erased":
            frame_name = cast("str", payload)
            matching = [v for v in self._variables if v.erased and v.scope == frame_name]
            if not matching:
                matching = [v for v in self._variables if v.erased]
            for var in matching:
                variables.append(
                    {
                        "name": var.name,
                        "value": "<erased / optimized away>",
                        "type": var.type_name,
                        "variablesReference": 0,
                        "presentationHint": {"attributes": ["readOnly"]},
                    }
                )
        else:
            raise ValueError("unknown variables scope kind")

        return [self._response(req_seq, "variables", success=True, body={"variables": variables})]

    def _finish_execution(self, result: dict[str, object]) -> list[dict[str, object]]:
        self._invalidate_handles()
        self._exited = True
        self._terminated = True
        exit_code = cast("int", result["htif"])
        return [
            self._event("exited", {"exitCode": exit_code}),
            self._event("terminated"),
        ]

    def _stop_events(
        self,
        reason: str,
        *,
        hit_bp_ids: list[int] | None = None,
    ) -> list[dict[str, object]]:
        self._advance_generation()
        body: dict[str, object] = {
            "reason": reason,
            "threadId": _THREAD_ID,
            "allThreadsStopped": True,
        }
        if hit_bp_ids is not None:
            body["hitBreakpointIds"] = hit_bp_ids
        return [self._event("stopped", body)]

    def _advance_to_stop(self, target_index: int | None, reason: str, hit_bp_ids: list[int] | None = None) -> list[dict[str, object]]:
        session = self._active_stopped_session()
        if target_index is None or target_index >= len(session.execution):
            result = session.advance(session.handle, finish=True)
            return self._finish_execution(result)
        target_pc = session.execution[target_index].pc
        target_line = session.sites[target_pc].line
        result = session.advance(session.handle, target_line)
        if result["status"] == "exited":
            return self._finish_execution(result)
        return self._stop_events(reason, hit_bp_ids=hit_bp_ids)

    def _on_continue(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        session = self._active_stopped_session()
        if args.get("threadId") != _THREAD_ID:
            raise ValueError("unknown DAP threadId")
        self._invalidate_handles()

        bp_by_pc: dict[int, list[int]] = {}
        for bp in self._breakpoints.values():
            bp_by_pc.setdefault(bp.pc, []).append(bp.bp_id)

        hit_index: int | None = None
        hit_ids: list[int] = []
        for idx in range(session.position + 1, len(session.execution)):
            pc = session.execution[idx].pc
            if pc in bp_by_pc:
                hit_index = idx
                hit_ids = bp_by_pc[pc]
                break

        resp = self._response(req_seq, "continue", success=True, body={"allThreadsContinued": True})
        if hit_index is None:
            result = session.advance(session.handle, finish=True)
            return [resp, *self._finish_execution(result)]
        return [resp, *self._advance_to_stop(hit_index, "breakpoint", hit_ids)]

    def _on_step_in(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        session = self._active_stopped_session()
        if args.get("threadId") != _THREAD_ID:
            raise ValueError("unknown DAP threadId")
        self._invalidate_handles()
        result = session.advance(session.handle)
        resp = self._response(req_seq, "stepIn", success=True)
        if result["status"] == "exited":
            return [resp, *self._finish_execution(result)]
        return [resp, *self._stop_events("step")]

    def _on_next(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        session = self._active_stopped_session()
        if args.get("threadId") != _THREAD_ID:
            raise ValueError("unknown DAP threadId")
        self._invalidate_handles()
        depth = len(session.stack(session.handle))
        cur_item = session.sites[session.execution[session.position].pc].item
        resp = self._response(req_seq, "next", success=True)
        if cur_item.text != "call":
            result = session.advance(session.handle)
            if result["status"] == "exited":
                return [resp, *self._finish_execution(result)]
            return [resp, *self._stop_events("step")]

        return_pc = session.execution[session.position].pc + 4
        bp_by_pc: dict[int, list[int]] = {}
        for bp in self._breakpoints.values():
            bp_by_pc.setdefault(bp.pc, []).append(bp.bp_id)

        for idx in range(session.position + 1, len(session.execution)):
            pc = session.execution[idx].pc
            if pc in bp_by_pc:
                return [resp, *self._advance_to_stop(idx, "breakpoint", bp_by_pc[pc])]
            if pc == return_pc and depth >= 1:
                return [resp, *self._advance_to_stop(idx, "step")]
        result = session.advance(session.handle, finish=True)
        return [resp, *self._finish_execution(result)]

    def _on_step_out(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        session = self._active_stopped_session()
        if args.get("threadId") != _THREAD_ID:
            raise ValueError("unknown DAP threadId")
        frames = session.stack(session.handle)
        self._invalidate_handles()
        resp = self._response(req_seq, "stepOut", success=True)
        if len(frames) < 2:
            result = session.advance(session.handle, finish=True)
            return [resp, *self._finish_execution(result)]

        # Caller frame's PC is the `call` instruction; return target is caller_pc + 4.
        caller_pc = cast("int", frames[1]["pc"])
        target_pc = caller_pc + 4
        for idx in range(session.position + 1, len(session.execution)):
            if session.execution[idx].pc == target_pc:
                return [resp, *self._advance_to_stop(idx, "step")]
        result = session.advance(session.handle, finish=True)
        return [resp, *self._finish_execution(result)]

    def _on_pause(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        self._active_stopped_session()
        if args.get("threadId") != _THREAD_ID:
            raise ValueError("unknown DAP threadId")
        return [
            self._response(req_seq, "pause", success=True),
            *self._stop_events("pause"),
        ]

    def _on_evaluate(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        session = self._active_stopped_session()
        if "frameId" in args and args["frameId"] is not None:
            self._require_frame(args["frameId"])
        expr = args.get("expression")
        if not isinstance(expr, str) or not expr:
            raise ValueError("evaluate requires a non-empty expression string")

        obs = session.evaluate(session.handle, expr)
        if obs["status"] == "unavailable":
            text = "unavailable"
        elif "value" in obs:
            _, _, field = expr.partition(".")
            text = self._format_scalar(field, cast("int", obs["value"]))
        else:
            text = ", ".join(
                f"{key}={self._format_scalar(key, cast('int', val))}"
                for key, val in obs.items()
                if key != "status"
            )
        return [
            self._response(
                req_seq,
                "evaluate",
                success=True,
                body={"result": text, "variablesReference": 0},
            )
        ]

    def _on_terminate(self, req_seq: int) -> list[dict[str, object]]:
        if self._disconnected:
            raise ValueError("DAP adapter is already disconnected")
        self._invalidate_handles()
        if self._session is not None:
            self._session.disconnect()
        events: list[dict[str, object]] = []
        if not self._terminated:
            self._terminated = True
            events.append(self._event("terminated"))
        return [self._response(req_seq, "terminate", success=True), *events]

    def _on_disconnect(self, req_seq: int, args: dict[str, object]) -> list[dict[str, object]]:
        self._invalidate_handles()
        if self._session is not None:
            self._session.disconnect()
        terminate_debuggee = args.get("terminateDebuggee", True)
        events: list[dict[str, object]] = []
        if terminate_debuggee and not self._terminated and self._launched:
            self._terminated = True
            events.append(self._event("terminated"))
        self._disconnected = True
        return [self._response(req_seq, "disconnect", success=True), *events]


class DapClient:
    """Bounded DAP client driving framed byte streams (including fragmented/coalesced IO)."""

    def __init__(self, reader: _ByteReader, writer: _ByteWriter) -> None:
        self._reader = reader
        self._writer = writer
        self._seq = 0
        self.events: list[dict[str, object]] = []

    def send_raw(self, payload: bytes) -> None:
        """Write raw wire bytes directly (for framing/fragmentation/coalescing tests)."""
        self._writer.write(payload)
        self._writer.flush()

    def send_request(self, command: str, arguments: dict[str, object] | None = None) -> int:
        """Encode and send one DAP request, returning its `seq`."""
        self._seq += 1
        msg: dict[str, object] = {
            "seq": self._seq,
            "type": "request",
            "command": command,
        }
        if arguments is not None:
            msg["arguments"] = arguments
        self.send_raw(encode_dap_message(msg))
        return self._seq

    def read_message(self) -> dict[str, object] | None:
        """Read and decode one DAP response or event from the server stream."""
        raw = read_dap_frame(self._reader)
        if raw is None:
            return None
        return decode_dap_message(raw)

    def request(
        self,
        command: str,
        arguments: dict[str, object] | None = None,
    ) -> tuple[dict[str, object], list[dict[str, object]]]:
        """Send a DAP request and return `(matching_response, events_observed)`."""
        req_seq = self.send_request(command, arguments)
        collected_events: list[dict[str, object]] = []
        while True:
            msg = self.read_message()
            if msg is None:
                raise EOFError(f"DAP stream closed before response to {command!r} (seq={req_seq})")
            if msg.get("type") == "event":
                self.events.append(msg)
                collected_events.append(msg)
                continue
            if msg.get("type") == "response" and msg.get("request_seq") == req_seq:
                return msg, collected_events
            raise ValueError(f"unexpected DAP message while awaiting seq={req_seq}: {msg!r}")

    def wait_for_event(self, event_name: str) -> dict[str, object]:
        """Return the next buffered or incoming DAP event matching `event_name`."""
        for idx, ev in enumerate(self.events):
            if ev.get("event") == event_name:
                self.events.pop(idx)
                return ev
        while True:
            msg = self.read_message()
            if msg is None:
                raise EOFError(f"DAP stream closed before event {event_name!r}")
            if msg.get("type") != "event":
                raise ValueError(f"unexpected non-event DAP message while awaiting {event_name!r}: {msg!r}")
            if msg.get("event") == event_name:
                return msg
            self.events.append(msg)

    def drain_events(self) -> list[dict[str, object]]:
        """Return and clear buffered events recorded so far."""
        out = list(self.events)
        self.events.clear()
        return out


def serve_streams(stdin: _ByteReader, stdout: _ByteWriter) -> int:
    """Serve DAP requests over `(stdin, stdout)` until EOF or `disconnect`."""
    server = DapServer()
    while not server.should_exit:
        try:
            raw = read_dap_frame(stdin)
        except FrameError:
            return 1
        if raw is None:
            return 0
        try:
            msg = decode_dap_message(raw)
        except (FrameError, MessageError) as error:
            reply = server._response(0, "invalidRequest", success=False, message=str(error))
            stdout.write(encode_dap_message(reply))
            stdout.flush()
            continue

        for outgoing in server.handle_message(msg):
            stdout.write(encode_dap_message(outgoing))
        stdout.flush()
    return 0


def serve_stdio() -> int:
    """Entrypoint serving DAP over `sys.stdin.buffer` and `sys.stdout.buffer`."""
    return serve_streams(sys.stdin.buffer, sys.stdout.buffer)


if __name__ == "__main__":
    raise SystemExit(serve_stdio())
