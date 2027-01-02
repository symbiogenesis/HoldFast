# SPDX-License-Identifier: Apache-2.0
"""Untrusted host LSP adapter for the pure HoldFast diagnostic producer."""

import subprocess
import sys
from collections.abc import Callable
from dataclasses import dataclass, replace
from functools import cached_property
from typing import BinaryIO, Never, cast

from toolchain import lsp_actions, lsp_discovery, lsp_proofs, lsp_workspace
from toolchain.ast import MAX_SOURCE_BYTES
from toolchain.compiler_services import (
    Checker,
    Formatter,
    Inspector,
    diagnose,
    format_document,
    inspect_completions,
)
from toolchain.hashing import sha256_bytes
from toolchain.inspection_facts import Inspection, InspectionError, validate_inspection
from toolchain.lsp_format import formatting_edits
from toolchain.lsp_recovery import Completer, inspect_recovery, project_recovery
from toolchain.lsp_rename import prepare, rename, valid_name
from toolchain.lsp_services import (
    METHODS,
    SEMANTIC_TOKEN_MODIFIERS,
    SEMANTIC_TOKEN_TYPES,
    Position,
    QueryRange,
    project_inspection,
)
from toolchain.lsp_tokens import semantic_token_edits
from toolchain.protocol_json import (
    FrameError,
    MessageError,
    decode_message,
    encode_message,
    read_frame,
)
from toolchain.source import SourceSnapshot

MAX_DOCUMENTS = 16
MAX_CHANGES = 64
_SEMANTIC_DELTA = "textDocument/semanticTokens/full/delta"
_SEMANTIC_FULL = "textDocument/semanticTokens/full"
_PROBE = lsp_workspace.PROBE_METHOD
type VerificationHover = Callable[[bytes, int], dict[str, object] | None]


@dataclass(frozen=True)
class _CachedInspection:
    snapshot: SourceSnapshot
    inspection_generation: int
    producer: Inspector
    facts: Inspection

    @cached_property
    def calls(self) -> lsp_discovery.CallIndex:
        return lsp_discovery.index_calls(self.snapshot, self.facts)


@dataclass(frozen=True)
class _SemanticTokenResult:
    result_id: str
    inspection_generation: int
    producer: Inspector
    data: tuple[int, ...]


def _invalid(message: str) -> Never:
    raise ValueError(message)


def _reject_stale_reply() -> Never:
    raise InspectionError("Source or producer changed before reply publication")


def _object(value: object) -> dict[str, object]:
    if not isinstance(value, dict):
        _invalid("expected an object")
    return cast("dict[str, object]", value)


def _string(value: object) -> str:
    if not isinstance(value, str):
        _invalid("expected a string")
    return value


def _integer(value: object) -> int:
    if type(value) is not int or not -(2 ** 31) <= value < 2 ** 31:
        raise ValueError("expected a 32-bit integer")
    return value


def _position(point: dict[str, object]) -> Position:
    return _integer(point.get("line")), _integer(point.get("character"))


def _range(value: object) -> QueryRange:
    span = _object(value)
    start, end = _object(span.get("start")), _object(span.get("end"))
    return _position(start), _position(end)


def _clamp_position(snapshot: SourceSnapshot, point: Position) -> Position:
    normalized = snapshot.byte_to_lsp_position(snapshot.lsp_position_to_byte(*point))
    return normalized["line"], normalized["character"]


def _error(request_id: object, code: int, message: str) -> dict[str, object]:
    reply: dict[str, object] = {"jsonrpc": "2.0", "id": request_id,
                                "error": {"code": code, "message": message}}
    try:
        encode_message(reply)
    except (FrameError, UnicodeError):
        # Preserve the request ID when the shortest refusal fits the frame.
        reply = {"jsonrpc": "2.0", "id": request_id, "error": {"code": -32803, "message": ""}}
        try:
            encode_message(reply)
        except (FrameError, UnicodeError):
            reply = {"jsonrpc": "2.0", "id": None,
                     "error": {"code": -32803, "message": "Request ID exceeds reply bounds"}}
    return reply


class Server:
    def __init__(self, checker: Checker | None = None, inspector: Inspector | None = None,
                 formatter: Formatter | None = None, completer: Completer | None = None,
                 *, proof_compiler: lsp_proofs.Compiler | None = None,
                 verification_hover: VerificationHover | None = None,
                 clause_checker: Callable[[SourceSnapshot], list[dict[str, object]]] | None = None,
                 workspace_checker: lsp_workspace.Diagnostics | None = None,
                 workspace_probe: lsp_workspace.Probe | None = None,
                 workspace_lookup: lsp_workspace.Lookup | None = None,
                 workspace_symbols: lsp_workspace.Symbols | None = None) -> None:
        self.checker = diagnose if checker is None else checker
        self.inspector = inspect_completions if inspector is None else inspector
        self.completer = inspect_recovery if completer is None and inspector is None else completer
        self.formatter = format_document if formatter is None else formatter
        self.proof_compiler = proof_compiler
        self.verification_hover = verification_hover
        self.clause_checker = clause_checker
        self.workspace_checker = workspace_checker
        self.workspace_probe = workspace_probe
        self.workspace_lookup = workspace_lookup
        self.workspace_symbols = workspace_symbols
        self.documents: dict[str, SourceSnapshot] = {}
        self.desynchronized: set[str] = set()
        self.received_versions: dict[str, int] = {}
        self._inspection_cache: dict[str, _CachedInspection] = {}
        self._inspection_generation = 0
        self._semantic_token_results: dict[str, _SemanticTokenResult] = {}
        self._token_result_serial = 0
        self._supports_token_deltas = False
        self._supports_versioned_edits = False
        self._supports_rewrites = False
        self._supports_quick_fixes = False
        self.generation = 0
        self.initialized = False
        self.ready = False
        self.shutdown = False
        self.exit_code: int | None = None

    def invalidate_inspections(self) -> None:
        """Advance the producer generation after a toolchain or configuration change."""
        self._inspection_cache.clear()
        self._semantic_token_results.clear()
        self._inspection_generation += 1

    def _semantic_tokens(self, snapshot: SourceSnapshot, previous_result_id: str | None,
                         delta_requested: bool) -> tuple[dict[str, object], _SemanticTokenResult | None]:
        projected = cast("dict[str, object]", project_inspection(
            snapshot, self._inspect_snapshot(snapshot), _SEMANTIC_FULL, None))
        if not delta_requested and not self._supports_token_deltas:
            return projected, None
        data = tuple(cast("list[int]", projected["data"]))
        result_id = sha256_bytes(
            f"{snapshot.identity}:{self._inspection_generation}:{self._token_result_serial + 1}".encode())
        token_result = _SemanticTokenResult(result_id, self._inspection_generation, self.inspector, data)
        previous_result = self._semantic_token_results.get(snapshot.uri)
        if (delta_requested and previous_result is not None and previous_result.result_id == previous_result_id
                and previous_result.inspection_generation == self._inspection_generation
                and previous_result.producer is self.inspector):
            return {"resultId": result_id, "edits": semantic_token_edits(previous_result.data, data)}, token_result
        return {"resultId": result_id, "data": list(data)}, token_result

    def _inspect_snapshot(self, snapshot: SourceSnapshot) -> Inspection | None:
        inspector, inspection_generation = self.inspector, self._inspection_generation
        cached = self._inspection_cache.get(snapshot.uri)
        if (cached is not None and cached.snapshot is snapshot
                and cached.inspection_generation == inspection_generation and cached.producer is inspector):
            return cached.facts
        self._inspection_cache.pop(snapshot.uri, None)
        facts = validate_inspection(snapshot, inspector(snapshot.source))
        if (inspector is not self.inspector or inspection_generation != self._inspection_generation
                or self.documents.get(snapshot.uri) is not snapshot
                or snapshot.uri in self.desynchronized):
            raise InspectionError("Inspection producer or source changed during inspection")
        if facts is not None:
            self._inspection_cache[snapshot.uri] = _CachedInspection(
                snapshot, inspection_generation, inspector, facts)
        return facts

    def _new_snapshot(self, uri: str, version: int, text: str) -> SourceSnapshot:
        candidate = SourceSnapshot(uri, version, text, self.generation + 1)
        self.generation += 1
        return candidate

    def _empty_diagnostic_notification(self, uri: str) -> dict[str, object]:
        return {"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics",
                "params": {"uri": uri, "diagnostics": []}}

    def _is_workspace_input(self, uri: str) -> bool:
        return self.workspace_lookup is not None and lsp_workspace.is_json_input(uri)

    def _package_notifications(self) -> list[dict[str, object]]:
        if self.workspace_checker is None:
            return []
        findings = self.workspace_checker(self.documents.copy(), self.desynchronized.copy())
        return [{"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics",
                 "params": {"uri": uri, "version": document.version, "diagnostics": findings.get(uri, [])}}
                for uri, document in self.documents.items() if uri not in self.desynchronized]

    def _updated(self, snapshot: SourceSnapshot) -> list[dict[str, object]]:
        if self.workspace_checker is not None:
            return self._package_notifications()
        return [self._diagnostic_notification(snapshot)]

    def _apply_changes(self, old: SourceSnapshot, version: int, changes: object) -> SourceSnapshot:
        if not isinstance(changes, list) or len(changes) > MAX_CHANGES:
            _invalid("expected at most 64 ordered content changes")
        if old.uri in self.desynchronized and (not changes or "range" in _object(changes[0])):
            _invalid("a complete replacement is required to restore synchronization")
        candidate = old
        for value in changes:
            change = _object(value)
            text = _string(change.get("text"))
            if "range" in change:
                if set(change) - {"range", "rangeLength", "text"}:
                    _invalid("invalid ranged content change")
                start_position, end_position = _range(change["range"])
                if start_position > end_position:
                    _invalid("content change range is reversed")
                start_byte = candidate.lsp_position_to_byte(*start_position)
                end_byte = candidate.lsp_position_to_byte(*end_position)
                source = candidate.source
                if "rangeLength" in change:
                    range_length = _integer(change["rangeLength"])
                    removed_text = source[start_byte:end_byte].decode("utf-8")
                    if range_length < 0 or range_length != len(removed_text.encode("utf-16-le")) // 2:
                        _invalid("rangeLength differs from removed UTF-16 units")
                text = (source[:start_byte] + text.encode("utf-8") + source[end_byte:]).decode("utf-8")
            elif set(change) != {"text"}:
                _invalid("invalid complete content replacement")
            # Bound every intermediate. Publish and consume a generation only after all edits succeed.
            candidate = replace(old, version=version, text=text, generation=self.generation + 1)
        return self._new_snapshot(old.uri, version, candidate.text)

    def _diagnostic_notification(self, snapshot: SourceSnapshot) -> dict[str, object]:
        diagnostics: list[dict[str, object]] = []
        if self._is_workspace_input(snapshot.uri):
            result = None
        elif self.clause_checker is not None:
            diagnostics = self.clause_checker(snapshot)
            result = None
        elif self.verification_hover is not None:
            # A pure-subset parse error would mislabel the synchronous source being inspected.
            result = None
        else:
            result = self.checker(snapshot.source)
        if result is not None:
            position = snapshot.diagnostic_position(cast("int", result["line"]),
                                                    cast("int", result["column"]))
            diagnostics.append({"range": {"start": position, "end": position}, "severity": 1,
                                "source": "holdfast-pure-prototype", "code": result["kind"],
                                "message": _string(result["message"])[:4096],
                                "data": {"snapshot": snapshot.identity,
                                         "generation": snapshot.generation, "unqualified": True}})
        return {"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics",
                "params": {"uri": snapshot.uri, "version": snapshot.version,
                           "diagnostics": diagnostics}}

    def _handle_workspace_symbols(self, request_id: object, params: dict[str, object]) -> dict[str, object]:
        search = self.workspace_symbols
        if search is None:
            return _error(request_id, -32601, "Method not found")
        if not self.ready:
            return _error(request_id, -32002, "Initialized notification required")
        query = _string(params.get("query"))
        documents = self.documents.copy()
        desynchronized = self.desynchronized.copy()
        try:
            result = search(query, documents, desynchronized)
            if self.documents != documents or self.desynchronized != desynchronized or self.workspace_symbols is not search:
                _reject_stale_reply()
            reply: dict[str, object] = {"jsonrpc": "2.0", "id": request_id, "result": result}
            encode_message(reply)
        except (InspectionError, FrameError, OSError, subprocess.SubprocessError):
            return _error(request_id, -32803, "Inspection failed or exceeded bounds")
        return reply

    def _discover(self, snapshot: SourceSnapshot, method: str, position: Position | None,
                  completer: Completer | None) -> object:
        facts = self._inspect_snapshot(snapshot)
        if method == "textDocument/completion" and facts is None and completer is not None and position is not None:
            cursor = snapshot.lsp_position_to_byte(*position)
            return project_recovery(snapshot, position, completer(snapshot.source, cursor))
        calls = (self._inspection_cache[snapshot.uri].calls
                 if method == "textDocument/signatureHelp" and facts is not None else None)
        return lsp_discovery.project_discovery(snapshot, facts, method, position, calls=calls)

    def _handle_document_request(self, request_id: object, method: str,
                                 params: dict[str, object]) -> dict[str, object]:
        if not self.ready:
            return _error(request_id, -32002, "Initialized notification required")
        document = _object(params.get("textDocument"))
        uri = _string(document.get("uri"))
        if uri not in self.documents:
            _invalid("document is not open")
        if uri in self.desynchronized:
            return _error(request_id, -32801, "Document is out of synchronization")
        if self._is_workspace_input(uri) and method not in lsp_workspace.INPUT_METHODS:
            return _error(request_id, -32803, "Package inputs support read-only navigation")
        snapshot = self.documents[uri]
        inspector, inspection_generation = self.inspector, self._inspection_generation
        completer = self.completer
        proof_compiler = self.proof_compiler
        workspace_probe = self.workspace_probe
        verification_hover = self.verification_hover
        if method == _PROBE and _integer(document.get("version")) != snapshot.version:
            return _error(request_id, -32801, "Proof probe needs the current document version")
        workspace_lookup = self.workspace_lookup
        position: Position | None = None
        requested_range: QueryRange | None = None
        include_declaration = False
        previous_result_id: str | None = None
        if method == _SEMANTIC_DELTA:
            previous_result_id = _string(params.get("previousResultId"))
        if method in {"textDocument/inlayHint", lsp_actions.METHOD}:
            start_position, end_position = _range(params.get("range"))
            if start_position > end_position:
                _invalid("document range is reversed")
            requested_range = _clamp_position(snapshot, start_position), _clamp_position(snapshot, end_position)
        elif method not in {"textDocument/documentSymbol", "textDocument/semanticTokens/full",
                            "textDocument/formatting", _SEMANTIC_DELTA}:
            position = _clamp_position(snapshot, _position(_object(params.get("position"))))
        if method == "textDocument/references":
            context = _object(params.get("context"))
            include = context.get("includeDeclaration")
            if type(include) is not bool:
                _invalid("includeDeclaration must be a boolean")
            include_declaration = include
        if method == "textDocument/formatting":
            options = _object(params.get("options"))
            if _integer(options.get("tabSize")) <= 0 or type(options.get("insertSpaces")) is not bool:
                _invalid("formatting requires positive tabSize and Boolean insertSpaces")
        new_name = ""
        wants_rewrite = False
        wants_quick_fix = False
        wants_package_fix = False
        if method == lsp_actions.METHOD and requested_range is not None:
            if "version" in document and _integer(document["version"]) != snapshot.version:
                return _error(request_id, -32801, "Action needs the current document version")
            if not (self._supports_rewrites or self._supports_quick_fixes):
                return _error(request_id, -32803, "Code actions require versioned edits and supported literal actions")
            context = _object(params.get("context"))
            if not isinstance(context.get("diagnostics"), list):
                _invalid("code action context requires a diagnostics list")
            kinds = context.get("only", [""])
            wants_rewrite = lsp_actions.supports(kinds) and self._supports_rewrites
            wants_quick_fix = self._supports_quick_fixes and lsp_actions.supports(kinds, lsp_actions.FIX_KIND)
            wants_package_fix = (self.workspace_lookup is not None and wants_quick_fix
                                 and requested_range[0] == requested_range[1])
            if wants_package_fix:
                position = requested_range[0]
        if method in lsp_workspace.RENAME_METHODS and not self._supports_versioned_edits:
            return _error(request_id, -32803, "Rename requires versioned documentChanges support")
        if method == "textDocument/rename":
            new_name = _string(params.get("newName"))
            if not valid_name(new_name):
                _invalid("newName must be a supported pure identifier")
        try:
            token_result = None
            workspace_result: lsp_workspace.Answer = False
            if (method in lsp_workspace.METHODS or wants_package_fix) and workspace_lookup is not None:
                documents = self.documents.copy()
                desynchronized = self.desynchronized.copy()
                workspace_result = workspace_lookup(method, snapshot, position, documents, desynchronized,
                                                    include_declaration, new_name)
                if (self.documents != documents or self.desynchronized != desynchronized
                        or self.workspace_lookup is not workspace_lookup):
                    _reject_stale_reply()
                if workspace_result is False and (
                        method == "textDocument/definition" or self._is_workspace_input(uri)):
                    workspace_result = None
            if workspace_result is not False:
                result = workspace_result
            elif method == _PROBE and position is not None:
                from toolchain.proof_probe import checked_candidates, checked_premises

                offset = snapshot.lsp_position_to_byte(*position)
                if ("candidate" in params) == ("candidates" in params):
                    _invalid("expected either candidate or candidates")
                key = "candidates" if "candidates" in params else "candidate"
                expressions = checked_candidates(params[key]) if key == "candidates" else _string(params[key])
                attempt: dict[str, object] = {"action": "probe", "source": snapshot.text,
                                              "offset": offset, key: expressions}
                if "premises" in params:
                    attempt["premises"] = checked_premises(params["premises"])
                if workspace_probe is not None:
                    documents = self.documents.copy()
                    desynchronized = self.desynchronized.copy()
                    observation = workspace_probe(uri, attempt, documents, desynchronized)
                    if (self.documents != documents or self.desynchronized != desynchronized
                            or self.workspace_probe is not workspace_probe):
                        return _error(request_id, -32801, "Workspace changed during proof probe")
                elif proof_compiler is not None:
                    observation = proof_compiler(attempt)
                else:
                    return _error(request_id, -32601, "Method not found")
                if (observation.get("sourceHash") != snapshot.source_sha256
                        or self.documents.get(uri) is not snapshot or uri in self.desynchronized):
                    return _error(request_id, -32801, "Document changed during proof probe")
                if not observation.get("ok"):
                    error = _object(observation.get("error"))
                    if error.get("kind") in {"internal", "timeout"}:
                        return _error(request_id, -32803, "Proof probe failed or exceeded bounds")
                    _invalid(_string(error.get("message")))
                result = {**observation, "version": snapshot.version}
            elif method == "textDocument/formatting":
                result = formatting_edits(snapshot, self.formatter(snapshot.source))
            elif method == lsp_actions.METHOD and requested_range is not None:
                result = []
                if wants_rewrite or wants_quick_fix:
                    facts = self._inspect_snapshot(snapshot)
                    if facts is not None and wants_rewrite:
                        result.extend(lsp_actions.argument_names(snapshot, requested_range, facts, inspector))
                        if comparison := lsp_actions.actions(snapshot, requested_range):
                            result.extend(comparison)
                    if facts is None and wants_quick_fix and workspace_lookup is None:
                        result.extend(lsp_actions.spelling(snapshot, requested_range))
            elif method in {_SEMANTIC_FULL, _SEMANTIC_DELTA}:
                result, token_result = self._semantic_tokens(
                    snapshot, previous_result_id, method == _SEMANTIC_DELTA)
            elif method == "textDocument/prepareRename":
                result = prepare(snapshot, self._inspect_snapshot(snapshot), position)
            elif method == "textDocument/rename":
                result = rename(snapshot, self._inspect_snapshot(snapshot), position, new_name, inspector)
            elif method == "textDocument/hover" and position is not None and verification_hover is not None:
                try:
                    result = verification_hover(snapshot.source, snapshot.lsp_position_to_byte(*position))
                except (RuntimeError, ValueError) as error:
                    raise InspectionError("Verification evidence unavailable") from error
            elif method in lsp_discovery.METHODS:
                result = self._discover(snapshot, method, position, completer)
            else:
                result = project_inspection(snapshot, self._inspect_snapshot(snapshot), method,
                                            position, include_declaration, requested_range)
                if (method == "textDocument/hover" and result is None and position is not None
                        and proof_compiler is not None):
                    result = lsp_proofs.hover(snapshot, position, proof_compiler)
            if (self.documents.get(uri) is not snapshot or uri in self.desynchronized
                    or self.inspector is not inspector or self.completer is not completer
                    or self.proof_compiler is not proof_compiler
                    or self.verification_hover is not verification_hover
                    or self._inspection_generation != inspection_generation):
                _reject_stale_reply()
            reply: dict[str, object] = {"jsonrpc": "2.0", "id": request_id, "result": result}
            encode_message(reply)
        except (InspectionError, FrameError, OSError, subprocess.SubprocessError):
            # Keep errors below the smallest valid request, even with a near-limit string ID.
            return _error(request_id, -32803, "Inspection failed or exceeded bounds")
        else:
            if token_result is not None:
                self._semantic_token_results[uri] = token_result
                self._token_result_serial += 1
            return reply

    def handle(self, message: dict[str, object]) -> list[dict[str, object]]:
        if self.exit_code is not None:
            return []
        request = "id" in message
        request_id = message.get("id")
        method = message.get("method")
        if (message.get("jsonrpc") != "2.0" or not isinstance(method, str)
                or (request and not (isinstance(request_id, str) or type(request_id) is int))):
            return [_error(None, -32600, "Invalid Request")]
        if method == "exit" and not request:
            self.invalidate_inspections()
            self.exit_code = 0 if self.shutdown else 1
            return []
        if not self.initialized and method != "initialize":
            return [_error(request_id, -32002, "Server not initialized")] if request else []
        if self.shutdown:
            return [_error(request_id, -32600, "Server has shut down")] if request else []
        try:
            params_value = message.get("params")
            params = {} if params_value is None else _object(params_value)
            if method == "initialize" and request:
                if self.initialized:
                    return [_error(request_id, -32600, "Server already initialized")]
                capabilities = _object(params.get("capabilities", {}))
                general = _object(capabilities.get("general", {}))
                encodings = general.get("positionEncodings", ["utf-16"])
                if not isinstance(encodings, list) or not all(isinstance(e, str) for e in encodings):
                    _invalid("invalid positionEncodings")
                text_capabilities = _object(capabilities.get("textDocument", {}))
                workspace = _object(capabilities.get("workspace", {}))
                workspace_edits = _object(workspace.get("workspaceEdit", {}))
                supports_versioned_edits = workspace_edits.get("documentChanges", False)
                if type(supports_versioned_edits) is not bool:
                    _invalid("documentChanges capability must be a boolean")
                code_actions = _object(text_capabilities.get("codeAction", {}))
                literals = _object(code_actions.get("codeActionLiteralSupport", {}))
                kinds = _object(literals.get("codeActionKind", {}))
                action_kinds = kinds.get("valueSet", [])
                supports_rewrites = lsp_actions.supports(action_kinds) and supports_versioned_edits
                supports_quick_fixes = supports_versioned_edits and lsp_actions.supports(action_kinds, lsp_actions.FIX_KIND)
                semantic_tokens = _object(text_capabilities.get("semanticTokens", {}))
                token_requests = _object(semantic_tokens.get("requests", {}))
                full_tokens = token_requests.get("full", False)
                supports_token_deltas = False
                if isinstance(full_tokens, dict):
                    supports_token_deltas = full_tokens.get("delta", False)
                    if type(supports_token_deltas) is not bool:
                        _invalid("semantic token delta capability must be a boolean")
                elif type(full_tokens) is not bool:
                    _invalid("semantic token full capability must be a boolean or object")
                # UTF-16 is mandatory in LSP even when omitted from the offer.
                reply: dict[str, object] = {"jsonrpc": "2.0", "id": request_id, "result": {
                    "capabilities": {"positionEncoding": "utf-16", "hoverProvider": True,
                        "definitionProvider": True, "referencesProvider": True, "documentSymbolProvider": True,
                        "inlayHintProvider": True,
                        "completionProvider": {"resolveProvider": False},
                        "signatureHelpProvider": {"triggerCharacters": ["(", ","],
                                                  "retriggerCharacters": [","]},
                        "documentFormattingProvider": True,
                        "semanticTokensProvider": {
                            "legend": {"tokenTypes": list(SEMANTIC_TOKEN_TYPES),
                                       "tokenModifiers": list(SEMANTIC_TOKEN_MODIFIERS)},
                            "full": {"delta": True}, "range": False},
                        "textDocumentSync": {
                        "openClose": True, "change": 2, "save": {"includeText": False}}},
                    "serverInfo": {"name": "HoldFast pure prototype (unqualified)", "version": "0"}}}
                if supports_versioned_edits:
                    _object(_object(reply.get("result")).get("capabilities"))["renameProvider"] = {
                        "prepareProvider": True}
                if supports_rewrites or supports_quick_fixes:
                    advertised_actions = ([lsp_actions.KIND] if supports_rewrites else [])
                    if supports_quick_fixes:
                        advertised_actions.append(lsp_actions.FIX_KIND)
                    _object(_object(reply.get("result")).get("capabilities"))["codeActionProvider"] = {
                        "codeActionKinds": advertised_actions}
                if self.workspace_symbols is not None:
                    _object(_object(reply.get("result")).get("capabilities"))["workspaceSymbolProvider"] = True
                if self.proof_compiler is not None or self.workspace_probe is not None:
                    from toolchain.proof_probe import MAX_CANDIDATES

                    _object(_object(reply.get("result")).get("capabilities"))["experimental"] = {
                        "probeProof": True, "probeProofMaxCandidates": MAX_CANDIDATES, "probeProofPremises": True}
                try:
                    encode_message(reply)
                except (FrameError, UnicodeError):
                    return [_error(request_id, -32803, "Initialization reply exceeds bounds")]
                self.initialized = True
                self._supports_token_deltas = supports_token_deltas
                self._supports_versioned_edits = supports_versioned_edits
                self._supports_rewrites = supports_rewrites
                self._supports_quick_fixes = supports_quick_fixes
                return [reply]
            if method == "shutdown" and request:
                self.invalidate_inspections()
                self.shutdown = True
                self.documents.clear()
                self.desynchronized.clear()
                self.received_versions.clear()
                return [{"jsonrpc": "2.0", "id": request_id, "result": None}]
            if request:
                if method == _PROBE and (self.proof_compiler is not None or self.workspace_probe is not None):
                    return [self._handle_document_request(request_id, method, params)]
                if method == lsp_workspace.SYMBOL_METHOD:
                    return [self._handle_workspace_symbols(request_id, params)]
                if method in METHODS or method in ({"textDocument/formatting", _SEMANTIC_DELTA, lsp_actions.METHOD}
                                                   | lsp_workspace.RENAME_METHODS | lsp_discovery.METHODS):
                    return [self._handle_document_request(request_id, method, params)]
                return [_error(request_id, -32601, "Method not found")]
            if method == "initialized":
                self.ready = True
                return []
            if method == "$/cancelRequest":
                return []
            if not self.ready:
                _invalid("initialized notification is required before document work")
            if method in {"workspace/didChangeConfiguration", "workspace/didChangeWatchedFiles"}:
                self.invalidate_inspections()
                output: list[dict[str, object]] = []
                for uri, old in list(self.documents.items()):
                    if uri in self.desynchronized:
                        continue
                    snapshot = self._new_snapshot(uri, old.version, old.text)
                    self.documents[uri] = snapshot
                    if self.workspace_checker is None:
                        output.append(self._diagnostic_notification(snapshot))
                return self._package_notifications() if self.workspace_checker is not None else output
            if method not in {"textDocument/didOpen", "textDocument/didChange",
                              "textDocument/didSave", "textDocument/didClose"}:
                return []
            document = _object(params.get("textDocument"))
            uri = _string(document.get("uri"))
            if method == "textDocument/didOpen":
                if uri in self.documents or len(self.documents) >= MAX_DOCUMENTS:
                    _invalid("duplicate open or document count exceeds limit")
                is_workspace_input = self._is_workspace_input(uri)
                if document.get("languageId") != "holdfast" and not (
                        is_workspace_input and document.get("languageId") == "json"):
                    _invalid("expected HoldFast languageId")
                version = _integer(document.get("version"))
                text = _string(document.get("text"))
                if self.workspace_lookup is not None and len(text.encode("utf-8")) > MAX_SOURCE_BYTES:
                    # Keep a desynchronized slot so package queries cannot silently use the disk copy.
                    self.documents[uri] = self._new_snapshot(uri, version, "")
                    self.received_versions[uri] = version
                    _invalid("input overlay exceeds the document limit")
                snapshot = self._new_snapshot(uri, version, text)
                self.received_versions[uri] = snapshot.version
            else:
                if uri not in self.documents:
                    _invalid("document is not open")
                old = self.documents[uri]
                if method == "textDocument/didClose":
                    self._inspection_cache.pop(uri, None)
                    self._semantic_token_results.pop(uri, None)
                    del self.documents[uri]
                    self.desynchronized.discard(uri)
                    del self.received_versions[uri]
                    self.generation += 1
                    return [self._empty_diagnostic_notification(uri), *self._package_notifications()]
                if method == "textDocument/didSave":
                    self._inspection_cache.pop(uri, None)
                    self._semantic_token_results.pop(uri, None)
                    if uri in self.desynchronized:
                        return [self._empty_diagnostic_notification(uri)]
                    return self._updated(old)
                version = _integer(document.get("version"))
                if version <= self.received_versions[uri]:
                    _invalid("document version must strictly increase")
                # Track newer refused versions. Resynchronization needs a still-newer full update.
                self.received_versions[uri] = version
                snapshot = self._apply_changes(old, version, params.get("contentChanges"))
            self._inspection_cache.pop(uri, None)
            self.documents[uri] = snapshot
            self.desynchronized.discard(uri)
            return self._updated(snapshot)
        except ValueError as error:
            if request:
                return [_error(request_id, -32602, str(error)[:256])]
            print(f"holdfast-lsp: ignored {method}: {str(error)[:256]}", file=sys.stderr)
            match message.get("params"):
                case {"textDocument": {"uri": str(uri)}} if uri in self.documents:
                    self._inspection_cache.pop(uri, None)
                    self._semantic_token_results.pop(uri, None)
                    self.desynchronized.add(uri)
                    return [self._empty_diagnostic_notification(uri), *self._package_notifications()]
                case _:
                    return []


def serve(input_stream: BinaryIO, output_stream: BinaryIO,
          *, transcript: list[dict[str, object]] | None = None,
          proof_compiler: lsp_proofs.Compiler | None = None,
          verification_hover: VerificationHover | None = None,
          clause_checker: Callable[[SourceSnapshot], list[dict[str, object]]] | None = None,
          workspace_checker: lsp_workspace.Diagnostics | None = None,
          workspace_probe: lsp_workspace.Probe | None = None,
          workspace_lookup: lsp_workspace.Lookup | None = None,
          workspace_symbols: lsp_workspace.Symbols | None = None) -> int:
    server = Server(proof_compiler=proof_compiler, clause_checker=clause_checker,
                    workspace_checker=workspace_checker,
                    workspace_probe=workspace_probe,
                    verification_hover=verification_hover,
                    workspace_lookup=workspace_lookup, workspace_symbols=workspace_symbols)
    try:
        while server.exit_code is None:
            raw = read_frame(input_stream)
            if raw is None:
                return 1
            decoded: dict[str, object] | None = None
            try:
                decoded = decode_message(raw)
            except FrameError:
                raise
            except MessageError:
                replies = [_error(None, -32600, "Invalid Request")]
            except ValueError:
                replies = [_error(None, -32700, "Parse error")]
            else:
                replies = server.handle(decoded)
            if transcript is not None:
                transcript.append({"index": len(transcript), "direction": "client_to_server",
                                   "body_bytes": len(raw),
                                   "body_sha256": sha256_bytes(raw),
                                   "message": decoded})
            for reply in replies:
                encoded = encode_message(reply)
                if transcript is not None:
                    transcript.append({"index": len(transcript), "direction": "server_to_client",
                                       "frame_bytes": len(encoded),
                                       "frame_sha256": sha256_bytes(encoded),
                                       "message": reply})
                output_stream.write(encoded)
            output_stream.flush()
    except (FrameError, OSError, ValueError) as error:
        print(f"holdfast-lsp: session closed: {str(error)[:256]}", file=sys.stderr)
        return 1
    return server.exit_code
