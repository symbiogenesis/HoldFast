# SPDX-License-Identifier: Apache-2.0
"""Bounded LSP navigation and rename through the checked mathematical package resolver."""

import json
import re
import sys
from bisect import bisect_right
from collections.abc import Callable, Mapping, Sequence, Set
from dataclasses import dataclass, field, replace
from os.path import normpath
from pathlib import Path
from typing import TYPE_CHECKING, Literal, cast

from toolchain import lsp_actions, lsp_symbol_search
from toolchain._isolated_worker import IsolatedBatchWorker, write_batch_reply
from toolchain.ast import MAX_SOURCE_BYTES, HoldFastError, SourceSites, trivia_end
from toolchain.elaborate_types import CheckedElaboration, PackageScope
from toolchain.hashing import sha256_bytes
from toolchain.lsp_rename import valid_name
from toolchain.lsp_services import InspectionError, Position
from toolchain.package_navigation import (
    Declaration,
    Navigation,
    Site,
    covers_scalar_uses,
)
from toolchain.protocol_json import MAX_BODY_BYTES, decode_message, encode_body
from toolchain.source import SourceSnapshot, valid_source_offset
from toolchain.surface_syntax import nodes

if TYPE_CHECKING:
    from toolchain import packages, parser
    from toolchain.content_mapping import MappedModule
    from toolchain.contract_diff import Node
    from toolchain.elaborate import ProviderReplay

type Result = dict[str, object] | list[dict[str, object]] | None
# False means the document is outside this closure. Null is a checked miss within it.
type Answer = Result | Literal[False]
type Lookup = Callable[
    [str, SourceSnapshot, Position | None, Mapping[str, SourceSnapshot], Set[str], bool, str], Answer,
]
type Symbols = Callable[[str, Mapping[str, SourceSnapshot], Set[str]], Answer]
type Diagnostics = Callable[
    [Mapping[str, SourceSnapshot], Set[str]], dict[str, list[dict[str, object]]],
]
type Probe = Callable[
    [str, dict[str, object], Mapping[str, SourceSnapshot], Set[str]], dict[str, object],
]

SYMBOL_METHOD = "workspace/symbol"
PROBE_METHOD = "holdfast/probeProof"
_DIAGNOSTICS = "packageDiagnostics"
FIX_KIND = lsp_actions.FIX_KIND
RENAME_METHODS = frozenset({"textDocument/prepareRename", "textDocument/rename"})
METHODS = frozenset({"textDocument/definition", "textDocument/references", "textDocument/hover",
                     "textDocument/signatureHelp", "textDocument/documentSymbol", "textDocument/completion"}) | RENAME_METHODS
INPUT_METHODS = frozenset({"textDocument/definition", "textDocument/references", "textDocument/hover",
                           "textDocument/documentSymbol"})
_WORKER = IsolatedBatchWorker()
_TIMEOUT_SECONDS = 15
_MAX_ARGUMENT_CANDIDATES = 8
_MAX_REFERENCE_LOCATIONS = 256
_MAX_SYMBOL_LOCATIONS = 256
_SYMBOL_KINDS = {"function": 12, "definition": 12, "theorem": 14, "lemma": 14, "constant": 14}


def _local_path(uri: str) -> Path | None:
    if not uri.startswith("file://"):
        return None
    try:
        return Path(normpath(Path.from_uri(uri)))
    except ValueError:
        return None


def is_json_input(uri: str) -> bool:
    path = _local_path(uri)
    return path is not None and path.suffix.casefold() == ".json"


def lookup(workspace: Path, lock: Path, method: str, snapshot: SourceSnapshot, position: Position | None,
           documents: Mapping[str, SourceSnapshot], desynchronized: Set[str],
           include_declaration: bool, new_name: str = "") -> Answer:
    path = _local_path(snapshot.uri)
    if path is None or workspace not in path.parents:
        return False
    request: dict[str, object] = {"uri": snapshot.uri, "method": method, "include_declaration": include_declaration,
                                  "offset": None if position is None else snapshot.lsp_position_to_byte(*position)}
    if method in RENAME_METHODS:
        request["versions"] = {uri: document.version for uri, document in documents.items()}
        request["new_name"] = new_name
    if method == lsp_actions.METHOD:
        request["version"] = snapshot.version
    if method in ("textDocument/hover", "textDocument/completion", lsp_actions.METHOD) and position is not None:
        offset = snapshot.lsp_position_to_byte(*position)
        for match in re.finditer(rb"\?[A-Za-z_][A-Za-z_0-9]*", snapshot.source):
            if match.start() <= offset < match.end() or (offset == match.end() and method != "textDocument/hover"):
                request["proof"] = {"source": snapshot.text, "offset": match.start()}
                break
    if "proof" not in request and method in ("textDocument/completion", "textDocument/signatureHelp", lsp_actions.METHOD):
        request["source"] = snapshot.text
    return _request(workspace, lock, request, documents, desynchronized)


def probe(workspace: Path, lock: Path, uri: str, proof: dict[str, object],
          documents: Mapping[str, SourceSnapshot], desynchronized: Set[str]) -> dict[str, object]:
    result = _request(workspace, lock, {"method": PROBE_METHOD, "uri": uri, "proof": proof}, documents, desynchronized)
    if not isinstance(result, dict):
        raise InspectionError("Proof request needs an authored module in the locked closure")
    return result


def symbols(workspace: Path, lock: Path, query: str, documents: Mapping[str, SourceSnapshot],
            desynchronized: Set[str]) -> Answer:
    return _request(workspace, lock, {"query": query}, documents, desynchronized)


def diagnostics(workspace: Path, lock: Path, documents: Mapping[str, SourceSnapshot],
                desynchronized: Set[str]) -> dict[str, list[dict[str, object]]]:
    """Check open sources together and withdraw all findings on an unavailable closure."""
    if not documents or desynchronized:
        return {}
    sources = {uri: doc.text for uri, doc in documents.items()
               if (path := _local_path(uri)) is not None and workspace in path.parents and path.suffix == ".hf"}
    if not sources:
        return {}
    try:
        answer = _request(workspace, lock, {"method": _DIAGNOSTICS, "sources": sources}, documents, desynchronized)
    except ValueError:
        return {}
    if not isinstance(answer, dict):
        return {}
    uri = cast("str", answer["uri"])
    document = documents[uri]
    diagnostic = cast("dict[str, object]", answer["diagnostic"])
    data = cast("dict[str, object]", diagnostic["data"])
    if data["source_sha256"] != document.source_sha256:
        return {}
    data.update(snapshot=document.identity, generation=document.generation)
    return {uri: [diagnostic]}


def _request(workspace: Path, lock: Path, payload: Mapping[str, object], documents: Mapping[str, SourceSnapshot],
             desynchronized: Set[str]) -> Answer:
    overlays = {
        uri: None if uri in desynchronized else document.source_sha256
        for uri, document in documents.items()
    }
    request = encode_body({**payload, "overlays": overlays})
    tools = Path(__file__).resolve().parents[1]
    script = (f"import sys; sys.path.insert(0, {str(tools)!r}); "
              "from toolchain.lsp_workspace import serve_batch; serve_batch()")
    args = [sys.executable, "-I", "-c", script, str(workspace), str(lock)]
    try:
        response = _WORKER.run(
            command=args, key=tuple(args), header=request + b"\n", payload=b"",
            timeout_seconds=_TIMEOUT_SECONDS, max_body_bytes=MAX_BODY_BYTES,
            error_message="Locked package navigation unavailable",
        )
        return cast("Answer", decode_message(response)["result"])
    except ValueError as error:
        raise InspectionError("Locked package navigation unavailable") from error


@dataclass(frozen=True)
class _Signature:
    label: str
    parameters: tuple[str, ...] = ()
    literal: str | None = None


@dataclass(frozen=True)
class _Call:
    start: int
    end: int
    commas: tuple[int, ...]
    name: Site | None
    target: Site | None
    arguments: tuple[Site, ...]
    caller_parameters: tuple[Site, ...]


def _scalar_discovery(module: str, declarations: Sequence[Node], source: bytes, targets: Mapping[Site, Site],
                      signatures: dict[Site, _Signature]) -> tuple[_Call, ...]:
    """Join the checked scalar syntax to elaborator identities without resolving spellings again."""
    def type_name(node: object) -> str:
        return str(cast("Node", cast("Node", node)["name"])["text"])

    calls: list[_Call] = []
    for declaration in declarations:
        if declaration["kind"] != "definition":
            continue
        name = cast("Node", declaration["name"])
        result = type_name(declaration["result"])
        labels: list[str] = []
        parameters: list[Site] = []
        for parameter in cast("Sequence[Node]", declaration["parameters"]):
            label = ("const " if parameter.get("const") is True else "") + type_name(parameter["type"])
            if (binder := cast("Node | None", parameter["name"])) is not None:
                label += " " + str(binder["text"])
                parameters.append(Site.at(module, binder))
                signatures[parameters[-1]] = _Signature(label)
            labels.append(label)
        header = f"definition {result} {name['text']}({', '.join(labels)})"
        literal = None
        value = cast("Node", declaration["value"])
        if not labels and value["kind"] in {"nat", "bool"}:
            start, end = cast("Sequence[int]", value["span"])
            literal = source[start:end].decode("utf-8")
        signatures[Site.at(module, name)] = _Signature(header, tuple(labels), literal)
        calls.extend(_scalar_calls(module, source, targets, value, tuple(parameters)))
    return tuple(calls)


def _scalar_calls(module: str, source: bytes, targets: Mapping[Site, Site], body: parser.Json,
                  parameters: tuple[Site, ...]) -> list[_Call]:
    calls: list[_Call] = []
    for node in nodes(body):
        if node["kind"] != "call":
            continue
        callee = cast("Mapping[str, object]", node["callee"])
        opening = trivia_end(source, Site.at(module, callee).end, block_comments=True)
        while callee["kind"] == "group":
            callee = cast("Mapping[str, object]", callee["value"])
        use = Site.at(module, cast("Mapping[str, object]", callee["name"])) if "name" in callee else None
        closing = Site.at(module, node).end - 1
        arguments = cast("Sequence[Mapping[str, object]]", node["arguments"])
        commas = tuple(trivia_end(source, Site.at(module, arg).end, block_comments=True) for arg in arguments[:-1])
        if (not source.startswith(b"(", opening) or not source.startswith(b")", closing)
                or any(not source.startswith(b",", comma) for comma in commas)):
            raise InspectionError("Call delimiters differ from the checked syntax")
        calls.append(_Call(opening + 1, closing, commas, use, targets.get(use) if use else None,
                           tuple(Site.at(module, arg) for arg in arguments), parameters))
    return calls


@dataclass(frozen=True)
class _NavigationSnapshot:
    """Only the checked facts needed to answer queries for one locked closure."""

    lock_bytes: bytes
    paths: Mapping[str, Path]
    sources: Mapping[str, bytes]
    mappings: Mapping[str, MappedModule]
    overlay_sha256: Mapping[str, str]
    declarations: Mapping[Site, Declaration]
    search: Mapping[Site, lsp_symbol_search.Fields]
    references: frozenset[tuple[Site, Site]]
    complete_references: bool
    signatures: Mapping[Site, _Signature]
    calls: Mapping[str, tuple[_Call, ...]]
    scopes: Mapping[str, PackageScope]


@dataclass(frozen=True)
class _PackageRequest:
    """Share a parser, raw syntax and a provider prefix within one lookup."""

    root: Path
    workspace: Path
    lock: Path
    compiled: parser.Build
    syntax: packages.SyntaxCache = field(default_factory=dict)
    providers: ProviderReplay | None = None

    def alternatives(self, module: str, count: int) -> _PackageRequest:
        from toolchain.elaborate import ProviderReplay

        return replace(self, providers=ProviderReplay(module)) if count > 1 else self

    def check(self, navigation: Navigation, *, closure: packages.Closure | None = None,
              inspection: packages.Inspection | None = None) -> tuple[bytes, packages.Closure, dict[str, CheckedElaboration]]:
        from toolchain import packages

        return packages.checked_modules(self.root, self.workspace, self.lock, navigation=navigation, closure=closure,
                                        inspection=inspection, compiled=self.compiled, syntax_cache=self.syntax)

    def recheck(self, snapshot: _NavigationSnapshot) -> None:
        from toolchain import packages

        packages.recheck_locked_inputs(self.root, self.workspace, self.lock, snapshot.lock_bytes, compiled=self.compiled)

    def ast(self, module: str) -> Node:
        """Borrow the parsed tree from the just-completed package check within this request."""
        return cast("Node", self.syntax[module][2]["ast"])

    def scalar_targets(self, navigation: Navigation, modules: Set[str]) -> dict[Site, Site] | None:
        targets = dict(navigation.references)
        if len(targets) != len(navigation.references):
            return None
        if all(covers_scalar_uses(module, self.ast(module), targets.keys(), qualified_imports=True)
               for module in modules):
            return targets
        return None


def _build_snapshot(batch: _PackageRequest, inspection: packages.Inspection | None = None) -> _NavigationSnapshot:
    from toolchain import packages

    nav = Navigation()
    lock_bytes, closure, outputs = batch.check(nav, inspection=inspection)
    paths = {}
    owners = {}
    for name, raw in packages._object(closure.lock["packages"], "packages").items():
        package = packages._object(raw, "package")
        for module in packages.module_names(package):
            owners[module] = f"{name}@{package['revision']}"
        for module, filename in packages._object(package["modules"], "modules").items():
            paths[module] = batch.workspace / name / str(package["revision"]) / str(filename)
    digests = {module: output.source_sha256 for module, output in outputs.items()}
    for module, mapped in closure.mappings.items():
        names = {decl.name for site, decl in nav.declarations.items() if site.module == module}
        if (set(mapped.origins) != names or mapped.source != closure.sources[module]
                or any(start >= end or not valid_source_offset(start, mapped.raw)
                       or not valid_source_offset(end, mapped.raw) for start, end in mapped.origins.values())):
            raise InspectionError("Mapped declarations differ from their input origins")
        paths[module] = mapped.path
        digests[module] = sha256_bytes(mapped.raw)
    if len(set(paths.values())) != len(paths):
        raise InspectionError("Ambiguous package navigation path")
    targets = batch.scalar_targets(nav, outputs.keys())
    signatures: dict[Site, _Signature] = {}
    calls: dict[str, tuple[_Call, ...]] = {}
    search = {}
    for module in outputs:
        declarations = cast("Sequence[Node]", batch.ast(module)["declarations"])
        for node in declarations:
            if node["kind"] in _SYMBOL_KINDS:
                site = Site.at(module, cast("Node", node["name"]))
                if site in nav.declarations:
                    search[site] = lsp_symbol_search.extract(owners[module], module, closure.sources[module], node)
        if targets is not None or module in closure.mappings:
            calls[module] = _scalar_discovery(module, declarations, closure.sources[module], targets or {}, signatures)
    return _NavigationSnapshot(
        lock_bytes=lock_bytes,
        paths=frozendict(paths),
        sources=frozendict(closure.sources),
        mappings=frozendict(closure.mappings),
        overlay_sha256=frozendict(digests),
        declarations=frozendict(nav.declarations),
        search=frozendict(search),
        references=frozenset(nav.references),
        complete_references=targets is not None,
        signatures=frozendict(signatures),
        calls=frozendict(calls),
        scopes=frozendict(closure.scopes),
    )


class _WorkspaceSession:
    """One sequential worker rechecks package inputs before sharing navigation facts."""

    def __init__(self, workspace: Path, lock: Path) -> None:
        self.workspace = workspace
        self.lock = lock
        self._snapshot: _NavigationSnapshot | None = None

    def lookup(self, request: dict[str, object]) -> Answer:
        from toolchain import packages, parser

        root = Path(__file__).resolve().parents[2]
        if request.get("method") == _DIAGNOSTICS:
            from toolchain import package_diagnostics

            return package_diagnostics.check(root, self.workspace, self.lock, request)
        with parser.cached_build(root) as compiled:
            batch = _PackageRequest(root, self.workspace, self.lock, compiled)
            # Mutable elaborators stay inside this request. Only navigation facts can survive it.
            inspection = packages.Inspection(None) if "proof" in request else None
            snapshot = self._snapshot
            if (inspection is not None or snapshot is None
                    or packages._read(self.lock, packages.MAX_INPUT_BYTES) != snapshot.lock_bytes):
                snapshot = _build_snapshot(batch, inspection)
            else:
                batch.recheck(snapshot)
            if inspection is None:
                self._snapshot = snapshot
                return _lookup(snapshot, request, batch)
            result = _lookup(snapshot, request, batch, inspection)
            batch.recheck(snapshot)
            self._snapshot = snapshot
            return result


def _locations(snapshot: _NavigationSnapshot, sites: Sequence[tuple[Site, str]]) -> list[dict[str, object]]:
    documents: dict[str, SourceSnapshot] = {}
    locations: list[dict[str, object]] = []
    for site, name in sites:
        source = snapshot.sources[site.module]
        if source[site.start:site.end] != name.encode("utf-8"):
            raise InspectionError("Package navigation differs from its authored source")
        start, end = site.start, site.end
        if mapped := snapshot.mappings.get(site.module):
            if site not in snapshot.declarations or name not in mapped.origins:
                raise InspectionError("Missing input origin for a mapped declaration")
            source = mapped.raw
            start, end = mapped.origins[name]
        if site.module not in documents:
            documents[site.module] = SourceSnapshot(snapshot.paths[site.module].as_uri(), 0, source.decode("utf-8"), 1)
        document = documents[site.module]
        locations.append({"uri": document.uri, "range": {"start": document.byte_to_lsp_position(start),
                                                         "end": document.byte_to_lsp_position(end)}})
    return locations


def _symbols(snapshot: _NavigationSnapshot, query: str, module: str | None = None) -> list[dict[str, object]]:
    filters = lsp_symbol_search.filters(query)
    folded = query.casefold()
    matches = []
    for site, declaration in sorted(snapshot.declarations.items()):
        if (module is not None and site.module != module) or declaration.emitted is None or declaration.kind not in _SYMBOL_KINDS:
            continue
        if filters:
            fields = snapshot.search.get(site)
            if fields is None:
                raise InspectionError("Missing checked signature for workspace symbol")
            if not all(test(fields) for test in filters):
                continue
        elif folded not in declaration.name.casefold():
            continue
        matches.append((site, declaration))
        if len(matches) > _MAX_SYMBOL_LOCATIONS:
            raise InspectionError("Package symbol result exceeds its location budget")
    locations = _locations(snapshot, [(site, declaration.name) for site, declaration in matches])
    return [{"name": declaration.name, "kind": _SYMBOL_KINDS[declaration.kind],
             "containerName": site.module, "location": location}
            for (site, declaration), location in zip(matches, locations, strict=True)]


def _signature_help(snapshot: _NavigationSnapshot, module: str, offset: int) -> Result:
    call = min((item for item in snapshot.calls.get(module, ()) if item.start <= offset <= item.end),
               key=lambda item: item.end - item.start, default=None)
    if call is None or call.target is None or call.target not in snapshot.signatures:
        return None
    signature = snapshot.signatures[call.target]
    result: dict[str, object] = {
        "signatures": [{"label": signature.label, "documentation": f"Module {call.target.module}",
                        "parameters": [{"label": label} for label in signature.parameters]}],
        "activeSignature": 0,
    }
    if signature.parameters:
        result["activeParameter"] = sum(comma < offset for comma in call.commas)
    return result


@dataclass(frozen=True)
class _Repair:
    title: str
    label: str
    kind: int
    detail: str
    edit: dict[str, object]


def _recover_call(snapshot: _NavigationSnapshot, module: str, offset: int, overlay: bytes) -> _Repair | None:
    """Recover a single deletion that ends at a checked name, argument or delimiter."""
    source = snapshot.sources[module]
    end = offset + len(source) - len(overlay)
    if end <= offset or source[:offset] != overlay[:offset] or source[end:] != overlay[offset:]:
        return None
    document = SourceSnapshot(snapshot.paths[module].as_uri(), 0, source.decode("utf-8"), 1)
    calls = snapshot.calls.get(module, ())
    for call in calls:
        use, target = call.name, call.target
        if (use is None or target is None or offset < use.start or end != use.end
                or target not in snapshot.signatures):
            continue
        name = snapshot.declarations[target].name
        if source[use.start:use.end] != name.encode("utf-8"):
            raise InspectionError("Completion differs from the resolved name")
        span = {"start": document.byte_to_lsp_position(use.start), "end": document.byte_to_lsp_position(offset)}
        return _Repair(f"Restore {name} from locked source", name, 3,
                       f"{snapshot.signatures[target].label}\nModule {target.module}", {"range": span, "newText": name})
    for call in sorted(calls, key=lambda item: item.end - item.start):
        target = call.target
        if target is None or target not in snapshot.signatures:
            continue
        if end == offset + 1 and offset in (call.start - 1, *call.commas, call.end):
            point = document.byte_to_lsp_position(offset)
            token = source[offset:offset + 1].decode("ascii")
            name = snapshot.declarations[target].name
            edit = {"range": {"start": point, "end": point}, "newText": token}
            return _Repair(f"Restore '{token}' in the call to {name} from locked source", token, 24,
                           f"{snapshot.signatures[target].label}\nModule {target.module}", edit)
        for index, arg in enumerate(call.arguments, 1):
            if offset < arg.start or end != arg.end:
                continue
            point = document.byte_to_lsp_position(offset)
            expression = source[arg.start:arg.end].decode("utf-8")
            name = snapshot.declarations[target].name
            edit = {"range": {"start": point, "end": point}, "newText": source[offset:arg.end].decode("utf-8")}
            return _Repair(f"Restore argument {index} of {name} from locked source",
                           expression.splitlines()[0][:128], 12,
                           f"{snapshot.signatures[target].label}\nModule {target.module}", edit)
        if ((end == call.end + 1 or (end == call.end and call.arguments))
                and (offset == call.start or offset - 1 in call.commas or any(offset == arg.start for arg in call.arguments))):
            point = document.byte_to_lsp_position(offset)
            text = source[offset:end].decode("utf-8")
            edit = {"range": {"start": point, "end": point}, "newText": text}
            name = snapshot.declarations[target].name
            return _Repair(f"Restore the rest of the call to {name} from locked source",
                           text.strip().splitlines()[0][:128], 12,
                           f"{snapshot.signatures[target].label}\nModule {target.module}", edit)
    return None


def _replay_edit(snapshot: _NavigationSnapshot, batch: _PackageRequest,
                 sources: dict[str, bytes]) -> tuple[Navigation, dict[str, CheckedElaboration]]:
    from toolchain import packages

    candidate = packages.Closure(json.loads(snapshot.lock_bytes), sources, dict(snapshot.scopes), set(),
                                 mappings=dict(snapshot.mappings))
    navigation = Navigation()
    if batch.providers is not None:
        # Every candidate uses the same locked bytes. The argument and proof
        # handlers revalidate the full closure before returning any choices.
        if packages._read(batch.lock, packages.MAX_INPUT_BYTES) != snapshot.lock_bytes:
            raise InspectionError("Lock changed while checking an edit")
        outputs, _ = packages._elaborate_sources(batch.compiled, candidate, navigation, batch.syntax,
                                                providers=batch.providers)
        return navigation, outputs
    raw, _, outputs = batch.check(navigation, closure=candidate)
    if raw != snapshot.lock_bytes:
        raise InspectionError("Lock changed while checking an edit")
    return navigation, outputs


def _checked_edit(snapshot: _NavigationSnapshot, batch: _PackageRequest, sources: dict[str, bytes]) -> Navigation:
    navigation, outputs = _replay_edit(snapshot, batch, sources)
    if batch.scalar_targets(navigation, outputs.keys()) is None:
        raise InspectionError("Edit lost complete package coverage")
    return navigation


def _check_argument(snapshot: _NavigationSnapshot, batch: _PackageRequest, arg: Site, parameter: Site) -> None:
    """Allow only the selected expression to lose references and bind the new use to its exact parameter."""
    source = snapshot.sources[arg.module]
    replacement = snapshot.declarations[parameter].name.encode("utf-8")
    candidate = source[:arg.start] + replacement + source[arg.end:]
    if len(candidate) > MAX_SOURCE_BYTES:
        raise InspectionError("Completed module exceeds the source budget")
    navigation = _checked_edit(snapshot, batch, {**snapshot.sources, arg.module: candidate})
    _check_binding(snapshot, navigation, arg, replacement, parameter)


def _check_binding(snapshot: _NavigationSnapshot, navigation: Navigation, original: Site,
                   replacement: bytes, binding: Site) -> None:
    """Retain all other recorded bindings and check the exact target of the replacement name."""
    end = original.start + len(replacement)
    delta = end - original.end

    def shifted(site: Site) -> Site:
        if site.module != original.module or site.end <= original.start:
            return site
        if site.start < original.end:
            raise InspectionError("Completion crosses a declaration or use")
        return Site(site.module, site.start + delta, site.end + delta)

    expected = {(shifted(use), shifted(target)) for use, target in snapshot.references
                if not (use.module == original.module and original.start <= use.start and use.end <= original.end)}
    start = end - len(replacement.rsplit(b".", 1)[-1])
    expected.add((Site(original.module, start, end), shifted(binding)))
    if ({shifted(site): decl for site, decl in snapshot.declarations.items()} != navigation.declarations
            or expected != navigation.references):
        raise InspectionError("Completion changed another binding or missed its intended declaration")


def _argument_choices(snapshot: _NavigationSnapshot, module: str, document: SourceSnapshot, offset: int,
                      batch: _PackageRequest) -> tuple[list[_Repair], int]:
    """Check a new identifier prefix in place of one complete argument against the whole locked package."""
    source = snapshot.sources[module]
    previous_end = offset + len(source) - len(document.source)
    if previous_end <= 0 or source[previous_end:] != document.source[offset:]:
        raise InspectionError("Open module differs beyond the selected call")
    for call in snapshot.calls.get(module, ()):
        target = call.target
        if target is None or target not in snapshot.signatures:
            continue
        for index, arg in enumerate(call.arguments, 1):
            if arg.end != previous_end or arg.start >= offset or source[:arg.start] != document.source[:arg.start]:
                continue
            prefix = document.source[arg.start:offset].decode("utf-8")
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", prefix):
                continue
            candidates = [site for site in call.caller_parameters if snapshot.declarations[site].name.startswith(prefix)
                          and snapshot.declarations[site].name != prefix]
            if len(candidates) > _MAX_ARGUMENT_CANDIDATES:
                raise InspectionError("Call argument exceeds the completion candidate budget")
            span = {"start": document.byte_to_lsp_position(arg.start), "end": document.byte_to_lsp_position(offset)}
            choices = []
            alternatives = batch.alternatives(module, len(candidates))
            for site in candidates:
                try:
                    _check_argument(snapshot, alternatives, arg, site)
                except HoldFastError as error:
                    if error.kind != "type":
                        raise
                    continue
                name = snapshot.declarations[site].name
                title = f"Pass {name} as argument {index} of {snapshot.declarations[target].name}"
                detail = f"{snapshot.signatures[site].label}\n{snapshot.signatures[target].label}\nModule {target.module}"
                choices.append(_Repair(title, name, 6, detail, {"range": span, "newText": name}))
            if choices:
                if len(candidates) > 1:
                    batch.recheck(snapshot)
                return choices, arg.start
    raise InspectionError("No checked parameter matches this argument prefix")


def _check_rename(snapshot: _NavigationSnapshot, batch: _PackageRequest, target: Site, name: str,
                  sites: Mapping[str, list[Site]]) -> None:
    """Re-elaborate the candidate in the locked scopes and check every reference, including unedited ones."""
    sources = dict(snapshot.sources)
    replacement = name.encode("ascii")
    delta = len(replacement) - len(snapshot.declarations[target].name.encode("utf-8"))
    ends: dict[str, list[int]] = {}
    for module, occurrences in sites.items():
        if len(sources[module]) + delta * len(occurrences) > MAX_SOURCE_BYTES:
            raise InspectionError("Renamed module exceeds the source budget")
        source = bytearray(sources[module])
        for site in reversed(occurrences):
            source[site.start:site.end] = replacement
        sources[module] = bytes(source)
        ends[module] = [site.end for site in occurrences]

    def shifted(site: Site) -> Site:
        offsets = ends.get(site.module, [])
        return Site(site.module, site.start + delta * bisect_right(offsets, site.start),
                    site.end + delta * bisect_right(offsets, site.end))

    navigation = _checked_edit(snapshot, batch, sources)
    declarations = {shifted(site): (name if site == target else decl.name, decl.kind)
                    for site, decl in snapshot.declarations.items()}
    if declarations != {site: (decl.name, decl.kind) for site, decl in navigation.declarations.items()}:
        raise InspectionError("Rename changed a declaration")
    if navigation.references != {(shifted(use), shifted(binding)) for use, binding in snapshot.references}:
        raise InspectionError("Rename captured or rebound a source occurrence")


def _rename(snapshot: _NavigationSnapshot, request: dict[str, object], selected: Site, target: Site,
            batch: _PackageRequest) -> Result:
    if target not in snapshot.signatures:
        return None
    name = snapshot.declarations[target].name
    occurrences = sorted({target} | {use for use, binding in snapshot.references if binding == target})
    if any(site.module in snapshot.mappings for site in occurrences):
        return None
    if len(occurrences) > _MAX_REFERENCE_LOCATIONS:
        raise InspectionError("Package rename exceeds its location budget")
    sites: dict[str, list[Site]] = {}
    for site in occurrences:
        sites.setdefault(site.module, []).append(site)
    versions = cast("dict[str, int]", request["versions"])
    documents: dict[str, dict[str, object]] = {}
    for module in sites:
        uris = [uri for uri in versions if _local_path(uri) == snapshot.paths[module]]
        if len(uris) != 1 or type(versions[uris[0]]) is not int:
            raise InspectionError("Each edited module needs a unique open version")
        uri, = uris
        documents[module] = {"uri": uri, "version": versions[uri]}
    if request["method"] == "textDocument/prepareRename":
        return {"range": _locations(snapshot, [(selected, name)])[0]["range"], "placeholder": name}
    new_name = cast("str", request["new_name"])
    if not valid_name(new_name):
        raise InspectionError("Invalid package rename")
    if new_name == name:
        return {"documentChanges": []}
    _check_rename(snapshot, batch, target, new_name, sites)
    return {"documentChanges": [
        {"textDocument": documents[module], "edits": [{"range": location["range"], "newText": new_name}
         for location in _locations(snapshot, [(site, name) for site in uses])]}
        for module, uses in sites.items()
    ]}


def _quickfix(request: dict[str, object], title: str, edit: dict[str, object]) -> dict[str, object]:
    document = {"uri": request["uri"], "version": request["version"]}
    return {"title": title, "kind": FIX_KIND,
            "edit": {"documentChanges": [{"textDocument": document, "edits": [edit]}]}}


def _completions(choices: Sequence[_Repair]) -> dict[str, object]:
    return {"isIncomplete": True, "items": [
        {"label": item.label, "kind": item.kind, "detail": item.detail, "textEdit": item.edit} for item in choices
    ]}


def _proof_choices(snapshot: _NavigationSnapshot, inspection: packages.Inspection, module: str,
                   batch: _PackageRequest, result: dict[str, object], original: str,
                   span: dict[str, dict[str, int]], *, completing: bool) -> list[_Repair]:
    """Keep the original arguments and check each visible lemma or theorem against the exact package."""
    from toolchain import packages, proof_probe, solver_ledger

    source = snapshot.sources[module]
    offset = cast("int", result["offset"])
    end = offset + len(original.encode("utf-8"))
    ast = inspection.asts[module]
    operand = proof_probe._direct_by(ast, [offset, end])
    if operand is None or operand["kind"] != "call":
        return []
    callee = cast("dict[str, object]", operand["callee"])
    site = Site.at(module, callee)
    old = source[site.start:site.end].decode("utf-8")
    if site.start != offset or callee["kind"] not in ("name", "member") or not packages.MODULE.fullmatch(old):
        return []
    owners = [Site.at(module, node) for node in cast("list[dict[str, object]]", ast["declarations"])]
    owner, = (item for item in owners if item.start <= offset < item.end)
    visible = {decl.emitted: place for place, decl in snapshot.declarations.items()
               if decl.kind in ("lemma", "theorem") and decl.emitted is not None
               and (place.module != module or place.start < owner.start)}
    prefix = cast("str", result["hole"])[1:]
    names = sorted((name, visible[binding.term.value]) for name, binding in inspection.contexts[module].globals.items()
                   if binding.term.kind == "const" and isinstance(binding.term.value, str)
                   and binding.term.value in visible and name.rsplit(".", 1)[-1].startswith(prefix)
                   and name != old)
    if len(names) > proof_probe.MAX_CANDIDATES:
        if completing:
            raise InspectionError("Narrow the proof name prefix")
        return []
    choices = []
    batch = batch.alternatives(module, len(names))
    for name, target in names:
        replacement = name.encode("utf-8")
        expression = replacement + source[site.end:end]
        candidate = source[:offset] + expression + source[end:]
        if len(expression) > proof_probe.MAX_CANDIDATE_BYTES or len(candidate) > MAX_SOURCE_BYTES:
            continue
        try:
            navigation, outputs = _replay_edit(snapshot, batch, {**snapshot.sources, module: candidate})
        except HoldFastError as error:
            if error.kind not in ("name", "type"):
                raise
            continue
        if any(solver_ledger.ledger(output.gallina) for output in outputs.values()):
            continue
        _check_binding(snapshot, navigation, site, replacement, target)
        detail = f"Module {target.module}\nExpected {result['expected']}\nElaborated, awaiting kernel replay"
        choices.append(_Repair(f"Try proof with {name}", name, 3, detail,
                               {"range": span, "newText": expression.decode("utf-8")}))
    return choices


def _proof_result(snapshot: _NavigationSnapshot, request: dict[str, object], inspection: packages.Inspection,
                  module: str, overlays: dict[str, object], batch: _PackageRequest) -> Answer:
    from toolchain import packages, proof_probe

    uri = cast("str", request["uri"])
    proof = packages._object(request["proof"], "proof")
    document = SourceSnapshot(uri, 0, cast("str", proof["source"]), 1)
    if (overlays.get(uri) != document.source_sha256
            or sum(_local_path(key) == snapshot.paths[module] for key in overlays) != 1):
        raise InspectionError("Ambiguous or stale proof overlay")
    if request["method"] != PROBE_METHOD and document.source_sha256 == snapshot.overlay_sha256[module]:
        return False
    lock_hash = sha256_bytes(snapshot.lock_bytes)
    result, original = proof_probe.locked_attempt(
        proof, batch.compiled, inspection.contexts[module], inspection.asts[module], snapshot.scopes[module],
        lock_hash=lock_hash,
    )
    if request["method"] == PROBE_METHOD:
        return {**result, "module": module, "lockHash": lock_hash}
    start = cast("int", result["offset"])
    end = start + len(cast("str", result["hole"]))
    span = {"start": document.byte_to_lsp_position(start), "end": document.byte_to_lsp_position(end)}
    if request["method"] in ("textDocument/completion", lsp_actions.METHOD):
        completing = request["method"] == "textDocument/completion"
        choices = _proof_choices(snapshot, inspection, module, batch, result, original, span, completing=completing)
        if completing:
            return _completions(choices)
        restore = _quickfix(request, "Restore proof from locked source", {"range": span, "newText": original})
        return [restore, *(_quickfix(request, item.title, item.edit) for item in choices)]
    detail = f"Named proof hole {result['hole']} (unresolved)\nExpected {result['expected']}\n{result['context']}"
    return {"contents": {"kind": "plaintext", "value": detail}, "range": span}


def _lookup(snapshot: _NavigationSnapshot, request: dict[str, object], batch: _PackageRequest,
            inspection: packages.Inspection | None = None) -> Answer:
    from toolchain import packages

    modules = {path: module for module, path in snapshot.paths.items()}
    query = cast("str | None", request.get("query"))
    primary = modules.get(_local_path(cast("str", request["uri"]))) if query is None else None
    if query is None and primary is None:
        return False

    changed: SourceSnapshot | None = None
    overlays = packages._object(request["overlays"], "open overlays")
    for uri, digest in overlays.items():
        module = modules.get(_local_path(uri))
        if module is not None and digest != snapshot.overlay_sha256[module]:
            if inspection is not None and uri == request["uri"] and module not in snapshot.mappings:
                continue
            if (module in snapshot.mappings or query is not None
                    or request["method"] not in ("textDocument/completion", "textDocument/signatureHelp", lsp_actions.METHOD)
                    or uri != request["uri"] or not isinstance(digest, str)
                    or sum(_local_path(key) == snapshot.paths[module] for key in overlays) != 1):
                raise InspectionError("Open module differs from the locked package source")
            changed = SourceSnapshot(uri, 0, cast("str", request["source"]), 1)
            if changed.source_sha256 != digest or not valid_source_offset(request["offset"], changed.source):
                raise InspectionError("Stale or invalid call overlay")

    if query is not None:
        return _symbols(snapshot, query)

    method = request["method"]
    mapped = snapshot.mappings.get(cast("str", primary))
    if mapped is not None and method not in INPUT_METHODS:
        return None
    if inspection is not None and primary is not None and mapped is None:
        result = _proof_result(snapshot, request, inspection, primary, overlays, batch)
        if result is not False:
            return result
    offset = cast("int", request["offset"])
    repairs: list[_Repair] = []
    if changed is not None and primary is not None:
        repair = _recover_call(snapshot, primary, offset, changed.source)
        if repair is None:
            repairs, offset = _argument_choices(snapshot, primary, changed, offset, batch)
        else:
            repairs = [repair]
    if method == "textDocument/completion":
        return _completions(repairs)
    if method == lsp_actions.METHOD:
        return [_quickfix(request, item.title, item.edit) for item in repairs]
    if method == "textDocument/documentSymbol":
        return _symbols(snapshot, "", primary)
    if (method == "textDocument/references" or method in RENAME_METHODS) and not snapshot.complete_references:
        raise InspectionError("Incomplete package value-reference coverage")

    if method == "textDocument/signatureHelp":
        return _signature_help(snapshot, cast("str", primary), offset)
    if mapped is None:
        hits = {(use, target) for use, target in snapshot.references if use.module == primary and use.start <= offset < use.end}
        hits.update((site, site) for site in snapshot.declarations if site.module == primary and site.start <= offset < site.end)
    else:
        names = {name for name, (start, end) in mapped.origins.items() if start <= offset < end}
        hits = {(site, site) for site, decl in snapshot.declarations.items() if site.module == primary and decl.name in names}
    if not hits:
        return [] if method == "textDocument/references" else None
    if len(hits) != 1:
        raise InspectionError("Ambiguous package navigation")
    (selected, target), = hits
    if method in RENAME_METHODS:
        return _rename(snapshot, request, selected, target, batch)
    name = snapshot.declarations[target].name
    if method == "textDocument/definition":
        return _locations(snapshot, [(target, name)])[0]
    if method == "textDocument/hover":
        signature = snapshot.signatures.get(target)
        if signature is None:
            return None
        detail = f"{signature.label}\nModule {target.module}"
        if provider := snapshot.mappings.get(target.module):
            if name not in provider.origins or signature.literal is None:
                raise InspectionError("Mapped hover lacks a checked scalar origin")
            line = SourceSites(provider.raw).at(provider.origins[name][0]).line
            detail += f"\nValue {signature.literal} from {provider.path.name}:{line}"
        return {"contents": {"kind": "plaintext", "value": detail},
                "range": _locations(snapshot, [(selected, name)])[0]["range"]}
    sites = {use for use, destination in snapshot.references if destination == target}
    if request["include_declaration"]:
        sites.add(target)
    if len(sites) > _MAX_REFERENCE_LOCATIONS:
        raise InspectionError("Package reference result exceeds its location budget")
    return _locations(snapshot, [(site, name) for site in sorted(sites)])


def serve_batch() -> None:
    workspace, lock = map(Path, sys.argv[1:])
    session = _WorkspaceSession(workspace, lock)
    while (body := sys.stdin.buffer.readline(MAX_BODY_BYTES + 2)).endswith(b"\n"):
        try:
            result = session.lookup(decode_message(body[:-1]))
            payload = encode_body({"result": result})
        except (HoldFastError, OSError, RuntimeError, TypeError, ValueError):
            write_batch_reply(sys.stdout.buffer, 1, b"")
        else:
            write_batch_reply(sys.stdout.buffer, 0, payload)
