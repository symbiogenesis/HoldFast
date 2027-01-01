# SPDX-License-Identifier: Apache-2.0
"""Locate the first failed clause in a [locked workspace](../../docs/tooling/lsp-prototype.md#locked-mathematical-package-navigation)."""

from dataclasses import asdict
from pathlib import Path
from typing import cast

from toolchain import clause_diagnostics, lsp_workspace, packages, parser
from toolchain.ast import HoldFastError
from toolchain.elaborate_holes import FailedClause, clause_observer
from toolchain.hashing import sha256_bytes
from toolchain.source import SourceSnapshot

type Object = dict[str, object]


def _overlays(workspace: Path, lock: Path, raw: bytes, closure: packages.Closure,
              request: Object) -> tuple[dict[str, Path], dict[str, SourceSnapshot]]:
    paths: dict[str, Path] = {}
    for name, row in packages._object(closure.lock["packages"], "packages").items():
        revision = str(packages._object(row, "package")["revision"])
        paths.update(packages._authoring_paths(workspace, closure.lock, name, revision))
    modules = {path: module for module, path in paths.items()}
    documents: dict[str, SourceSnapshot] = {}
    sources = cast("dict[str, str]", request["sources"])
    for uri, digest in packages._object(request["overlays"], "overlays").items():
        path = lsp_workspace._local_path(uri)
        if path is None:
            continue
        if path in modules:
            module = modules[path]
            if module in documents or uri not in sources:
                raise ValueError("missing or ambiguous module overlay")
            document = SourceSnapshot(uri, 0, sources[uri], 1)
            if document.source_sha256 != digest:
                raise ValueError("stale module overlay")
            documents[module] = document
            closure.sources[module] = document.source
        elif path == lock or path in closure.files:
            data = raw if path == lock else packages._read(path, packages.MAX_INPUT_BYTES)
            if sha256_bytes(data) != digest:
                raise ValueError("stale lock or non-source overlay")
    return paths, documents


def _diagnostic(error: HoldFastError, observed: list[FailedClause], raw: bytes, closure: packages.Closure,
                paths: dict[str, Path], documents: dict[str, SourceSnapshot]) -> Object | None:
    module = error.source_module
    if module is None or module not in documents or error.source_bytes != documents[module].source:
        return None
    document = documents[module]
    point = document.diagnostic_position(error.line, error.column)
    explanation = clause_diagnostics.explain_package(error, observed)
    data: Object = {"source_sha256": document.source_sha256, "lock_sha256": sha256_bytes(raw),
                    "module": module, "unqualified": True,
                    "overlays": {name: doc.source_sha256 for name, doc in documents.items()}}
    item: Object = {"source": "holdfast-package", "code": error.kind, "severity": 1, "data": data,
                    "range": {"start": point, "end": point},
                    "message": f"{error.message[:1024]}\n{explanation}"[:4096]}
    cause = error.__cause__
    if isinstance(cause, HoldFastError) and cause.fact_loss is not None:
        if cause.source_bytes != document.source:
            return None
        data["fact_loss"] = asdict(cause.fact_loss)
        item["range"] = clause_diagnostics._range(document, cause.fact_loss.use)
        item["relatedInformation"] = [
            {"message": label, "location": {"uri": document.uri, "range": clause_diagnostics._range(document, span)}}
            for span, label in cause.fact_loss.locations()
        ]
    if observed and observed[0].error is error.__cause__:
        clause = observed[0]
        if clause.checker.module_name != module or clause.checker.protocol.source != document.source:
            return None
        data["role"] = clause.role
        requirement = clause_diagnostics.provider_requirement(clause)
        if requirement is not None and requirement.module in paths:
            source = closure.sources[requirement.module]
            if sha256_bytes(source) != requirement.source_sha256:
                return None
            provider = documents.get(requirement.module)
            if provider is None:
                provider = SourceSnapshot(paths[requirement.module].as_uri(), 0, source.decode("utf-8"), 1)
            start, end = requirement.span
            data["provider_sha256"] = requirement.source_sha256
            item["relatedInformation"] = [{
                "message": requirement.statement[:1024], "location": {"uri": provider.uri, "range": {
                    "start": provider.byte_to_lsp_position(start), "end": provider.byte_to_lsp_position(end),
                }},
            }]
    return {"uri": document.uri, "diagnostic": item}


def check(root: Path, workspace: Path, lock: Path, request: Object) -> Object | None:
    """Rebuild only in memory and check the original lock on both success and failure."""
    raw, parsed, name, revision = packages.read_lock(lock)
    with parser.cached_build(root) as compiled:
        closure = packages.resolve(workspace, name, revision, packages._producer(root, compiled), locked=parsed)
        paths, documents = _overlays(workspace, lock, raw, closure, request)
        if not documents:
            return None
        observed: list[FailedClause] = []
        with clause_observer.set(observed):
            try:
                packages.checked_modules(root, workspace, lock, closure=closure, compiled=compiled)
            except HoldFastError as error:
                result = _diagnostic(error, observed, raw, closure, paths, documents)
                packages.recheck_locked_inputs(root, workspace, lock, raw, compiled=compiled)
                return result
    return None
