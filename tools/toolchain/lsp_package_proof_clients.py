# SPDX-License-Identifier: Apache-2.0
"""Check read-only proof attempts and versioned alternatives with locked imports in Neovim and Emacs Eglot."""

from pathlib import Path

from toolchain import lsp_clients as clients
from toolchain import lsp_workspace_clients
from toolchain.hashing import sha256_bytes
from toolchain.lsp_rename_clients import (
    ELISP_CONNECT,
    ELISP_SHUTDOWN,
    NEOVIM_CONNECT,
    NEOVIM_SHUTDOWN,
    qualify_editor_pair,
)

PROVIDER = """module Editor.Provider;
public lemma Four(Nat n) requires n == 4 ensures n < 5 proof {}
public lemma Five(Nat n) requires n == 5 ensures n < 6 proof {}
public lemma FourBound(Nat n) requires n == 4 ensures n < 5 proof {}
public lemma FourLimit(Nat n) requires n == 4 ensures n < 5 proof {}
public lemma FourOther(Nat n) requires n == 5 ensures n < 6 proof {}
private lemma FourHidden(Nat n) requires n == 4 ensures n < 5 proof {}
private lemma Secret(Nat n) requires n == 4 ensures n < 5 proof {}
"""
DISK = """module Editor.Client;
import Editor.Provider as P;
public lemma Four(Nat n) requires n == 5 ensures n < 6 proof {}
public Nat Pick(Nat n) {
    if (n == 4) {
        /* 🚀 */ assert n < 5 by P.Four(n);
    }
    return n;
}
"""
OPEN = DISK.replace("P.Four(n)", "?step")
PREFIX = OPEN.replace("?step", "?Fo")
ALTERNATIVE = DISK.replace("P.Four(n)", "P.FourLimit(n)")
CANDIDATES = ["P.Four(n)", "P.Five(n)", "Four(n)", "P.Four(n)"]
PROBE = "holdfast/probeProof"
HOVER = "textDocument/hover"
COMPLETION = "textDocument/completion"
ACTION = "textDocument/codeAction"
DIRTY = PROVIDER + "// unsaved\n"

NEOVIM = NEOVIM_CONNECT + r"""
local line = vim.api.nvim_buf_get_lines(buf, 5, 6, false)[1]
local start, stop = line:find("P.Four(n)", 1, true)
vim.api.nvim_buf_set_text(buf, 5, start - 1, 5, stop, {"?step"})
vim.api.nvim_win_set_cursor(0, {6, start - 1})
local function query(method, stale)
  local params = vim.lsp.util.make_position_params(0, client.offset_encoding)
  if method == "holdfast/probeProof" then
    params.textDocument.version = vim.lsp.util.buf_versions[buf] - (stale and 1 or 0)
    params.candidates = {"P.Four(n)", "P.Five(n)", "Four(n)", "P.Four(n)"}
  end
  local reply = assert(client:request_sync(method, params, 20000, buf))
  if reply.err then return reply.err.code end
  -- Neovim decodes nullable object members to nil. Preserve them in the observation.
  for _, row in ipairs(reply.result.results or {}) do
    if row.diagnostic == nil then row.diagnostic = vim.NIL end
    if row.missingPremise == nil then row.missingPremise = vim.NIL end
  end
  return assert(reply.result)
end
local hover = query("textDocument/hover")
local fresh = query("holdfast/probeProof")
local stale = query("holdfast/probeProof", true)
local provider = vim.fn.bufadd(vim.fn.getcwd() .. "/provider/v1/editor.hf")
vim.fn.bufload(provider)
vim.bo[provider].filetype = "holdfast"
assert(vim.lsp.buf_attach_client(provider, id))
local changes = 0
vim.api.nvim_create_autocmd("LspNotify", {callback=function(event)
  if event.data.method == "textDocument/didChange"
      and event.data.params.textDocument.uri == vim.uri_from_bufnr(provider) then changes = changes + 1 end
end})
vim.api.nvim_buf_set_lines(provider, -1, -1, false, {"// unsaved"})
assert(vim.wait(5000, function() return changes == 1 end))
local dirty = query("holdfast/probeProof")
vim.api.nvim_buf_set_lines(provider, -2, -1, false, {})
assert(vim.wait(5000, function() return changes == 2 end))
local restored = query("holdfast/probeProof")
local attempted = contents()
local point = vim.lsp.util.make_position_params(0, client.offset_encoding).position
local params = {textDocument=doc, range={start=point, ["end"]=point},
                context={diagnostics={}, only={"quickfix"}}}
local function fix()
  return assert(client:request_sync("textDocument/codeAction", params, 20000, buf)).result
end
local fixes = fix()
vim.lsp.util.apply_workspace_edit(vim.deepcopy(fixes[1].edit), client.offset_encoding)
local after = fix()
vim.api.nvim_buf_set_text(buf, 5, start - 1, 5, stop, {"?Fo"})
vim.api.nvim_win_set_cursor(0, {6, start + 2})
local choices = query("textDocument/completion")
vim.api.nvim_win_set_cursor(0, {6, start - 1})
local alternatives = fix()
vim.lsp.util.apply_workspace_edit(vim.deepcopy(alternatives[3].edit), client.offset_encoding)
vim.api.nvim_win_set_cursor(0, {6, start - 1})
local relock = query("textDocument/hover")
local output = assert(io.open(vim.env.HOLDFAST_OBSERVATION, "wb"))
output:write(vim.json.encode({hover=hover, fresh=fresh, stale=stale, dirty=dirty, restored=restored,
    attempted=attempted, fixes=fixes, after=after,
    choices=choices, alternatives=alternatives, relock=relock,
    source=contents(), provider=table.concat(vim.api.nvim_buf_get_lines(provider, 0, -1, false), "\n") .. "\n"}))
output:close()
""" + NEOVIM_SHUTDOWN

ELISP = r"""
(require 'project)
(require 'eglot)
(setq eglot-stay-out-of '(eldoc))
(defvar holdfast-root default-directory)
(setq project-find-functions (list (lambda (_dir) (cons 'transient holdfast-root))))
""" + ELISP_CONNECT + r"""
  (goto-char (point-min))
  (search-forward "P.Four(n)")
  (replace-match "?step" t t)
  (backward-char 5)
  (eglot--signal-textDocument/didChange)
  (cl-labels ((probe (&optional stale)
                (let ((params (eglot--TextDocumentPositionParams)))
                  (setf (plist-get (plist-get params :textDocument) :version)
                        (- eglot--versioned-identifier (if stale 1 0)))
                  (condition-case err
                      (jsonrpc-request server :holdfast/probeProof
                         (append params '(:candidates ["P.Four(n)" "P.Five(n)" "Four(n)" "P.Four(n)"])) :timeout 20)
                    (jsonrpc-error (or (alist-get 'jsonrpc-error-code (cdr err))
                                       (signal (car err) (cdr err))))))))
    (let* ((hover (jsonrpc-request server :textDocument/hover (eglot--TextDocumentPositionParams) :timeout 20))
           (fresh (probe))
           (stale (probe t))
           (provider (find-file-noselect (expand-file-name "provider/v1/editor.hf" holdfast-root)))
           dirty)
      (with-current-buffer provider
        (unless (eq (eglot-current-server) server) (error "Unmanaged provider"))
        (goto-char (point-max)) (insert "// unsaved\n")
        (eglot--signal-textDocument/didChange))
      (setq dirty (probe))
      (with-current-buffer provider
        (forward-line -1) (delete-region (point) (point-max))
        (eglot--signal-textDocument/didChange))
      (let* ((restored (probe)) (attempted (buffer-string)) (dependency (with-current-buffer provider (buffer-string)))
             (point (plist-get (eglot--TextDocumentPositionParams) :position))
             (params (list :textDocument (eglot--TextDocumentIdentifier)
                           :range (list :start point :end point)
                           :context '(:diagnostics [] :only ["quickfix"])))
             (fixes (jsonrpc-request server :textDocument/codeAction params :timeout 20))
             (coding-system-for-write 'utf-8-unix) source after choices alternatives relock)
        (eglot--apply-workspace-edit (plist-get (aref fixes 0) :edit) 'eglot-code-action-quickfix)
        (eglot--signal-textDocument/didChange)
        (setq after (jsonrpc-request server :textDocument/codeAction params :timeout 20))
        (goto-char (point-min))
        (search-forward "P.Four(n)")
        (replace-match "?Fo" t t)
        (eglot--signal-textDocument/didChange)
        (setq choices (jsonrpc-request server :textDocument/completion (eglot--TextDocumentPositionParams) :timeout 20)
              alternatives (jsonrpc-request server :textDocument/codeAction params :timeout 20))
        (eglot--apply-workspace-edit (plist-get (aref alternatives 2) :edit) 'eglot-code-action-quickfix)
        (eglot--signal-textDocument/didChange)
        (goto-char (point-min))
        (search-forward "P.FourLimit(n)")
        (goto-char (match-beginning 0))
        (setq source (buffer-string)
              relock (condition-case err
                         (jsonrpc-request server :textDocument/hover (eglot--TextDocumentPositionParams) :timeout 20)
                       (jsonrpc-error (or (alist-get 'jsonrpc-error-code (cdr err))
                                          (signal (car err) (cdr err))))))
        (with-temp-file (getenv "HOLDFAST_OBSERVATION")
          (insert (json-serialize (list :hover hover :fresh fresh :stale stale :dirty dirty :restored restored
                                        :attempted attempted :fixes fixes :after after
                                        :choices choices :alternatives alternatives :relock relock
                                        :source source :provider dependency)
                                  :null-object nil :false-object :json-false))))))
""" + ELISP_SHUTDOWN


def setup(workspace: Path) -> tuple[Path, tuple[str, ...]]:
    return lsp_workspace_clients._setup(workspace, provider=PROVIDER, client=DISK)


def _check_attempt(result: dict[str, object], version: int, digest: str) -> None:
    from toolchain.proof_probe import validate_probe

    require, obj = clients._require, clients._object
    attempt = result.copy()
    require(attempt.pop("module", None) == "Editor.Client" and attempt.pop("lockHash", None) == digest
            and type(attempt.get("version")) is int and attempt.pop("version", None) == version,
            "proof observation uses a different module, version or lock")
    validate_probe(attempt, {"source": OPEN, "offset": OPEN.encode().index(b"?step"), "candidates": CANDIDATES})
    rows = [obj(row) for row in clients._array(attempt["results"])]
    require(attempt["expected"] == "Eq(bool, <(n, 5), true)" and "branch fact eq_nat(n, 4)" in str(attempt["context"])
            and rows[0] == rows[3] and rows[0]["fits"] is True
            and str(rows[0]["inferred"]).endswith("(Eq(Nat, n, 4), Eq(bool, <(n, 5), true))")
            and all(row["fits"] is False and row["missingPremise"] == "Eq(Nat, n, 5)"
                    and obj(row["diagnostic"])["kind"] == "type" for row in rows[1:3]),
            "proof observations disagree with the imported and local premises")


def verify_session(wire: dict[str, object], observation: dict[str, object], uri: str) -> None:
    """Compare editor observations with the reconstructed overlays and exact lock on disk."""
    require, obj, array = clients._require, clients._object, clients._array
    client = Path.from_uri(uri)
    workspace = client.parents[2]
    provider = workspace / "provider" / "v1" / "editor.hf"
    digest = sha256_bytes((workspace / "lock.json").read_bytes())
    require(type(wire.get("exit_code")) is int and wire["exit_code"] == 0
            and client.read_bytes() == DISK.encode() and provider.read_bytes() == PROVIDER.encode(),
            "editor failed or changed locked bytes")
    order = ("initialize", "hover", "fresh", "stale", "dirty", "restored", "fixes", "after",
             "choices", "alternatives", "relock")
    column = lsp_workspace_clients._column(OPEN, 5, "?step")
    position = {"line": 5, "character": column}
    span = {"start": position, "end": {"line": 5, "character": column + 5}}
    prefix_end = {"line": 5, "character": column + 3}
    prefix_span = {"start": position, "end": prefix_end}
    names = ("P.FourBound", "P.FourLimit")
    dependency = provider.as_uri()
    versions: dict[str, int] = {}
    sources: dict[str, str] = {}
    request_ids: set[int | str] = set()
    pending: int | str | None = None
    completed = 0
    for index, raw in enumerate(array(wire.get("frames"))):
        frame = obj(raw)
        message = obj(frame.get("message"))
        require(frame.get("index") == index and message.get("jsonrpc") == "2.0", "invalid proof frame")
        method, identity = message.get("method"), message.get("id")
        if frame.get("direction") == "server_to_client":
            require(method != "workspace/applyEdit", "read-only probe requested an edit")
            if pending is None or identity != pending:
                require(method is not None or identity not in request_ids, "duplicate proof response")
                continue
            require(method is None and type(identity) is type(pending), "invalid response id")
            stage = order[completed]
            if stage in {"stale", "dirty", "relock"}:
                code = -32801 if stage == "stale" else -32803
                require("result" not in message and obj(message.get("error")).get("code") == code
                        and observation.get(stage) == code, f"wrong {stage} refusal")
            elif stage in {"fixes", "after", "alternatives"}:
                selected = prefix_span if stage == "alternatives" else span
                targets = ("P.Four", *names) if stage == "alternatives" else ("P.Four",)
                edits = [] if stage == "after" else [
                    {"title": "Restore proof from locked source" if name == "P.Four" else f"Try proof with {name}",
                     "kind": "quickfix", "edit": {"documentChanges": [
                         {"textDocument": {"uri": uri, "version": versions[uri]},
                          "edits": [{"range": selected, "newText": f"{name}(n)"}]}]}} for name in targets
                ]
                require("error" not in message and message.get("result") == observation.get(stage) == edits,
                        "wrong versioned proof edits")
            else:
                result = obj(message.get("result"))
                require("error" not in message, "ambiguous proof reply")
                if stage == "initialize":
                    caps = obj(result.get("capabilities"))
                    experimental = obj(caps.get("experimental"))
                    require(caps.get("positionEncoding") == "utf-16" and caps.get("hoverProvider") is True
                            and isinstance(caps.get("completionProvider"), dict)
                            and "quickfix" in array(obj(caps.get("codeActionProvider")).get("codeActionKinds"))
                            and experimental.get("probeProof") is True and experimental.get("probeProofMaxCandidates") == 8,
                            "missing package proof capabilities")
                else:
                    require(observation.get(stage) == result, f"{stage} differs between client and wire")
                    if stage == "hover":
                        content = obj(result.get("contents"))
                        require(result.get("range") == span
                                and content.get("kind") == "plaintext"
                                and "?step (unresolved)\nExpected Eq(bool, <(n, 5), true)" in str(content.get("value"))
                                and "branch fact eq_nat(n, 4)" in str(content.get("value")), "wrong locked hole hover")
                    elif stage == "choices":
                        detail = ("Module Editor.Provider\nExpected Eq(bool, <(n, 5), true)\n"
                                  "Elaborated, awaiting kernel replay")
                        items = [{"label": name, "kind": 3, "detail": detail,
                                  "textEdit": {"range": prefix_span, "newText": f"{name}(n)"}} for name in names]
                        require(result == {"isIncomplete": True, "items": items}, "wrong checked proof alternatives")
                    else:
                        _check_attempt(result, versions[uri], digest)
            pending = None
            completed += 1
            continue
        require(frame.get("direction") == "client_to_server" and method != "textDocument/didSave",
                "unexpected direction or saved proof overlay")
        params = obj(message.get("params") or {})
        if method == "textDocument/didClose":
            require(completed == len(order), "early proof overlay close")
        if method in ("textDocument/didOpen", "textDocument/didChange"):
            document = obj(params.get("textDocument"))
            path, version = document.get("uri"), document.get("version")
            if (not isinstance(path, str) or path not in (uri, dependency)
                    or type(version) is not int or version <= versions.get(path, -1)):
                raise ValueError("unrelated or stale proof overlay")
            require(pending is None and completed > 0, "changed proof overlay before a reply")
            versions[path] = version
            if method == "textDocument/didOpen":
                disk = DISK if path == uri else PROVIDER
                require(path not in sources and document.get("text") == disk, "unexpected opening bytes")
                sources[path] = disk
            else:
                require(path in sources, "changed a closed proof overlay")
                for change in array(params.get("contentChanges")):
                    sources[path] = clients._wire_source_edit(sources[path], obj(change))
        if method in ("initialize", HOVER, PROBE, ACTION, COMPLETION):
            if (not isinstance(identity, (str, int)) or isinstance(identity, bool)
                    or identity in request_ids or pending is not None):
                raise ValueError("concurrent, invalid or reused proof request id")
            require(completed < len(order), "extra proof request")
            stage = order[completed]
            require(method == {"initialize": "initialize", "hover": HOVER, "fixes": ACTION, "after": ACTION,
                               "choices": COMPLETION, "alternatives": ACTION, "relock": HOVER}.get(stage, PROBE),
                    "wrong proof request order")
            if completed:
                expected_dependency = None if stage in ("hover", "fresh", "stale") else DIRTY if stage == "dirty" else PROVIDER
                caller = {"after": DISK, "choices": PREFIX, "alternatives": PREFIX, "relock": ALTERNATIVE}.get(stage, OPEN)
                require(sources.get(uri) == caller
                        and sources.get(dependency) == expected_dependency, "proof request used the wrong caller or dependency")
                target: dict[str, object] = {"uri": uri}
                expected: dict[str, object] = {"textDocument": target, "position": position}
                if method == COMPLETION:
                    expected["position"] = prefix_end
                elif method == PROBE:
                    target["version"] = versions[uri] - int(stage == "stale")
                    expected["candidates"] = CANDIDATES
                elif method == ACTION:
                    expected = {"textDocument": target, "range": {"start": position, "end": position},
                                "context": {"diagnostics": [], "only": ["quickfix"]}}
                require(params == expected, "wrong goal position, version or expressions")
            request_ids.add(identity)
            pending = identity
    require(completed == len(order) and pending is None and observation.get("fresh") == observation.get("restored")
            and sources == {uri: ALTERNATIVE, dependency: PROVIDER} and observation.get("source") == ALTERNATIVE
            and observation.get("attempted") == OPEN
            and observation.get("provider") == PROVIDER, "incomplete proof recovery or unexpected edits")


def qualify() -> dict[str, object]:
    return qualify_editor_pair("--qualify-package-proof", "locked-mathematical-package-proof", DISK,
                               NEOVIM, ELISP, verify_session, setup=setup)
