# SPDX-License-Identifier: Apache-2.0
"""Qualify locked package navigation in pinned Neovim and Emacs Eglot."""

from pathlib import Path

from toolchain import lsp_clients as clients
from toolchain.lsp_rename_clients import (
    ELISP_CONNECT,
    ELISP_SHUTDOWN,
    NEOVIM_CONNECT,
    NEOVIM_SHUTDOWN,
    qualify_editor_pair,
)

DISK = ("module Editor.Client;\nimport Editor.Provider as P;\n"
        "public definition Nat Pick(Nat n, Nat limit, bool live) => /* 🚀 */ P.Count(n, 1);\n"
        "public definition Nat Count(Nat n) => n;\n")
DIRTY = DISK + "// unsaved\n"
PREFIX = DISK.replace("P.Count", "P.Co")
MISSING = DISK.replace("(n, 1)", "(n, )")
UNCLOSED = DISK.replace("1);", "1;")
PARTIAL = DISK.replace("1);", "li);")
COMPLETED = DISK.replace("1);", "limit);")
PROVIDER = "module Editor.Provider;\npublic definition Nat /* 🚀 */ Count(Nat n, Nat step) => n + step;\n"
RENAMED = DISK.replace("P.Count", "P.Measure")
RENAMED_PROVIDER = PROVIDER.replace("Count", "Measure")
METHOD = "textDocument/definition"
REFERENCES = "textDocument/references"
SYMBOLS = "workspace/symbol"
HOVER = "textDocument/hover"
SIGNATURE = "textDocument/signatureHelp"
OUTLINE = "textDocument/documentSymbol"
COMPLETION = "textDocument/completion"
PREPARE = "textDocument/prepareRename"
RENAME = "textDocument/rename"
ACTION = "textDocument/codeAction"

NEOVIM = NEOVIM_CONNECT + r"""
local function request(method, params)
  local reply = assert(client:request_sync(method, params, 20000, buf))
  return reply.err and reply.err.code or assert(reply.result)
end
local function lookup(method, include, name, spelling)
  local line = vim.api.nvim_buf_get_lines(buf, 2, 3, false)[1]
  local site = method == "textDocument/signatureHelp" and "1)" or spelling or "Count"
  vim.api.nvim_win_set_cursor(0, {3, assert(line:find(site, 1, true)) - 1})
  local params = vim.lsp.util.make_position_params(0, client.offset_encoding)
  if include ~= nil then params.context = {includeDeclaration=include} end
  params.newName = name
  return request(method, params)
end
local function find_symbols()
  return request("workspace/symbol", {query="count"})
end
local function discover()
  local hover = lookup("textDocument/hover")
  local signature = lookup("textDocument/signatureHelp")
  local outline = request("textDocument/documentSymbol", {textDocument=doc})
  return {hover=hover, signature=signature, outline=outline}
end
local fresh = lookup("textDocument/definition")
local references = lookup("textDocument/references", false)
local symbols = find_symbols()
local discovery = discover()
vim.api.nvim_buf_set_lines(buf, -1, -1, false, {"// unsaved"})
local dirty = lookup("textDocument/definition")
local dirty_references = lookup("textDocument/references", true)
local dirty_symbols = find_symbols()
local dirty_discovery = discover()
vim.api.nvim_buf_set_lines(buf, -2, -1, false, {})
local restored = lookup("textDocument/definition")
local restored_references = lookup("textDocument/references", true)
local restored_symbols = find_symbols()
local restored_discovery = discover()
local line = vim.api.nvim_buf_get_lines(buf, 2, 3, false)[1]
local cursor = assert(line:find("unt(", 1, true)) - 1
vim.api.nvim_buf_set_text(buf, 2, cursor, 2, cursor + 3, {})
local function complete()
  vim.api.nvim_win_set_cursor(0, {3, cursor})
  return request("textDocument/completion", vim.lsp.util.make_position_params(0, client.offset_encoding))
end
vim.api.nvim_buf_set_lines(buf, -1, -1, false, {"// unsaved"})
local refused = complete()
vim.api.nvim_buf_set_lines(buf, -2, -1, false, {})
local proposal = complete()
vim.lsp.util.apply_text_edits({vim.deepcopy(proposal.items[1].textEdit)}, buf, client.offset_encoding)
local repaired = lookup("textDocument/definition")
cursor = assert(line:find("1)", 1, true)) - 1
vim.api.nvim_buf_set_text(buf, 2, cursor, 2, cursor + 1, {})
local argument = complete()
local point = vim.lsp.util.make_position_params(0, client.offset_encoding).position
local params = {textDocument=doc, range={start=point, ["end"]=point},
  context={diagnostics={}, only={"quickfix"}}}
local fixes = request("textDocument/codeAction", params)
vim.lsp.util.apply_workspace_edit(vim.deepcopy(fixes[1].edit), client.offset_encoding)
local after = request("textDocument/codeAction", params)
cursor = assert(line:find("1)", 1, true))
vim.api.nvim_buf_set_text(buf, 2, cursor, 2, cursor + 1, {})
vim.api.nvim_win_set_cursor(0, {3, cursor})
point = vim.lsp.util.make_position_params(0, client.offset_encoding).position
params.range = {start=point, ["end"]=point}
local closing_fixes = request("textDocument/codeAction", params)
vim.lsp.util.apply_workspace_edit(vim.deepcopy(closing_fixes[1].edit), client.offset_encoding)
vim.api.nvim_buf_set_text(buf, 2, cursor - 1, 2, cursor, {"li"})
cursor = cursor + 1
local choices = complete()
local position = vim.lsp.util.make_position_params(0, client.offset_encoding)
local partial_signature = request("textDocument/signatureHelp", position)
params.range = {start=position.position, ["end"]=position.position}
local alternatives = request("textDocument/codeAction", params)
vim.lsp.util.apply_workspace_edit(vim.deepcopy(alternatives[1].edit), client.offset_encoding)
local completed = contents()
local changed_call = lookup("textDocument/definition")
vim.api.nvim_buf_set_lines(buf, 2, 3, false, {line})
local blocked = lookup("textDocument/rename", nil, "Measure")
local provider = vim.fn.bufadd(vim.fn.getcwd() .. "/provider/v1/editor.hf")
vim.fn.bufload(provider)
vim.bo[provider].filetype = "holdfast"
assert(vim.lsp.buf_attach_client(provider, id))
local prepared = lookup("textDocument/prepareRename")
local conflict = lookup("textDocument/rename", nil, "Count", "Pick")
local preview = lookup("textDocument/rename", nil, "Measure")
local changed = false
vim.api.nvim_create_autocmd("LspNotify", {callback=function(event)
  if event.data.method == "textDocument/didChange"
      and event.data.params.textDocument.uri == vim.uri_from_bufnr(provider) then changed = true end
end})
vim.lsp.util.apply_workspace_edit(vim.deepcopy(preview), client.offset_encoding)
assert(vim.wait(5000, function() return changed end))
local stale = lookup("textDocument/rename", nil, "Scale", "Measure")
local dependency = table.concat(vim.api.nvim_buf_get_lines(provider, 0, -1, false), "\n") .. "\n"
local output = assert(io.open(vim.env.HOLDFAST_OBSERVATION, "wb"))
output:write(vim.json.encode({fresh=fresh, dirty=dirty, restored=restored, source=contents(),
  argument=argument, fixes=fixes, after=after, closing_fixes=closing_fixes,
  choices=choices, partial_signature=partial_signature, alternatives=alternatives, completed=completed, changed_call=changed_call,
  blocked=blocked, prepared=prepared, conflict=conflict, preview=preview, stale=stale, dependency=dependency,
  refused=refused, proposal=proposal, repaired=repaired,
  references=references, dirty_references=dirty_references, restored_references=restored_references,
  discovery=discovery, dirty_discovery=dirty_discovery, restored_discovery=restored_discovery,
  symbols=symbols, dirty_symbols=dirty_symbols, restored_symbols=restored_symbols}))
output:close()
""" + NEOVIM_SHUTDOWN

ELISP = r"""
(require 'project)
(require 'eglot)
(setq eglot-stay-out-of '(eldoc))
(defvar holdfast-root default-directory)
(setq project-find-functions (list (lambda (_dir) (cons 'transient holdfast-root))))
""" + ELISP_CONNECT + r"""
  (cl-labels ((request (method params)
                (condition-case err (jsonrpc-request server method params :timeout 20)
                  (jsonrpc-error (or (alist-get 'jsonrpc-error-code (cdr err))
                                     (signal (car err) (cdr err))))))
              (find-symbols () (request :workspace/symbol '(:query "count")))
              (lookup (method &optional include name spelling)
                (goto-char (point-min))
                (forward-line 2)
                (search-forward (if (eq method :textDocument/signatureHelp) "1)" (or spelling "Count"))
                                (line-end-position))
                (goto-char (match-beginning 0))
                (request method (append (eglot--TextDocumentPositionParams)
                                        (when name (list :newName name))
                                        (when include (list :context (list :includeDeclaration include))))))
              (discover ()
                (list :hover (lookup :textDocument/hover)
                      :signature (lookup :textDocument/signatureHelp)
                      :outline (request :textDocument/documentSymbol
                                        (list :textDocument (eglot--TextDocumentIdentifier))))))
    (let ((fresh (lookup :textDocument/definition))
          (references (lookup :textDocument/references :json-false))
          (symbols (find-symbols))
          (discovery (discover))
          dirty dirty-references dirty-symbols dirty-discovery
          restored restored-references restored-symbols restored-discovery refused proposal repaired
          argument fixes after closing-fixes choices partial-signature alternatives completed changed-call
          blocked prepared conflict preview stale provider)
      (goto-char (point-max))
      (insert "// unsaved\n")
      (eglot--signal-textDocument/didChange)
      (setq dirty (lookup :textDocument/definition)
            dirty-references (lookup :textDocument/references t)
            dirty-symbols (find-symbols)
            dirty-discovery (discover))
      (goto-char (point-max))
      (forward-line -1)
      (delete-region (point) (point-max))
      (eglot--signal-textDocument/didChange)
      (setq restored (lookup :textDocument/definition)
            restored-references (lookup :textDocument/references t)
            restored-symbols (find-symbols)
            restored-discovery (discover))
      (goto-char (point-min))
      (forward-line 2)
      (search-forward "P.Co" (line-end-position))
      (delete-char 3)
      (save-excursion (goto-char (point-max)) (insert "// unsaved\n"))
      (eglot--signal-textDocument/didChange)
      (setq refused (request :textDocument/completion (eglot--TextDocumentPositionParams)))
      (save-excursion (goto-char (point-max)) (forward-line -1) (delete-region (point) (point-max)))
      (eglot--signal-textDocument/didChange)
      (setq proposal (request :textDocument/completion (eglot--TextDocumentPositionParams)))
      (eglot--apply-text-edits (vector (plist-get (aref (plist-get proposal :items) 0) :textEdit)))
      (eglot--signal-textDocument/didChange)
      (setq repaired (lookup :textDocument/definition))
      (search-forward "1)" (line-end-position))
      (backward-char 2)
      (delete-char 1)
      (eglot--signal-textDocument/didChange)
      (setq argument (request :textDocument/completion (eglot--TextDocumentPositionParams)))
      (let* ((point (plist-get (eglot--TextDocumentPositionParams) :position))
             (params (list :textDocument (eglot--TextDocumentIdentifier)
                           :range (list :start point :end point)
                           :context '(:diagnostics [] :only ["quickfix"]))))
        (setq fixes (request :textDocument/codeAction params))
        (eglot--apply-workspace-edit (plist-get (aref fixes 0) :edit) 'eglot-code-action-quickfix)
        (eglot--signal-textDocument/didChange)
        (setq after (request :textDocument/codeAction params)))
      (goto-char (point-min))
      (forward-line 2)
      (search-forward "1)" (line-end-position))
      (backward-char 1)
      (delete-char 1)
      (eglot--signal-textDocument/didChange)
      (let* ((point (plist-get (eglot--TextDocumentPositionParams) :position))
             (params (list :textDocument (eglot--TextDocumentIdentifier)
                           :range (list :start point :end point)
                           :context '(:diagnostics [] :only ["quickfix"]))))
        (setq closing-fixes (request :textDocument/codeAction params))
        (eglot--apply-workspace-edit (plist-get (aref closing-fixes 0) :edit) 'eglot-code-action-quickfix)
        (eglot--signal-textDocument/didChange))
      (goto-char (point-min))
      (forward-line 2)
      (search-forward "1)" (line-end-position))
      (backward-char 2)
      (delete-char 1)
      (insert "li")
      (eglot--signal-textDocument/didChange)
      (setq choices (request :textDocument/completion (eglot--TextDocumentPositionParams))
            partial-signature (request :textDocument/signatureHelp (eglot--TextDocumentPositionParams)))
      (let* ((point (plist-get (eglot--TextDocumentPositionParams) :position))
             (params (list :textDocument (eglot--TextDocumentIdentifier)
                           :range (list :start point :end point)
                           :context '(:diagnostics [] :only ["quickfix"]))))
        (setq alternatives (request :textDocument/codeAction params))
        (eglot--apply-workspace-edit (plist-get (aref alternatives 0) :edit) 'eglot-code-action-quickfix)
        (eglot--signal-textDocument/didChange))
      (setq completed (buffer-string)
            changed-call (lookup :textDocument/definition))
      (search-forward "limit)" (line-end-position))
      (replace-match "1)" t t)
      (eglot--signal-textDocument/didChange)
      (setq blocked (lookup :textDocument/rename nil "Measure")
            provider (find-file-noselect (expand-file-name "provider/v1/editor.hf" holdfast-root)))
      (with-current-buffer provider
        (unless (eq (eglot-current-server) server) (error "Provider outside the editor workspace")))
      (setq prepared (lookup :textDocument/prepareRename)
            conflict (lookup :textDocument/rename nil "Count" "Pick")
            preview (lookup :textDocument/rename nil "Measure"))
      (eglot--apply-workspace-edit preview 'eglot-rename)
      (eglot--signal-textDocument/didChange)
      (with-current-buffer provider (eglot--signal-textDocument/didChange))
      (setq stale (lookup :textDocument/rename nil "Scale" "Measure"))
      (let ((source (buffer-string)) (dependency (with-current-buffer provider (buffer-string)))
            (coding-system-for-write 'utf-8-unix))
        (with-temp-file (getenv "HOLDFAST_OBSERVATION")
          (insert (json-serialize (list :fresh fresh :dirty dirty :restored restored :source source
                                       :argument argument :fixes fixes :after after :closing_fixes closing-fixes
                                       :choices choices :partial_signature partial-signature :alternatives alternatives
                                       :completed completed :changed_call changed-call
                                       :blocked blocked :prepared prepared :conflict conflict
                                       :preview preview :stale stale :dependency dependency
                                       :refused refused :proposal proposal :repaired repaired
                                       :references references :dirty_references dirty-references
                                       :restored_references restored-references :symbols symbols
                                       :discovery discovery :dirty_discovery dirty-discovery
                                       :restored_discovery restored-discovery
                                       :dirty_symbols dirty-symbols :restored_symbols restored-symbols)))))))
""" + ELISP_SHUTDOWN


def _column(source: str, row: int, spelling: str = "Count") -> int:
    return len(source.splitlines()[row].split(spelling, 1)[0].encode("utf-16-le")) // 2


def _location(uri: str, source: str, row: int, spelling: str = "Count") -> dict[str, object]:
    start = _column(source, row, spelling)
    return {"uri": uri, "range": {"start": {"line": row, "character": start},
                                  "end": {"line": row, "character": start + len(spelling)}}}


def _setup(workspace: Path, *, provider: str = PROVIDER, client: str = DISK) -> tuple[Path, tuple[str, ...]]:
    from toolchain import packages

    for package, module, source, dependencies in (
        ("provider", "Editor.Provider", provider, ""),
        ("client", "Editor.Client", client, 'provider = "v1"\n'),
    ):
        folder = workspace / package / "v1"
        folder.mkdir(parents=True)
        (folder / "editor.hf").write_bytes(source.encode("utf-8"))
        (folder / packages.MANIFEST).write_text(
            f'name = "{package}"\nrevision = "v1"\nedition = "math-2"\ntarget = "rocq-gallina"\n'
            f'inputs = []\n[modules]\n"{module}" = "editor.hf"\n[dependencies]\n{dependencies}',
            encoding="utf-8",
        )
    lock = workspace / "lock.json"
    packages.lock_package(Path(__file__).resolve().parents[2], workspace, "client", "v1", lock)
    return workspace / "client" / "v1" / "editor.hf", ("--package-definition", str(workspace), str(lock))


def verify_session(wire: dict[str, object], observation: dict[str, object], uri: str) -> None:
    require, obj = clients._require, clients._object
    client = Path.from_uri(uri)
    provider = client.parents[2] / "provider" / "v1" / "editor.hf"
    location = _location(provider.as_uri(), PROVIDER, 1)
    use_start = _column(DISK, 2)
    use = _location(uri, DISK, 2)
    symbols = [{"name": "Count", "kind": 12, "containerName": "Editor.Client", "location": _location(uri, DISK, 3)},
               {"name": "Count", "kind": 12, "containerName": "Editor.Provider", "location": location}]
    label = "definition Nat Count(Nat n, Nat step)"
    hover = {"contents": {"kind": "plaintext", "value": label + "\nModule Editor.Provider"}, "range": use["range"]}
    signature = {"signatures": [{"label": label, "documentation": "Module Editor.Provider",
                                 "parameters": [{"label": "Nat n"}, {"label": "Nat step"}]}],
                 "activeSignature": 0, "activeParameter": 1}
    outline = [{"name": "Pick", "kind": 12, "containerName": "Editor.Client",
                "location": _location(uri, DISK, 2, "Pick")}, symbols[0]]
    discovery = {"hover": hover, "signature": signature, "outline": outline}
    prefix = {"start": {"line": 2, "character": use_start}, "end": {"line": 2, "character": use_start + 2}}
    proposal = {"isIncomplete": True, "items": [{"label": "Count", "kind": 3,
                "detail": label + "\nModule Editor.Provider", "textEdit": {"range": prefix, "newText": "Count"}}]}
    prepared = {"range": use["range"], "placeholder": "Count"}
    preview: dict[str, object] = {}
    point = {"line": 2, "character": _column(DISK, 2, "1)")}
    gap = {"start": point, "end": point}
    insertion = {"range": gap, "newText": "1"}
    argument = {"isIncomplete": True, "items": [{"label": "1", "kind": 12,
                "detail": label + "\nModule Editor.Provider", "textEdit": insertion}]}
    fixes: list[dict[str, object]] = []
    closing_point = {"line": 2, "character": point["character"] + 1}
    closing_gap = {"start": closing_point, "end": closing_point}
    closing_fixes: list[dict[str, object]] = []
    partial_point = {"line": 2, "character": point["character"] + 2}
    replacement = {"range": {"start": point, "end": partial_point}, "newText": "limit"}
    choices = {"isIncomplete": True, "items": [{"label": "limit", "kind": 6, "textEdit": replacement,
                                                "detail": f"Nat limit\n{label}\nModule Editor.Provider"}]}
    alternatives: list[dict[str, object]] = []
    require(type(wire.get("exit_code")) is int and wire["exit_code"] == 0, "unclean editor exit")
    require(client.read_bytes() == DISK.encode("utf-8") and provider.read_bytes() == PROVIDER.encode("utf-8"),
            "workspace navigation changed locked source bytes")
    expected_observation = {"fresh": location, "dirty": -32803, "restored": location, "source": RENAMED,
                            "argument": argument, "fixes": fixes, "after": [], "closing_fixes": closing_fixes,
                            "choices": choices, "partial_signature": signature, "alternatives": alternatives,
                            "completed": COMPLETED, "changed_call": -32803,
                            "blocked": -32803, "prepared": prepared, "conflict": -32803, "preview": preview,
                            "stale": -32803, "dependency": RENAMED_PROVIDER,
                            "refused": -32803, "proposal": proposal, "repaired": location,
                            "references": [use], "dirty_references": -32803, "restored_references": [use, location],
                            "discovery": discovery, "dirty_discovery": dict.fromkeys(discovery, -32803),
                            "restored_discovery": discovery,
                            "symbols": symbols, "dirty_symbols": -32803, "restored_symbols": symbols}
    expected = ((METHOD, DISK, None, location), (REFERENCES, DISK, False, [use]), (SYMBOLS, DISK, None, symbols),
                (HOVER, DISK, None, hover), (SIGNATURE, DISK, None, signature), (OUTLINE, DISK, None, outline),
                (METHOD, DIRTY, None, None), (REFERENCES, DIRTY, True, None), (SYMBOLS, DIRTY, None, None),
                (HOVER, DIRTY, None, None), (SIGNATURE, DIRTY, None, None), (OUTLINE, DIRTY, None, None),
                (METHOD, DISK, None, location), (REFERENCES, DISK, True, [use, location]), (SYMBOLS, DISK, None, symbols),
                (HOVER, DISK, None, hover), (SIGNATURE, DISK, None, signature), (OUTLINE, DISK, None, outline),
                (COMPLETION, PREFIX + "// unsaved\n", None, None), (COMPLETION, PREFIX, None, proposal),
                (METHOD, DISK, None, location), (COMPLETION, MISSING, None, argument),
                (ACTION, MISSING, None, fixes), (ACTION, DISK, None, []), (ACTION, UNCLOSED, None, closing_fixes),
                (COMPLETION, PARTIAL, None, choices), (SIGNATURE, PARTIAL, None, signature),
                (ACTION, PARTIAL, None, alternatives), (METHOD, COMPLETED, None, None),
                (RENAME, DISK, None, None), (PREPARE, DISK, None, prepared),
                (RENAME, DISK, None, None), (RENAME, DISK, None, preview), (RENAME, RENAMED, None, None))
    source, version = "", -1
    dependency, dependency_version = "", -1
    completed = 0
    initialized = False
    pending: int | str | None = None
    request_ids: set[int | str] = set()
    for index, raw in enumerate(clients._array(wire.get("frames"))):
        frame = obj(raw)
        message = obj(frame.get("message"))
        require(frame.get("index") == index and message.get("jsonrpc") == "2.0", "invalid definition wire frame")
        method, identity = message.get("method"), message.get("id")
        direction = frame.get("direction")
        if direction == "server_to_client":
            require(method != "workspace/applyEdit", "definition unexpectedly requested an edit")
            if type(identity) in (int, str) and pending == identity:
                require(method is None, "definition request id was answered with a method")
                if not initialized:
                    caps = obj(obj(message.get("result")).get("capabilities"))
                    require("error" not in message and caps.get("positionEncoding") == "utf-16"
                            and caps.get("definitionProvider") is True and caps.get("referencesProvider") is True
                            and caps.get("workspaceSymbolProvider") is True and caps.get("hoverProvider") is True
                            and caps.get("documentSymbolProvider") is True
                            and caps.get("renameProvider") == {"prepareProvider": True}
                            and "quickfix" in clients._array(obj(caps.get("codeActionProvider")).get("codeActionKinds"))
                            and isinstance(caps.get("completionProvider"), dict)
                            and obj(caps.get("signatureHelpProvider")).get("triggerCharacters") == ["(", ","],
                            "server did not advertise UTF-16 navigation")
                    initialized = True
                else:
                    _, _, _, result = expected[completed]
                    if result is None:
                        require("result" not in message and obj(message.get("error")).get("code") == -32803,
                                "dirty overlay retained a navigation result")
                    else:
                        require("error" not in message and message.get("result") == result,
                                "navigation locations differ on the wire")
                        if result is preview:
                            for raw_change in clients._array(obj(message.get("result")).get("documentChanges")):
                                require(type(obj(obj(raw_change).get("textDocument")).get("version")) is int,
                                        "rename edit lacks an integer version")
                    completed += 1
                pending = None
            continue
        require(direction == "client_to_server", "invalid definition wire direction")
        params = obj(message.get("params") or {})
        require(method != "textDocument/didSave", "client saved its definition overlay")
        if method == "textDocument/didClose":
            require(pending is None and completed == len(expected), "client closed the definition overlay early")
        if method in ("textDocument/didOpen", "textDocument/didChange"):
            require(pending is None, "client changed the overlay while awaiting a navigation result")
            document = obj(params.get("textDocument"))
            next_version = document.get("version")
            if document.get("uri") == provider.as_uri():
                if type(next_version) is not int or next_version <= dependency_version:
                    raise ValueError("stale provider overlay")
                dependency_version = next_version
                if method == "textDocument/didOpen":
                    require(completed == len(expected) - 4 and not dependency and document.get("text") == PROVIDER,
                            "unexpected provider opening")
                    dependency = PROVIDER
                else:
                    require(completed == len(expected) - 1 and bool(dependency), "unexpected provider edit")
                    for change in clients._array(params.get("contentChanges")):
                        dependency = clients._wire_source_edit(dependency, obj(change))
                continue
            if document.get("uri") != uri or type(next_version) is not int or next_version <= version:
                raise ValueError("unrelated or stale definition overlay")
            version = next_version
            if method == "textDocument/didOpen":
                require(initialized and source == "" and document.get("text") == DISK, "unexpected opening source")
                source = DISK
            else:
                require(source != "", "client changed an unopened definition overlay")
                for change in clients._array(params.get("contentChanges")):
                    source = clients._wire_source_edit(source, obj(change))
        if method in ("initialize", METHOD, REFERENCES, SYMBOLS, HOVER, SIGNATURE, OUTLINE, COMPLETION, PREPARE, RENAME, ACTION):
            if not isinstance(identity, (int, str)) or isinstance(identity, bool):
                raise ValueError("invalid definition request id")
            require(pending is None and identity not in request_ids, "concurrent or reused definition request id")
            if method != "initialize":
                require(initialized and completed < len(expected), "unexpected navigation request")
                expected_method, expected_source, include, expected_result = expected[completed]
                require(method == expected_method and source == expected_source,
                        f"navigation used an unexpected overlay or method at {completed}: {method}")
                if method == SYMBOLS:
                    require(params == {"query": "count"}, "client sent the wrong workspace symbol query")
                elif method == OUTLINE:
                    require(params == {"textDocument": {"uri": uri}}, "client requested the wrong document outline")
                elif method == ACTION:
                    action_range = closing_gap if expected_result is closing_fixes else gap
                    if expected_result is alternatives:
                        action_range = {"start": partial_point, "end": partial_point}
                    require(params == {"textDocument": {"uri": uri}, "range": action_range,
                                       "context": {"diagnostics": [], "only": ["quickfix"]}},
                            "client requested the wrong locked quick fix")
                    if expected_result is alternatives:
                        document = {"uri": uri, "version": version}
                        change = {"textDocument": document, "edits": [replacement]}
                        alternatives.append({"title": "Pass limit as argument 2 of Count", "kind": "quickfix",
                                             "edit": {"documentChanges": [change]}})
                    if expected_result is fixes:
                        document = {"uri": uri, "version": version}
                        fixes.append({"title": "Restore argument 2 of Count from locked source", "kind": "quickfix",
                                      "edit": {"documentChanges": [{"textDocument": document, "edits": [insertion]}]}})
                    if expected_result is closing_fixes:
                        document = {"uri": uri, "version": version}
                        edit = {"range": closing_gap, "newText": ")"}
                        closing_fixes.append({"title": "Restore ')' in the call to Count from locked source", "kind": "quickfix",
                                              "edit": {"documentChanges": [{"textDocument": document, "edits": [edit]}]}})
                else:
                    column = _column(DISK, 2, "1)") if method == SIGNATURE else use_start
                    if source == PARTIAL:
                        column = partial_point["character"]
                    elif method == COMPLETION:
                        column = point["character"] if source == MISSING else column + 2
                    expected_params: dict[str, object] = {"textDocument": {"uri": uri},
                                                          "position": {"line": 2, "character": column}}
                    if include is not None:
                        expected_params["context"] = {"includeDeclaration": include}
                    if method == PREPARE:
                        require(dependency == PROVIDER, "rename preparation lacked a current provider")
                    if method == RENAME:
                        expected_params["newName"] = "Measure"
                        if expected_result is preview:
                            require(dependency == PROVIDER, "rename preview lacked a current provider")
                            preview["documentChanges"] = [
                                {"textDocument": {"uri": uri, "version": version},
                                 "edits": [{"range": use["range"], "newText": "Measure"}]},
                                {"textDocument": {"uri": provider.as_uri(), "version": dependency_version},
                                 "edits": [{"range": location["range"], "newText": "Measure"}]},
                            ]
                        elif source == RENAMED:
                            require(dependency == RENAMED_PROVIDER, f"incomplete workspace edit application: {uri}")
                            expected_params["newName"] = "Scale"
                        elif dependency:
                            expected_params["position"] = {"line": 2, "character": _column(DISK, 2, "Pick")}
                            expected_params["newName"] = "Count"
                    require(params == expected_params, "client sent the wrong UTF-16 position or reference context")
            else:
                require(not initialized, "client initialized definition session twice")
                capabilities = obj(params.get("capabilities"))
                actions = obj(obj(capabilities.get("textDocument")).get("codeAction"))
                literal = obj(actions.get("codeActionLiteralSupport"))
                require("quickfix" in clients._array(obj(literal.get("codeActionKind")).get("valueSet")),
                        "client lacks literal quick fixes")
                require(obj(obj(capabilities.get("workspace")).get("workspaceEdit")).get("documentChanges") is True,
                        "client lacks versioned edits")
            pending = identity
            request_ids.add(identity)
    require(completed == len(expected) and pending is None and source == RENAMED and dependency == RENAMED_PROVIDER,
            "incomplete workspace navigation sequence")
    require(observation == expected_observation, f"workspace observations differ from the fixture: {observation}")


def qualify() -> dict[str, object]:
    return qualify_editor_pair("--qualify-package-definition", "locked-mathematical-package-definitions", DISK,
                               NEOVIM, ELISP, verify_session, setup=_setup)
