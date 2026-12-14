# SPDX-License-Identifier: Apache-2.0
"""Qualify mathematical proof hover through independently pinned editors."""

from toolchain import lsp_clients as clients
from toolchain.lsp_rename_clients import (
    ELISP_SETUP,
    ELISP_SHUTDOWN,
    NEOVIM_SETUP,
    NEOVIM_SHUTDOWN,
    _range,
    qualify_editor_pair,
)

DISK = ("module Editor;\npublic Nat Bound(Nat n) { if (n == 4) {\n"
        "    /* 🚀 */ assert n == 4 by ?bound;\n} return n; }\n")
OPEN = DISK + "// unsaved\n"
CHANGED = OPEN.replace("n == 4", "n == 5")
REPAIRED = CHANGED.replace(" by ?bound", "")
WEAKENED = REPAIRED.replace("if (n == 5)", "if (n == 6)")
METHOD = "textDocument/hover"

NEOVIM = NEOVIM_SETUP + r"""
local function replace(row, old, new)
  local line = vim.api.nvim_buf_get_lines(buf, row - 1, row, false)[1]
  local first, last = assert(line:find(old, 1, true))
  vim.api.nvim_buf_set_lines(buf, row - 1, row, false,
    {line:sub(1, first - 1) .. new .. line:sub(last + 1)})
end
local function hover(spelling)
  local line = vim.api.nvim_buf_get_lines(buf, 2, 3, false)[1]
  vim.api.nvim_win_set_cursor(0, {3, assert(line:find(spelling, 1, true)) - 1})
  local params = vim.lsp.util.make_position_params(0, client.offset_encoding)
  local reply = assert(client:request_sync("textDocument/hover", params, 15000, buf))
  assert(not reply.err, vim.inspect(reply.err))
  return reply.result or vim.NIL
end
local opened = hover("?bound")
replace(2, "n == 4", "n == 5")
replace(3, "n == 4", "n == 5")
local changed = hover("?bound")
replace(3, " by ?bound", "")
local repaired = hover("assert")
local removed = hover(";")
replace(2, "n == 5", "n == 6")
local weakened = hover("assert")
local out = assert(io.open(vim.env.HOLDFAST_OBSERVATION, "wb"))
out:write(vim.json.encode({opened=opened, changed=changed, repaired=repaired, removed=removed,
  weakened=weakened, source=contents()}))
out:close()
""" + NEOVIM_SHUTDOWN

ELISP = ELISP_SETUP + r"""
  (cl-labels ((replace-on-line (line old new)
                (goto-char (point-min))
                (forward-line (1- line))
                (search-forward old (line-end-position))
                (replace-match new t t)
                (eglot--signal-textDocument/didChange))
              (hover (spelling)
                (goto-char (point-min))
                (forward-line 2)
                (search-forward spelling (line-end-position))
                (goto-char (match-beginning 0))
                (or (jsonrpc-request server :textDocument/hover (eglot--TextDocumentPositionParams)) :null)))
    (let ((opened (hover "?bound")) changed repaired removed weakened)
      (replace-on-line 2 "n == 4" "n == 5")
      (replace-on-line 3 "n == 4" "n == 5")
      (setq changed (hover "?bound"))
      (replace-on-line 3 " by ?bound" "")
      (setq repaired (hover "assert") removed (hover ";"))
      (replace-on-line 2 "n == 5" "n == 6")
      (setq weakened (hover "assert"))
      (let ((source (buffer-string)) (coding-system-for-write 'utf-8-unix))
        (with-temp-file (getenv "HOLDFAST_OBSERVATION")
          (insert (json-serialize (list :opened opened :changed changed :repaired repaired
                                        :removed removed :weakened weakened :source source)
                                  :null-object :null))))))
""" + ELISP_SHUTDOWN


def verify_session(wire: dict[str, object], observation: dict[str, object], uri: str) -> None:
    """Replay overlay delivery and compare resulting hovers to the source oracle."""
    scenarios = (
        ("opened", OPEN, 30, 36, "Named proof or term hole ?bound (unresolved)\nExpected Eq(Nat, n, 4)\n", "n: Nat"),
        ("changed", CHANGED, 30, 36, "Named proof or term hole ?bound (unresolved)\nExpected Eq(Nat, n, 5)\n", "n: Nat"),
        ("repaired", REPAIRED, 13, 19, "Assertion reconstructed by elaboration\nProposition Eq(Nat, n, 5)",
         "Branch fact eq_nat(n, 5)"),
        ("removed", REPAIRED, 26, 26, "", ""),
        ("weakened", WEAKENED, 13, 19, "Assertion unresolved\nExpected Eq(Nat, n, 5)\n", "branch fact eq_nat(n, 6)"),
    )
    verify_hovers(wire, observation, uri, DISK, 2, scenarios)


type HoverScenario = tuple[str, str, int, int, str, str]


def verify_hovers(wire: dict[str, object], observation: dict[str, object], uri: str,
                  disk: str, line: int, scenarios: tuple[HoverScenario, ...]) -> None:
    """Check versioned delivery, requested position, response and editor observation together."""
    require, obj, array = clients._require, clients._object, clients._array
    require(type(wire.get("exit_code")) is int and wire["exit_code"] == 0, "unclean editor exit")
    require(set(observation) == {"source", *(scenario[0] for scenario in scenarios)}, "incomplete client observations")
    source, version = "", -1
    received = 0
    initialized = False
    pending: int | str | None = None
    request_ids: set[int | str] = set()
    for index, raw in enumerate(array(wire.get("frames"))):
        frame = obj(raw)
        message = obj(frame.get("message"))
        require(frame.get("index") == index and message.get("jsonrpc") == "2.0", "invalid wire frame")
        method, identifier = message.get("method"), message.get("id")
        direction = frame.get("direction")
        if direction == "server_to_client":
            require(method != "workspace/applyEdit", "proof hover requested a source edit")
            if type(identifier) in (int, str) and identifier == pending:
                require("result" in message and "error" not in message, "proof-hover request failed")
                result = message["result"]
                if not initialized:
                    caps = obj(obj(result).get("capabilities"))
                    require(caps.get("positionEncoding") == "utf-16" and caps.get("hoverProvider") is True,
                            "server did not advertise UTF-16 hover")
                    initialized = True
                else:
                    key, _, start, end, prefix, context = scenarios[received]
                    require(observation[key] == result, f"{key} differs between client and wire")
                    if key == "removed":
                        require(result is None, "removed hole retained a hover")
                    else:
                        hover = obj(result)
                        content = obj(hover.get("contents"))
                        value = content.get("value")
                        require(hover.get("range") == _range(line, start, end) and content.get("kind") == "plaintext"
                                and isinstance(value, str) and value.startswith(prefix) and context in value,
                                f"{key} differs from the proof hover oracle")
                    received += 1
                pending = None
            continue
        require(direction == "client_to_server", "invalid wire direction")
        params = obj(message.get("params") or {})
        require(method != "textDocument/didSave", "proof-hover probe saved its overlay")
        if method == "textDocument/didClose":
            require(received == len(scenarios) and pending is None, "editor closed the overlay before the last hover")
        if method in ("initialize", METHOD):
            if not isinstance(identifier, (int, str)) or isinstance(identifier, bool):
                raise ValueError("invalid proof-hover request id")
            if identifier in request_ids or pending is not None:
                raise ValueError("concurrent or reused proof-hover request id")
            if method == METHOD:
                require(initialized and received < len(scenarios), "unexpected proof-hover request")
                key, expected_source, start, _, _, _ = scenarios[received]
                require(source == expected_source and params == {"textDocument": {"uri": uri},
                        "position": {"line": line, "character": start}}, f"{key} used the wrong overlay or position")
            else:
                require(not initialized, "editor initialized twice")
            pending = identifier
            request_ids.add(identifier)
        if method in ("textDocument/didOpen", "textDocument/didChange"):
            document = obj(params.get("textDocument"))
            next_version = document.get("version")
            if document.get("uri") != uri or type(next_version) is not int or next_version <= version:
                raise ValueError("unrelated or stale proof-hover overlay")
            version = next_version
            if method == "textDocument/didOpen":
                require(initialized and source == "" and document.get("text") == disk, "unexpected opening source")
                source = disk
            else:
                require(source != "", "changed unopened source")
                for change in array(params.get("contentChanges")):
                    source = clients._wire_source_edit(source, obj(change))
    require(received == len(scenarios) and pending is None, "incomplete proof-hover sequence")
    require(observation["source"] == source == scenarios[-1][1], "proof inspection changed the source")


def qualify() -> dict[str, object]:
    return qualify_editor_pair("--qualify-proof-hover", "standalone-mathematical-proof-hover", DISK, NEOVIM, ELISP,
                               verify_session, server_args=("--proof-hover",))
