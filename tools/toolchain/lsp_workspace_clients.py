# SPDX-License-Identifier: Apache-2.0
"""Qualify locked package definition lookup in pinned Neovim and Emacs Eglot."""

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
        "public definition Nat Pick(Nat n) => /* 🚀 */ P.Count(n);\n")
DIRTY = DISK + "// unsaved\n"
PROVIDER = "module Editor.Provider;\npublic definition Nat /* 🚀 */ Count(Nat n) => n + 1;\n"
METHOD = "textDocument/definition"

NEOVIM = NEOVIM_CONNECT + r"""
local function definition()
  local line = vim.api.nvim_buf_get_lines(buf, 2, 3, false)[1]
  vim.api.nvim_win_set_cursor(0, {3, assert(line:find("Count", 1, true)) - 1})
  local params = vim.lsp.util.make_position_params(0, client.offset_encoding)
  local reply = assert(client:request_sync("textDocument/definition", params, 20000, buf))
  return reply.err and reply.err.code or assert(reply.result)
end
local fresh = definition()
vim.api.nvim_buf_set_lines(buf, -1, -1, false, {"// unsaved"})
local dirty = definition()
vim.api.nvim_buf_set_lines(buf, -2, -1, false, {})
local restored = definition()
local output = assert(io.open(vim.env.HOLDFAST_OBSERVATION, "wb"))
output:write(vim.json.encode({fresh=fresh, dirty=dirty, restored=restored, source=contents()}))
output:close()
""" + NEOVIM_SHUTDOWN

ELISP = ELISP_CONNECT + r"""
  (cl-labels ((definition ()
                (goto-char (point-min))
                (forward-line 2)
                (search-forward "Count" (line-end-position))
                (goto-char (match-beginning 0))
                (condition-case err
                    (jsonrpc-request server :textDocument/definition (eglot--TextDocumentPositionParams))
                  (jsonrpc-error (alist-get 'jsonrpc-error-code (cdr err))))))
    (let ((fresh (definition)) dirty restored)
      (goto-char (point-max))
      (insert "// unsaved\n")
      (eglot--signal-textDocument/didChange)
      (setq dirty (definition))
      (goto-char (point-max))
      (forward-line -1)
      (delete-region (point) (point-max))
      (eglot--signal-textDocument/didChange)
      (setq restored (definition))
      (let ((source (buffer-string)) (coding-system-for-write 'utf-8-unix))
        (with-temp-file (getenv "HOLDFAST_OBSERVATION")
          (insert (json-serialize (list :fresh fresh :dirty dirty :restored restored :source source)))))))
""" + ELISP_SHUTDOWN


def _column(source: str, row: int) -> int:
    return len(source.splitlines()[row].split("Count", 1)[0].encode("utf-16-le")) // 2


def _setup(workspace: Path) -> tuple[Path, tuple[str, ...]]:
    from toolchain import packages

    for package, module, source, dependencies in (
        ("provider", "Editor.Provider", PROVIDER, ""),
        ("client", "Editor.Client", DISK, 'provider = "v1"\n'),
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
    start = _column(PROVIDER, 1)
    location = {"uri": provider.as_uri(), "range": {"start": {"line": 1, "character": start},
                                                  "end": {"line": 1, "character": start + len("Count")}}}
    require(type(wire.get("exit_code")) is int and wire["exit_code"] == 0, "unclean editor exit")
    require(client.read_bytes() == DISK.encode("utf-8") and provider.read_bytes() == PROVIDER.encode("utf-8"),
            "workspace definition changed locked source bytes")
    require(observation == {"fresh": location, "dirty": -32803, "restored": location, "source": DISK},
            f"workspace definition observations differ from the fixture: {observation}")
    expected_sources = (DISK, DIRTY, DISK)
    source, version = "", -1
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
                            and caps.get("definitionProvider") is True, "server did not advertise UTF-16 definitions")
                    initialized = True
                else:
                    if completed == 1:
                        require("result" not in message and obj(message.get("error")).get("code") == -32803,
                                "dirty overlay retained a definition")
                    else:
                        require("error" not in message and message.get("result") == location,
                                "definition location differs on the wire")
                    completed += 1
                pending = None
            continue
        require(direction == "client_to_server", "invalid definition wire direction")
        params = obj(message.get("params") or {})
        require(method != "textDocument/didSave", "client saved its definition overlay")
        if method == "textDocument/didClose":
            require(pending is None and completed == len(expected_sources), "client closed the definition overlay early")
        if method in ("textDocument/didOpen", "textDocument/didChange"):
            document = obj(params.get("textDocument"))
            next_version = document.get("version")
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
        if method in ("initialize", METHOD):
            if not isinstance(identity, (int, str)) or isinstance(identity, bool):
                raise ValueError("invalid definition request id")
            require(pending is None and identity not in request_ids, "concurrent or reused definition request id")
            if method == METHOD:
                require(initialized and completed < len(expected_sources) and source == expected_sources[completed],
                        "definition used an unexpected overlay")
                require(params == {"textDocument": {"uri": uri},
                                   "position": {"line": 2, "character": _column(DISK, 2)}},
                        "client sent the wrong UTF-16 position")
            else:
                require(not initialized, "client initialized definition session twice")
            pending = identity
            request_ids.add(identity)
    require(completed == len(expected_sources) and pending is None and source == DISK,
            "incomplete workspace definition sequence")


def qualify() -> dict[str, object]:
    return qualify_editor_pair("--qualify-package-definition", "locked-mathematical-package-definitions", DISK,
                               NEOVIM, ELISP, verify_session, setup=_setup)
