# SPDX-License-Identifier: Apache-2.0
"""Check source verification in pinned editors on both copy-service masks."""

from pathlib import Path

from toolchain import lsp_clients as clients
from toolchain.lsp_proof_clients import verify_hovers
from toolchain.lsp_rename_clients import (
    ELISP_SETUP,
    ELISP_SHUTDOWN,
    NEOVIM_SETUP,
    NEOVIM_SHUTDOWN,
    qualify_editor_pair,
)

NEOVIM = NEOVIM_SETUP + r"""
local function find(text)
  for i, line in ipairs(vim.api.nvim_buf_get_lines(buf, 0, -1, false)) do
    local column = line:find(text, 1, true)
    if column then return i, column end
  end
  error(text)
end
local function hover()
  local row, col = find("raw < CAPACITY")
  vim.api.nvim_win_set_cursor(0, {row, col - 1})
  local params = vim.lsp.util.make_position_params(0, client.offset_encoding)
  local reply = assert(client:request_sync("textDocument/hover", params, 45000, buf))
  assert(not reply.err, vim.inspect(reply.err))
  return assert(reply.result)
end
local opened = hover()
local row, col = find("63u32")
vim.api.nvim_buf_set_text(buf, row - 1, col - 1, row - 1, col + 1, {"127"})
local changed = hover()
local out = assert(io.open(vim.env.HOLDFAST_OBSERVATION, "wb"))
out:write(vim.json.encode({opened=opened, changed=changed, source=contents()}))
out:close()
""" + NEOVIM_SHUTDOWN

ELISP = ELISP_SETUP + r"""
  (cl-labels ((hover ()
                (goto-char (point-min))
                (search-forward "raw < CAPACITY")
                (goto-char (match-beginning 0))
                (jsonrpc-request server :textDocument/hover (eglot--TextDocumentPositionParams) :timeout 45)))
    (let ((opened (hover)) changed)
      (goto-char (point-min))
      (search-forward "63u32")
      (replace-match "127u32" t t)
      (eglot--signal-textDocument/didChange)
      (setq changed (hover))
      (let ((source (buffer-string)) (coding-system-for-write 'utf-8-unix))
        (with-temp-file (getenv "HOLDFAST_OBSERVATION")
          (insert (json-serialize (list :opened opened :changed changed :source source)))))))
""" + ELISP_SHUTDOWN


def qualify() -> dict[str, object]:
    """The same authored fallback is unreachable before the edit and reachable afterwards."""
    disk = (Path(__file__).resolve().parents[2] / "examples/copy_service.hf").read_text(encoding="utf-8")
    opened = disk + "// unsaved\n"
    changed = opened.replace("index & 63u32", "index & 127u32")
    guard = "raw < CAPACITY"
    line = opened[:opened.index(guard)].count("\n")
    start = opened.splitlines()[line].index(guard)
    end = start + len(guard)
    scenarios = (
        ("opened", opened, start, end, "SlotIndex mask bound proved, fallback unreachable\nraw = index & 63u32",
         "Index 64 gives raw 0, guard true, result 0\nReplay checked (bit-vector RUP, Rocq and rocqchk)"),
        ("changed", changed, start, end, "SlotIndex mask bound refuted, fallback reachable\nraw = index & 127u32",
         "Index 64 gives raw 64, guard false, result 0\nReplay checked refutation (u32 evaluation)"),
    )

    def verify(wire: dict[str, object], observation: dict[str, object], uri: str) -> None:
        verify_hovers(wire, observation, uri, disk, line, scenarios)
        for key in ("opened", "changed"):
            value = clients._object(clients._object(observation[key])["contents"])["value"]
            clients._require(isinstance(value, str) and "C11 guard retained" in value
                             and "Target unknown (missing exact-image correspondence)" in value
                             and ("Certificate SHA-256" in value) == (key == "opened"),
                             f"{key} conflated replay, lowering or target evidence")

    return qualify_editor_pair("--qualify-verification-hover", "copy-service-verification-hover", disk,
                               NEOVIM, ELISP, verify, server_args=("--verification-hover",))
