# SPDX-License-Identifier: Apache-2.0
"""Two-client Neovim and Vim LSP interoperability qualification for pure HoldFast."""

import io
import json
import os
import platform
import re
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.request
import zipfile
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import cast

from filelock import FileLock

from toolchain import inspect_source, translate
from toolchain.atomic import atomic_path
from toolchain.authoring import format_source
from toolchain.compiler_services import diagnose, format_document
from toolchain.hashing import file_sha256, read_bounded, sha256_bytes
from toolchain.inspection_facts import validate_inspection
from toolchain.lsp_format import formatting_edits
from toolchain.lsp_services import (
    SEMANTIC_TOKEN_MODIFIERS,
    SEMANTIC_TOKEN_TYPES,
    project_inspection,
)
from toolchain.source import SourceSnapshot

TIMEOUT_SECONDS = 120
MAX_DOWNLOAD_BYTES = 64 * 1024 * 1024
MAX_MEMBER_COUNT = 4096

NEOVIM_VERSION = "0.13.0"
NEOVIM_TAG = f"v{NEOVIM_VERSION}"
NEOVIM_LICENSE_URL = f"https://raw.githubusercontent.com/neovim/neovim/{NEOVIM_TAG}/LICENSE.txt"
NEOVIM_LICENSE_SHA256 = "de23202ef9a51f5e654034190539739a4abece5505f2ce75e780791106707011"

VIM_WINDOWS_VERSION = "9.2.1600"
VIM_WINDOWS_DOWNLOAD = f"https://github.com/vim/vim-win32-installer/releases/download/v{VIM_WINDOWS_VERSION}"
VIM_LINUX_VERSION = "9.1.2141"
VIM_VERSION = VIM_WINDOWS_VERSION if sys.platform == "win32" else VIM_LINUX_VERSION
VIM_LINUX_BINARY = Path("/usr/bin/vim")
VIM_LINUX_UGANDA = Path("/usr/share/vim/vim91/doc/uganda.txt")
VIM_LINUX_COPYRIGHT = Path("/usr/share/doc/vim-common/copyright")
VIM_LINUX_UGANDA_SHA256 = "e8863e53a3a6e4e2ae33c4465f189f439d3125a5099865f7b0233d03e13e8226"
VIM_LINUX_COPYRIGHT_SHA256 = "302e996bdc0ed227fafe0531c2b6fb5359c69efe1592f34ba22186be2497c3c9"
VIM_LINUX_AARCH64_SHA256 = "600795c5eaa3320daa68a7b56e14efce25bd3bf4bb2181a02a28344f587137a6"

YEGAPPAN_LSP_COMMIT = "04fa7de0fe50183aea6c9b1f513a1b5c972622b0"
YEGAPPAN_LSP_URL = f"https://github.com/yegappan/lsp/archive/{YEGAPPAN_LSP_COMMIT}.tar.gz"
YEGAPPAN_LSP_ARCHIVE_SHA256 = "f4f07103ae3270de5462e3559248e8e0d44c47c7b26a186d766890929af06050"
YEGAPPAN_LSP_PREFIX = f"lsp-{YEGAPPAN_LSP_COMMIT}"
YEGAPPAN_LSP_FILES_SHA256: dict[str, str] = {
    "LICENSE": "1cd90ab40fd08eeff7573eecc935d076e45c7e01e7a86ff96c89f8a58b6094f6",
    "plugin/lsp.vim": "3d8d083485fdc56009cfbaee42f2e76f85d87f01d4dc536cb7619dfaa10d04e3",
    "autoload/lsp/lspserver.vim": "265fbf3d73d12c3d66223ed76c0ff2b0d589fff685d084cab3ef1b01fcd90988",
}


@dataclass(frozen=True, slots=True)
class ArchivePin:
    """Hash-pinned external client archive and its reviewed member digests."""

    url: str
    filename: str
    archive_sha256: str
    prefix: str
    executable: str
    required_sha256: dict[str, str]


NEOVIM_PINS: dict[tuple[str, str], ArchivePin] = {
    ("win32", "AMD64"): ArchivePin(
        url=f"https://github.com/neovim/neovim/releases/download/{NEOVIM_TAG}/nvim-win64.zip",
        filename=f"nvim-{NEOVIM_TAG}-win64.zip",
        archive_sha256="9d740f043722c2c400d36d8ca3fd2e56b8b4438c2dc52e4070111a91194537b8",
        prefix="nvim-win64",
        executable="bin/nvim.exe",
        required_sha256={
            "bin/nvim.exe": "08ccb1138742cc9cfd973929b12a814bbcd719b9a31fe41c7013c03086cdcc0e",
            "bin/lua51.dll": "43eeda35cdac1c00589e99b42702e5ad5ce65dc797d525d18f30f538316abc8a",
            "share/nvim/runtime/lua/vim/lsp.lua": (
                "c62e05f0754b10c803b215a6c9400b909abfa0a88213239a98f36e577ffeb271"
            ),
            "share/nvim/runtime/pack/dist/opt/netrw/LICENSE.txt": (
                "0dac5aa0e9035a9624a8310aaf5749a94a767651263faadbf85d566dc726a9a4"
            ),
        },
    ),
    ("win32", "ARM64"): ArchivePin(
        url=f"https://github.com/neovim/neovim/releases/download/{NEOVIM_TAG}/nvim-win-arm64.zip",
        filename=f"nvim-{NEOVIM_TAG}-win-arm64.zip",
        archive_sha256="51a78c5ea1efeeb1b2a4c2251f5816dbe59c69aac2579c383e68fe7cc5c20de8",
        prefix="nvim-win-arm64",
        executable="bin/nvim.exe",
        required_sha256={
            "bin/nvim.exe": "48cc920d0ba45c6b2eb431837cdf0237c67390eb3c95a1ce654c88a0e99ef26b",
            "bin/lua51.dll": "9d0afdb2e0c96ed83373341c609d6bdd9fa748d9bc4af22468aa88793003786f",
            "share/nvim/runtime/lua/vim/lsp.lua": (
                "c62e05f0754b10c803b215a6c9400b909abfa0a88213239a98f36e577ffeb271"
            ),
            "share/nvim/runtime/pack/dist/opt/netrw/LICENSE.txt": (
                "0dac5aa0e9035a9624a8310aaf5749a94a767651263faadbf85d566dc726a9a4"
            ),
        },
    ),
    ("linux", "aarch64"): ArchivePin(
        url=f"https://github.com/neovim/neovim/releases/download/{NEOVIM_TAG}/nvim-linux-arm64.tar.gz",
        filename=f"nvim-{NEOVIM_TAG}-linux-arm64.tar.gz",
        archive_sha256="2b7008f7f7dbf794b5d9e9a21422d629b4e46df98954b67eca1e0700c21f98b8",
        prefix="nvim-linux-arm64",
        executable="bin/nvim",
        required_sha256={
            "bin/nvim": "54e360067387084d47eb1fe4c491e4b27ce520e3dfadd6fefe82d827e6a8188a",
            "share/nvim/runtime/lua/vim/lsp.lua": (
                "1368fc60b777a517d04bcb833017859db677c51ce90c3b85eef6ce0843a902c3"
            ),
            "share/nvim/runtime/pack/dist/opt/netrw/LICENSE.txt": (
                "9c65b12c2e22ab4e628508c7baf96ecbf7016eaa608756ddd8476b5b23e46037"
            ),
        },
    ),
    ("linux", "x86_64"): ArchivePin(
        url=f"https://github.com/neovim/neovim/releases/download/{NEOVIM_TAG}/nvim-linux-x86_64.tar.gz",
        filename=f"nvim-{NEOVIM_TAG}-linux-x86_64.tar.gz",
        archive_sha256="c5729f72f4e1928b5a986237f6b9e0751471724734389c3d6110dab857a805a0",
        prefix="nvim-linux-x86_64",
        executable="bin/nvim",
        required_sha256={
            "bin/nvim": "6a8e5883a57c13d66972db92cbef70b6a2c90402f7ec11766b46f2b212097942",
            "share/nvim/runtime/lua/vim/lsp.lua": (
                "1368fc60b777a517d04bcb833017859db677c51ce90c3b85eef6ce0843a902c3"
            ),
            "share/nvim/runtime/pack/dist/opt/netrw/LICENSE.txt": (
                "9c65b12c2e22ab4e628508c7baf96ecbf7016eaa608756ddd8476b5b23e46037"
            ),
        },
    ),
}

VIM_WINDOWS_PINS: dict[str, ArchivePin] = {
    "ARM64": ArchivePin(
        url=f"{VIM_WINDOWS_DOWNLOAD}/gvim_{VIM_WINDOWS_VERSION}_arm64.zip",
        filename=f"gvim_{VIM_WINDOWS_VERSION}_arm64.zip",
        archive_sha256="f95bfc4ffae8a612fbbc6293e270417ff320f2945450d4526325e4ea1737b726",
        prefix="vim/vim92",
        executable="vim.exe",
        required_sha256={
            "vim.exe": "862da752e61207915989c0b2aaabeeb7f23c44d550ed77415969d6b5645d91ea",
            "vim64.dll": "5774a9d5ef156df16b3e55350b8e6568700f3d2781efb87e1ade808753d219fd",
            "libsodium.dll": "bff912f6988a072fc097ccb1a0669c6cd412807c127509aedba81aa0a022987e",
            "LICENSE.txt": "0b3f1f330cb1b179bb17c7c687d4cec601e0aa3462bc7f890ad4c3888d37d720",
            "doc/uganda.txt": "6cb5f72606f226ef9bb86f86f71732722b97ddb237ee0250744a3a1910b34991",
        },
    ),
    "AMD64": ArchivePin(
        url=f"{VIM_WINDOWS_DOWNLOAD}/gvim_{VIM_WINDOWS_VERSION}_x64.zip",
        filename=f"gvim_{VIM_WINDOWS_VERSION}_x64.zip",
        archive_sha256="0e478f35349cf40d55eda9f5e44722aab89af6dc65b99ec796ed343ab8337bd9",
        prefix="vim/vim92",
        executable="vim.exe",
        required_sha256={
            "vim.exe": "3f56214e4ab0dff781abd2f58d565dcb6b2c53b93bc19f7e3a1d8f096165616c",
            "vim64.dll": "d154b050ae274bef8f3ede57433b546f3af7606a9eab977424cb64c67ba09443",
            "libsodium.dll": "8b6c2fc823e60c7a181c5eb333871dac1432a042bc2d8eb420b11642c425c1d1",
            "LICENSE.txt": "0b3f1f330cb1b179bb17c7c687d4cec601e0aa3462bc7f890ad4c3888d37d720",
            "doc/uganda.txt": "6cb5f72606f226ef9bb86f86f71732722b97ddb237ee0250744a3a1910b34991",
        },
    ),
}

DISK_SENTINEL = "// disk sentinel: must never be read or modified by holdfast-lsp\n"

INITIAL_SOURCE = (
    "// 😀 café\n"
    "module Interop;\n"
    "public const Nat Limit = 1000;\n"
    "/// Computes a square for café 😀.\n"
    "public const Nat Square(const Nat value)=>value*value;\n"
    "public Nat Adjust(Nat base, const Nat multiplier, bool boost) {\n"
    "  const Nat start = Square(multiplier);\n"
    "  let scaled = start + base;\n"
    "  let Nat explicit = scaled;\n"
    "  if (boost) {\n"
    "    let branch = explicit + Limit;\n"
    "    return branch;\n"
    "  } else {\n"
    "    let branch = explicit;\n"
    "    return branch;\n"
    "  }\n"
    "}\n"
)

FORMATTED_SOURCE = format_source(INITIAL_SOURCE.encode("utf-8")).decode("utf-8")

UNICODE_DOC_SOURCE = FORMATTED_SOURCE.replace(
    "/// Computes a square for café 😀.",
    "/// Computes a square for café 😀!",
)

TYPE_ERROR_SOURCE = UNICODE_DOC_SOURCE.replace(
    "public const Nat Square(const Nat value) => value * value;",
    "// 😀 shift\npublic const Nat Square(const Nat value) => true;",
)

UNSUPPORTED_ERROR_SOURCE = TYPE_ERROR_SOURCE.replace(
    "public const Nat Square(const Nat value) => true;",
    "public const Nat Square(const Nat value) => value * value;",
).replace(
    "    const Nat start = Square(multiplier);",
    "    const Nat start = Square(base);",
)

RECOVERED_SOURCE = UNSUPPORTED_ERROR_SOURCE.replace(
    "    const Nat start = Square(base);",
    "    const Nat start = Square(multiplier);",
)

DELTA_SOURCE = "// \U0001f600 delta\r\nmodule Delta;\r\npublic Nat Id(Nat value) => value;\r\n"
RECOVERY_COMPLETION_SOURCE = "// \U0001f600 recovery\r\nmodule Recovery;\r\npublic Nat Use(Nat amount) => amzzz;\r\n"
DELTA_TOKEN_DATA = [2, 11, 2, 0, 1, 0, 7, 5, 1, 3, 0, 10, 5, 1, 2]

NEOVIM_SCRIPT = r"""
local target_path = vim.env.HOLDFAST_TARGET_FILE
local python_exe = vim.env.HOLDFAST_PYTHON_EXE
local run_py = vim.env.HOLDFAST_RUN_PY
local transcript_path = vim.env.HOLDFAST_TRANSCRIPT_FILE
local out_path = vim.env.HOLDFAST_CLIENT_OUT

local function fail(msg)
  io.stderr:write("neovim client failure: " .. tostring(msg) .. "\n")
  vim.cmd("cquit 1")
end

local function read_lines(text)
  local lines = vim.split(text, "\n", { plain = true })
  if lines[#lines] == "" then
    table.remove(lines, #lines)
  end
  return lines
end

local initial_source = table.concat({
  "// 😀 café",
  "module Interop;",
  "public const Nat Limit = 1000;",
  "/// Computes a square for café 😀.",
  "public const Nat Square(const Nat value)=>value*value;",
  "public Nat Adjust(Nat base, const Nat multiplier, bool boost) {",
  "  const Nat start = Square(multiplier);",
  "  let scaled = start + base;",
  "  let Nat explicit = scaled;",
  "  if (boost) {",
  "    let branch = explicit + Limit;",
  "    return branch;",
  "  } else {",
  "    let branch = explicit;",
  "    return branch;",
  "  }",
  "}",
}, "\n")

vim.cmd("edit " .. vim.fn.fnameescape(target_path))
local bufnr = vim.api.nvim_get_current_buf()
vim.bo[bufnr].filetype = "holdfast"
vim.bo[bufnr].swapfile = false
vim.bo[bufnr].fileformat = "unix"
vim.api.nvim_buf_set_lines(bufnr, 0, -1, false, read_lines(initial_source))

local diag_events = {}
vim.api.nvim_create_autocmd("DiagnosticChanged", {
  buffer = bufnr,
  callback = function()
    local items = vim.diagnostic.get(bufnr)
    local converted = {}
    for _, d in ipairs(items) do
      local user_data = (d.user_data and d.user_data.lsp) or {}
      table.insert(converted, {
        line = d.lnum,
        character = d.col,
        end_line = d.end_lnum,
        end_character = d.end_col,
        code = d.code or user_data.code,
        severity = d.severity,
        source = d.source,
        message = d.message,
      })
    end
    table.insert(diag_events, converted)
  end,
})

local server_exit
local client_id = vim.lsp.start({
  name = "holdfast-lsp",
  cmd = { python_exe, run_py, "holdfast-lsp", "--transcript", transcript_path },
  on_exit = function(code, signal) server_exit = {code, signal} end,
  root_dir = vim.fn.fnamemodify(target_path, ":h"),
  capabilities = vim.tbl_deep_extend("force", vim.lsp.protocol.make_client_capabilities(), {
    workspace = { workspaceEdit = { documentChanges = true } },
  }),
}, { bufnr = bufnr })

if not client_id then
  fail("vim.lsp.start returned nil")
end

local client = vim.lsp.get_client_by_id(client_id)
local ok_init = vim.wait(10000, function()
  return client and client.initialized and #diag_events >= 1
end, 10)
if not ok_init then
  fail("timed out waiting for initialization and initial diagnostics")
end

local uri = vim.uri_from_bufnr(bufnr)

local function sync_request(method, params)
  local done = false
  local res_err = nil
  local res_val = nil
  local ok_send = client:request(method, params, function(err, result)
    res_err = err
    res_val = result
    done = true
  end, bufnr)
  if not ok_send then
    fail("client:request failed for " .. method)
  end
  local ok_wait = vim.wait(10000, function() return done end, 10)
  if not ok_wait then
    fail("timed out waiting for " .. method)
  end
  if res_err ~= nil then
    fail(method .. " returned error: " .. vim.json.encode(res_err))
  end
  return res_val
end

local function pos_params(line, character)
  return {
    textDocument = { uri = uri },
    position = { line = line, character = character },
  }
end

local function ref_params(line, character, include_decl)
  return {
    textDocument = { uri = uri },
    position = { line = line, character = character },
    context = { includeDeclaration = include_decl },
  }
end

local function range_params(sline, schar, eline, echar)
  return {
    textDocument = { uri = uri },
    range = {
      start = { line = sline, character = schar },
      ["end"] = { line = eline, character = echar },
    },
  }
end

local stage1 = {
  diagnostics = diag_events[#diag_events],
  completion_square_call = sync_request("textDocument/completion", pos_params(6, 22)),
  completion_start_value = sync_request("textDocument/completion", pos_params(7, 15)),
  signature_square_call = sync_request("textDocument/signatureHelp", pos_params(6, 27)),
  hover_limit = sync_request("textDocument/hover", pos_params(2, 17)),
  hover_square_call = sync_request("textDocument/hover", pos_params(6, 20)),
  hover_multiplier = sync_request("textDocument/hover", pos_params(6, 27)),
  hover_scaled = sync_request("textDocument/hover", pos_params(7, 6)),
  hover_non_symbol = sync_request("textDocument/hover", pos_params(0, 3)),
  hover_half_open_end = sync_request("textDocument/hover", pos_params(6, 26)),
  definition_square_call = sync_request("textDocument/definition", pos_params(6, 20)),
  definition_branch_then = sync_request("textDocument/definition", pos_params(11, 11)),
  definition_branch_else = sync_request("textDocument/definition", pos_params(14, 11)),
  references_explicit_incl = sync_request("textDocument/references", ref_params(8, 10, true)),
  references_explicit_excl = sync_request("textDocument/references", ref_params(8, 10, false)),
  document_symbols = sync_request("textDocument/documentSymbol", { textDocument = { uri = uri } }),
  inlay_hints_full = sync_request("textDocument/inlayHint", range_params(0, 0, 17, 0)),
  inlay_hints_subrange = sync_request("textDocument/inlayHint", range_params(7, 0, 8, 0)),
  semantic_tokens_initial = sync_request("textDocument/semanticTokens/full", { textDocument = { uri = uri } }),
  rename_prepared = sync_request("textDocument/prepareRename", pos_params(7, 7)),
  rename_preview = sync_request("textDocument/rename", {
    textDocument = { uri = uri }, position = { line = 7, character = 7 }, newName = "rescaled",
  }),
}

local fmt_edits = sync_request("textDocument/formatting", {
  textDocument = { uri = uri },
  options = { tabSize = 4, insertSpaces = true },
})
local prev_diag_count = #diag_events
vim.lsp.util.apply_text_edits(vim.deepcopy(fmt_edits), bufnr, client.offset_encoding)
local ok_fmt_diag = vim.wait(10000, function() return #diag_events > prev_diag_count end, 10)
if not ok_fmt_diag then
  fail("timed out waiting for diagnostics after applying formatting edits")
end

local formatted_lines = vim.api.nvim_buf_get_lines(bufnr, 0, -1, false)
if formatted_lines[#formatted_lines] == "" then
  table.remove(formatted_lines, #formatted_lines)
end
local formatted_buffer_text = table.concat(formatted_lines, "\n") .. "\n"

local stage2 = {
  formatting_edits_initial = fmt_edits,
  formatted_buffer_text = formatted_buffer_text,
  diagnostics = diag_events[#diag_events],
  formatting_edits_idempotent = sync_request("textDocument/formatting", {
    textDocument = { uri = uri },
    options = { tabSize = 4, insertSpaces = true },
  }),
  semantic_tokens_formatted = sync_request("textDocument/semanticTokens/full", { textDocument = { uri = uri } }),
}

-- Stage 3: Same-line edit after supplementary character 😀 on line 5
prev_diag_count = #diag_events
vim.api.nvim_buf_set_lines(bufnr, 5, 6, false, { "/// Computes a square for café 😀!" })
local ok_doc_diag = vim.wait(10000, function() return #diag_events > prev_diag_count end, 10)
if not ok_doc_diag then
  fail("timed out waiting for diagnostics after same-line Unicode doc edit")
end
local stage3 = {
  diagnostics = diag_events[#diag_events],
  hover_square_unicode_doc = sync_request("textDocument/hover", pos_params(6, 17)),
}

-- Stage 4: Introduce type error after inserted // 😀 shift line
prev_diag_count = #diag_events
vim.api.nvim_buf_set_lines(bufnr, 6, 7, false, {
  "// 😀 shift",
  "public const Nat Square(const Nat value) => true;",
})
local ok_type_diag = vim.wait(10000, function()
  return #diag_events > prev_diag_count and #diag_events[#diag_events] == 1
end, 10)
if not ok_type_diag then
  fail("timed out waiting for type error diagnostic")
end
local stage4 = {
  diagnostics = diag_events[#diag_events],
  broken_hover = sync_request("textDocument/hover", pos_params(11, 22)),
  broken_definition = sync_request("textDocument/definition", pos_params(11, 22)),
  broken_references = sync_request("textDocument/references", ref_params(13, 12, true)),
  broken_document_symbols = sync_request("textDocument/documentSymbol", { textDocument = { uri = uri } }),
  broken_inlay_hints = sync_request("textDocument/inlayHint", range_params(0, 0, 25, 0)),
  broken_formatting = sync_request("textDocument/formatting", {
    textDocument = { uri = uri },
    options = { tabSize = 4, insertSpaces = true },
  }),
  broken_semantic_tokens = sync_request("textDocument/semanticTokens/full", { textDocument = { uri = uri } }),
}

-- Stage 5: Introduce unsupported constant-initializer error on shifted line 11
prev_diag_count = #diag_events
vim.api.nvim_buf_set_lines(bufnr, 7, 8, false, {
  "public const Nat Square(const Nat value) => value * value;",
})
vim.api.nvim_buf_set_lines(bufnr, 11, 12, false, {
  "    const Nat start = Square(base);",
})
local ok_unsup_diag = vim.wait(10000, function()
  return #diag_events > prev_diag_count
    and #diag_events[#diag_events] == 1
    and diag_events[#diag_events][1].code == "unsupported"
end, 10)
if not ok_unsup_diag then
  fail("timed out waiting for unsupported error diagnostic")
end
local stage5 = {
  diagnostics = diag_events[#diag_events],
}

-- Stage 6: Restore valid source at shifted coordinates, send workspace notifications, close, stop
prev_diag_count = #diag_events
vim.api.nvim_buf_set_lines(bufnr, 11, 12, false, {
  "    const Nat start = Square(multiplier);",
})
local ok_rec_diag = vim.wait(10000, function()
  return #diag_events > prev_diag_count and #diag_events[#diag_events] == 0
end, 10)
if not ok_rec_diag then
  fail("timed out waiting for recovery diagnostics")
end

local recovered_hover_square = sync_request("textDocument/hover", pos_params(11, 22))
local recovered_definition_multiplier = sync_request("textDocument/definition", pos_params(11, 29))
local recovered_inlay_hints = sync_request("textDocument/inlayHint", range_params(0, 0, 25, 0))
local recovered_semantic_tokens = sync_request("textDocument/semanticTokens/full", { textDocument = { uri = uri } })

-- Suspend background requests while probing exact published bases through this client.
vim.lsp.semantic_tokens.stop(bufnr, client_id)
local delta_base = sync_request("textDocument/semanticTokens/full", { textDocument = { uri = uri } })
prev_diag_count = #diag_events
vim.api.nvim_buf_set_lines(bufnr, 0, -1, false, {
  "// 😀 delta\r", "module Delta;\r", "public Nat Id(Nat value) => value;\r",
})
local ok_delta_diag = vim.wait(10000, function() return #diag_events > prev_diag_count end, 10)
if not ok_delta_diag then fail("timed out waiting for unsaved CRLF delta edit") end
local function delta_request(previous)
  return sync_request("textDocument/semanticTokens/full/delta", {
    textDocument = { uri = uri }, previousResultId = previous,
  })
end
local delta_changed = delta_request(delta_base.resultId)
local delta_unchanged = delta_request(delta_changed.resultId)
local delta_unknown = delta_request("unknown-client-base")

prev_diag_count = #diag_events
client:notify("workspace/didChangeConfiguration", { settings = {} })
local ok_cfg_diag = vim.wait(10000, function() return #diag_events > prev_diag_count end, 10)
if not ok_cfg_diag then
  fail("timed out waiting for didChangeConfiguration diagnostics")
end
local delta_invalidated = delta_request(delta_unknown.resultId)
local delta = {
  base = delta_base, changed = delta_changed, unchanged = delta_unchanged,
  unknown = delta_unknown, invalidated = delta_invalidated,
}

prev_diag_count = #diag_events
client:notify("workspace/didChangeWatchedFiles", {
  changes = { { uri = uri .. ".deleted", type = 3 } },
})
local ok_watch_diag = vim.wait(10000, function() return #diag_events > prev_diag_count end, 10)
if not ok_watch_diag then
  fail("timed out waiting for didChangeWatchedFiles diagnostics")
end

prev_diag_count = #diag_events
vim.api.nvim_buf_set_lines(bufnr, 0, -1, false, {
  "// 😀 recovery\r", "module Recovery;\r", "public Nat Use(Nat amount) => amzzz;\r",
})
if not vim.wait(10000, function()
  return #diag_events > prev_diag_count and #diag_events[#diag_events] == 1
end, 10) then fail("timed out waiting for unfinished-source diagnostics") end
local recovery_completion = sync_request("textDocument/completion", pos_params(2, 32))
prev_diag_count = #diag_events
vim.api.nvim_buf_set_lines(bufnr, 0, -1, false, {
  "// 😀 delta\r", "module Delta;\r", "public Nat Id(Nat value) => value;\r",
})
if not vim.wait(10000, function()
  return #diag_events > prev_diag_count and #diag_events[#diag_events] == 0
end, 10) then fail("timed out waiting for source restoration after completion") end

client:notify("$/cancelRequest", { id = 99999 })

vim.api.nvim_buf_delete(bufnr, { force = true })
local stage6 = {
  diagnostics = diag_events[#diag_events],
  recovered_hover_square = recovered_hover_square,
  recovered_definition_multiplier = recovered_definition_multiplier,
  recovered_inlay_hints = recovered_inlay_hints,
  recovered_semantic_tokens = recovered_semantic_tokens,
}

local out = {
  client = "neovim",
  version = string.format("%d.%d.%d", vim.version().major, vim.version().minor, vim.version().patch),
  uri = uri,
  offset_encoding = client.offset_encoding,
  versioned_rename = true,
  server_info = client.server_info,
  server_capabilities = client.server_capabilities,
  stage1 = stage1,
  stage2 = stage2,
  stage3 = stage3,
  stage4 = stage4,
  stage5 = stage5,
  stage6 = stage6,
  delta = delta,
  recovery_completion = recovery_completion,
}

client:stop()
local ok_stop = vim.wait(10000, function() return server_exit ~= nil and client:is_stopped() end, 10)
if not ok_stop then
  fail("timed out waiting for client:stop()")
end
if server_exit[1] ~= 0 or server_exit[2] ~= 0 then
  fail("server exited abnormally: " .. vim.inspect(server_exit))
end

local fh = assert(io.open(out_path, "wb"))
fh:write(vim.json.encode(out))
fh:close()
vim.cmd("qall!")
"""

VIM_SCRIPT = r"""vim9script
filetype on
execute 'set runtimepath^=' .. fnameescape($HOLDFAST_YEGAPPAN_LSP_ROOT)
execute 'source ' .. fnameescape($HOLDFAST_YEGAPPAN_LSP_ROOT .. '/plugin/lsp.vim')
import autoload 'lsp/buffer.vim' as buf
import autoload 'lsp/diag.vim' as diag

def Fail(msg: string)
  writefile(['vim client failure: ' .. msg], $HOLDFAST_CLIENT_OUT .. '.err')
  cquit 1
enddef

def WaitUntil(Pred: func(): bool, label: string)
  var loops = 0
  while !Pred() && loops < 500
    sleep 20m
    loops += 1
  endwhile
  if !Pred()
    Fail('timed out waiting for ' .. label)
  endif
enddef

def ConvertDiags(items: list<dict<any>>): list<dict<any>>
  var res: list<dict<any>> = []
  for d in items
    res->add({
      line: d.range.start.line,
      character: d.range.start.character,
      end_line: d.range.end.line,
      end_character: d.range.end.character,
      code: d->get('code', ''),
      severity: d->get('severity', 0),
      source: d->get('source', ''),
      message: d.message,
    })
  endfor
  return res
enddef

def RpcResult(lserver: dict<any>, method: string, params: dict<any>): any
  var reply = lserver.rpc(method, params, {timeout: 10000, handleError: false})
  if reply->has_key('error')
    Fail(method .. ' returned error: ' .. json_encode(reply.error))
  endif
  return reply->get('result', v:null)
enddef

def RpcRefusal(lserver: dict<any>, method: string, params: dict<any>): dict<any>
  # The pinned plugin discards error envelopes in its synchronous RPC wrapper.
  var reply = lserver.job->ch_evalexpr({method: method, params: params}, {timeout: 10000})
  return reply->get('error', {})
enddef

def RunQualification()
  var target_path = $HOLDFAST_TARGET_FILE
  var python_exe = $HOLDFAST_PYTHON_EXE
  var run_py = $HOLDFAST_RUN_PY
  var transcript_path = $HOLDFAST_TRANSCRIPT_FILE
  var out_path = $HOLDFAST_CLIENT_OUT
  var inc_sync = $HOLDFAST_VIM_INCREMENTAL == '1'

  autocmd BufNewFile,BufRead *.hf setfiletype holdfast
  g:LspEnable()
  g:LspOptionsSet({
    autoHighlightDiags: true,
    showInlayHints: true,
    semanticHighlight: true,
    ultisnipsSupport: false,
    incrementalSync: inc_sync,
  })
  g:LspAddServer([{
    name: 'holdfast-lsp',
    filetype: ['holdfast'],
    path: python_exe,
    args: [run_py, 'holdfast-lsp', '--transcript', transcript_path],
    features: {diagnostics: true, documentFormatting: true, inlayHints: true, semanticHighlight: true},
    syncInit: true,
  }])

  execute 'edit ' .. fnameescape(target_path)
  setlocal fileformat=unix
  setlocal expandtab
  setlocal shiftwidth=4
  setlocal tabstop=4
  var bnr = bufnr('%')

  WaitUntil(() => g:LspServerReady(), 'LspServerReady')
  var lserver = buf.BufLspServerGet(bnr)
  if lserver->empty()
    Fail('BufLspServerGet returned empty dict')
  endif

  var initial_lines = [
    '// 😀 café',
    'module Interop;',
    'public const Nat Limit = 1000;',
    '/// Computes a square for café 😀.',
    'public const Nat Square(const Nat value)=>value*value;',
    'public Nat Adjust(Nat base, const Nat multiplier, bool boost) {',
    '  const Nat start = Square(multiplier);',
    '  let scaled = start + base;',
    '  let Nat explicit = scaled;',
    '  if (boost) {',
    '    let branch = explicit + Limit;',
    '    return branch;',
    '  } else {',
    '    let branch = explicit;',
    '    return branch;',
    '  }',
    '}',
  ]
  # An empty diagnostic list before the first reply says nothing about the edited buffer.
  WaitUntil(() => diag.GetDiagsForBuf(bnr)->len() == 1 && diag.GetDiagsForBuf(bnr)[0]->get('code', '') == 'syntax', 'disk sentinel diagnostic')
  setline(1, initial_lines)
  listener_flush()

  var uri = lserver.getTextDocPosition(false).textDocument.uri
  WaitUntil(() => diag.GetDiagsForBuf(bnr)->empty(), 'initial clean diagnostics')

  var PosParams = (line: number, character: number): dict<any> => ({
    textDocument: {uri: uri},
    position: {line: line, character: character},
  })
  var RefParams = (line: number, character: number, inc: bool): dict<any> => ({
    textDocument: {uri: uri},
    position: {line: line, character: character},
    context: {includeDeclaration: inc},
  })
  var RangeParams = (sline: number, schar: number, eline: number, echar: number): dict<any> => ({
    textDocument: {uri: uri},
    range: {
      start: {line: sline, character: schar},
      end: {line: eline, character: echar},
    },
  })

  # Exercise high-level yegappan/lsp editor commands on Stage 1 buffer
  cursor(7, 21)
  LspGotoDefinition
  var goto_def_cursor = [line('.'), col('.')]

  var stage1 = {
    diagnostics: ConvertDiags(diag.GetDiagsForBuf(bnr)),
    completion_square_call: RpcResult(lserver, 'textDocument/completion', PosParams(6, 22)),
    completion_start_value: RpcResult(lserver, 'textDocument/completion', PosParams(7, 15)),
    signature_square_call: RpcResult(lserver, 'textDocument/signatureHelp', PosParams(6, 27)),
    goto_definition_cursor_1based: goto_def_cursor,
    hover_limit: RpcResult(lserver, 'textDocument/hover', PosParams(2, 17)),
    hover_square_call: RpcResult(lserver, 'textDocument/hover', PosParams(6, 20)),
    hover_multiplier: RpcResult(lserver, 'textDocument/hover', PosParams(6, 27)),
    hover_scaled: RpcResult(lserver, 'textDocument/hover', PosParams(7, 6)),
    hover_non_symbol: RpcResult(lserver, 'textDocument/hover', PosParams(0, 3)),
    hover_half_open_end: RpcResult(lserver, 'textDocument/hover', PosParams(6, 26)),
    definition_square_call: RpcResult(lserver, 'textDocument/definition', PosParams(6, 20)),
    definition_branch_then: RpcResult(lserver, 'textDocument/definition', PosParams(11, 11)),
    definition_branch_else: RpcResult(lserver, 'textDocument/definition', PosParams(14, 11)),
    references_explicit_incl: RpcResult(lserver, 'textDocument/references', RefParams(8, 10, true)),
    references_explicit_excl: RpcResult(lserver, 'textDocument/references', RefParams(8, 10, false)),
    document_symbols: RpcResult(lserver, 'textDocument/documentSymbol', {textDocument: {uri: uri}}),
    inlay_hints_full: RpcResult(lserver, 'textDocument/inlayHint', RangeParams(0, 0, 17, 0)),
    inlay_hints_subrange: RpcResult(lserver, 'textDocument/inlayHint', RangeParams(7, 0, 8, 0)),
    semantic_tokens_initial: RpcResult(lserver, 'textDocument/semanticTokens/full', {textDocument: {uri: uri}}),
    rename_prepared: RpcRefusal(lserver, 'textDocument/prepareRename', PosParams(7, 7)),
    rename_preview: RpcRefusal(lserver, 'textDocument/rename', {
      textDocument: {uri: uri}, position: {line: 7, character: 7}, newName: 'rescaled',
    }),
  }

  # Stage 2: Query formatting edits, then run :LspFormat to apply them in the Vim buffer
  var fmt_edits = RpcResult(lserver, 'textDocument/formatting', {
    textDocument: {uri: uri},
    options: {tabSize: 4, insertSpaces: true},
  })
  LspFormat
  listener_flush()
  WaitUntil(() => line('$') >= 24, 'formatted buffer line count')
  var fmt_lines = getline(1, '$')
  if !fmt_lines->empty() && fmt_lines[-1] == ''
    fmt_lines->remove(-1)
  endif
  var formatted_buffer_text = fmt_lines->join("\n") .. "\n"

  var stage2 = {
    formatting_edits_initial: fmt_edits,
    formatted_buffer_text: formatted_buffer_text,
    diagnostics: ConvertDiags(diag.GetDiagsForBuf(bnr)),
    formatting_edits_idempotent: RpcResult(lserver, 'textDocument/formatting', {
      textDocument: {uri: uri},
      options: {tabSize: 4, insertSpaces: true},
    }),
    semantic_tokens_formatted: RpcResult(lserver, 'textDocument/semanticTokens/full', {textDocument: {uri: uri}}),
  }

  # Stage 3: Same-line edit after supplementary character 😀 on line 6 (1-based)
  setline(6, '/// Computes a square for café 😀!')
  listener_flush()
  var stage3 = {
    diagnostics: ConvertDiags(diag.GetDiagsForBuf(bnr)),
    hover_square_unicode_doc: RpcResult(lserver, 'textDocument/hover', PosParams(6, 17)),
  }

  # Stage 4: Introduce type error after inserted // 😀 shift line
  setline(7, '// 😀 shift')
  append(7, 'public const Nat Square(const Nat value) => true;')
  listener_flush()
  WaitUntil(() => diag.GetDiagsForBuf(bnr)->len() == 1 && diag.GetDiagsForBuf(bnr)[0]->get('code', '') == 'type', 'type diagnostic')
  var stage4 = {
    diagnostics: ConvertDiags(diag.GetDiagsForBuf(bnr)),
    broken_hover: RpcResult(lserver, 'textDocument/hover', PosParams(11, 22)),
    broken_definition: RpcResult(lserver, 'textDocument/definition', PosParams(11, 22)),
    broken_references: RpcResult(lserver, 'textDocument/references', RefParams(13, 12, true)),
    broken_document_symbols: RpcResult(lserver, 'textDocument/documentSymbol', {textDocument: {uri: uri}}),
    broken_inlay_hints: RpcResult(lserver, 'textDocument/inlayHint', RangeParams(0, 0, 25, 0)),
    broken_formatting: RpcResult(lserver, 'textDocument/formatting', {
      textDocument: {uri: uri},
      options: {tabSize: 4, insertSpaces: true},
    }),
    broken_semantic_tokens: RpcResult(lserver, 'textDocument/semanticTokens/full', {textDocument: {uri: uri}}),
  }

  # Stage 5: Introduce unsupported constant-initializer error on shifted 1-based line 12
  setline(8, 'public const Nat Square(const Nat value) => value * value;')
  setline(12, '    const Nat start = Square(base);')
  listener_flush()
  WaitUntil(() => diag.GetDiagsForBuf(bnr)->len() == 1 && diag.GetDiagsForBuf(bnr)[0]->get('code', '') == 'unsupported', 'unsupported diagnostic')
  var stage5 = {
    diagnostics: ConvertDiags(diag.GetDiagsForBuf(bnr)),
  }

  # Stage 6: Restore valid source at shifted coordinates, send workspace notifications, close, stop
  setline(12, '    const Nat start = Square(multiplier);')
  listener_flush()
  WaitUntil(() => diag.GetDiagsForBuf(bnr)->empty(), 'recovered clean diagnostics')

  var recovered_hover_square = RpcResult(lserver, 'textDocument/hover', PosParams(11, 22))
  var recovered_definition_multiplier = RpcResult(lserver, 'textDocument/definition', PosParams(11, 29))
  var recovered_inlay_hints = RpcResult(lserver, 'textDocument/inlayHint', RangeParams(0, 0, 25, 0))
  var recovered_semantic_tokens = RpcResult(lserver, 'textDocument/semanticTokens/full', {textDocument: {uri: uri}})

  # Suspend background requests while probing exact published bases through this client.
  lserver.isSemanticTokensProvider = false
  var delta_base = RpcResult(lserver, 'textDocument/semanticTokens/full', {textDocument: {uri: uri}})
  setline(1, ["// 😀 delta\r", "module Delta;\r", "public Nat Id(Nat value) => value;\r"])
  deletebufline(bnr, 4, '$')
  listener_flush()
  var DeltaRequest = (previous: string): dict<any> => RpcResult(lserver, 'textDocument/semanticTokens/full/delta', {
    textDocument: {uri: uri}, previousResultId: previous,
  })
  var delta_changed = DeltaRequest(delta_base.resultId)
  var delta_unchanged = DeltaRequest(delta_changed.resultId)
  var delta_unknown = DeltaRequest('unknown-client-base')

  lserver.sendNotification('workspace/didChangeConfiguration', {settings: {}})
  var delta_invalidated = DeltaRequest(delta_unknown.resultId)
  lserver.sendNotification('workspace/didChangeWatchedFiles', {
    changes: [{uri: uri .. '.deleted', type: 3}],
  })
  lserver.sendNotification('$/cancelRequest', {id: 99999})
  WaitUntil(() => diag.GetDiagsForBuf(bnr)->empty(), 'post-notification clean diagnostics')

  setline(1, ["// 😀 recovery\r", "module Recovery;\r", "public Nat Use(Nat amount) => amzzz;\r"])
  listener_flush()
  WaitUntil(() => diag.GetDiagsForBuf(bnr)->len() == 1 && diag.GetDiagsForBuf(bnr)[0]->get('code', '') == 'name', 'unfinished-source diagnostics')
  var recovery_completion = RpcResult(lserver, 'textDocument/completion', PosParams(2, 32))
  setline(1, ["// 😀 delta\r", "module Delta;\r", "public Nat Id(Nat value) => value;\r"])
  listener_flush()
  WaitUntil(() => diag.GetDiagsForBuf(bnr)->empty(), 'source restoration after completion')

  var raw_caps = lserver.caps->deepcopy()
  var srv_info = raw_caps->get('~additionalInitResult_serverInfo', {})
  if raw_caps->has_key('~additionalInitResult_serverInfo')
    raw_caps->remove('~additionalInitResult_serverInfo')
  endif
  var offset_enc = raw_caps->get('positionEncoding', '')

  execute 'bwipeout! ' .. bnr
  lserver.stopServer()
  WaitUntil(() => filereadable(transcript_path) == 1, 'server transcript after shutdown')

  var out = {
    client: 'vim-yegappan-lsp',
    version: string(v:version) .. '.' .. string(v:versionlong % 10000),
    incremental_sync: inc_sync,
    uri: uri,
    offset_encoding: offset_enc,
    versioned_rename: false,
    server_info: srv_info,
    server_capabilities: raw_caps,
    stage1: stage1,
    stage2: stage2,
    stage3: stage3,
    stage4: stage4,
    stage5: stage5,
    stage6: {
      diagnostics: [],
      recovered_hover_square: recovered_hover_square,
      recovered_definition_multiplier: recovered_definition_multiplier,
      recovered_inlay_hints: recovered_inlay_hints,
      recovered_semantic_tokens: recovered_semantic_tokens,
    },
    delta: {
      base: delta_base, changed: delta_changed, unchanged: delta_unchanged,
      unknown: delta_unknown, invalidated: delta_invalidated,
    },
    recovery_completion: recovery_completion,
  }
  writefile([json_encode(out)], out_path)
enddef

try
  RunQualification()
catch
  Fail(v:exception .. ' at ' .. v:throwpoint)
endtry
"""


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _object(value: object, label: str = "object") -> dict[str, object]:
    _require(isinstance(value, dict), f"expected {label} to be an object")
    return cast("dict[str, object]", value)


def _array(value: object, label: str = "array") -> list[object]:
    _require(isinstance(value, list), f"expected {label} to be an array")
    return cast("list[object]", value)


def _platform_key() -> tuple[str, str]:
    machine = platform.machine()
    normalized = {"arm64": "aarch64", "amd64": "x86_64"}.get(machine.lower(), machine)
    if sys.platform == "win32":
        normalized = "ARM64" if machine.upper() == "ARM64" else "AMD64"
    key = (sys.platform, normalized)
    if key not in NEOVIM_PINS:
        raise ValueError(f"unsupported platform for LSP client qualification: {key!r}")
    return key


def _download_bytes(url: str, expected_sha256: str, cache_dir: Path, filename: str) -> bytes:
    _require(url.startswith("https://"), f"refusing non-HTTPS client artifact URL: {url}")
    cache_dir.mkdir(parents=True, exist_ok=True)
    cached = cache_dir / filename
    if cached.is_file():
        existing = cached.read_bytes()
        if sha256_bytes(existing) == expected_sha256:
            return existing
        cached.unlink(missing_ok=True)
    with urllib.request.urlopen(url, timeout=TIMEOUT_SECONDS) as response:  # noqa: S310
        data = read_bounded(response, MAX_DOWNLOAD_BYTES)
    _require(len(data) <= MAX_DOWNLOAD_BYTES, f"downloaded artifact exceeds byte limit: {filename}")
    actual = sha256_bytes(data)
    _require(
        actual == expected_sha256,
        f"downloaded artifact digest mismatch for {filename}: expected {expected_sha256}, got {actual}",
    )
    with atomic_path(cached) as pending:
        pending.write_bytes(data)
    return data


def _validate_relative_member(name: str, prefix: str) -> str | None:
    if "\\" in name:
        raise ValueError(f"archive member contains backslash: {name!r}")
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(f"unsafe archive member path: {name!r}")
    if not path.is_relative_to(prefix):
        raise ValueError(f"archive member outside expected prefix {prefix!r}: {name!r}")
    relative = path.relative_to(prefix)
    return relative.as_posix() if relative.parts else None


def extract_verified_archive(
    archive_bytes: bytes,
    pin: ArchivePin,
    destination: Path,
    *,
    allow_predicate: tuple[str, ...] = (),
) -> dict[str, str]:
    """Authenticate an archive's SHA-256 and extract only reviewed members."""
    actual_archive = sha256_bytes(archive_bytes)
    _require(
        actual_archive == pin.archive_sha256,
        f"archive SHA-256 mismatch for {pin.filename}: expected {pin.archive_sha256}, got {actual_archive}",
    )
    extracted_digests: dict[str, str] = {}

    def _permitted(rel: str) -> bool:
        return rel in pin.required_sha256 or rel.startswith(allow_predicate)

    def _write_member(rel: str, payload: bytes) -> None:
        extracted_digests[rel] = sha256_bytes(payload)
        target = destination / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(payload)
        if rel == pin.executable and sys.platform != "win32":
            target.chmod(target.stat().st_mode | stat.S_IXUSR)

    if pin.filename.endswith(".zip"):
        with zipfile.ZipFile(io.BytesIO(archive_bytes)) as bundle:
            infos = bundle.infolist()
            _require(len(infos) <= MAX_MEMBER_COUNT, "zip archive exceeds member limit")
            for info in infos:
                if info.is_dir():
                    continue
                rel = _validate_relative_member(info.filename, pin.prefix)
                if rel is None or not _permitted(rel):
                    continue
                _require(rel not in extracted_digests, f"duplicate zip member {rel!r}")
                _require(0 <= info.file_size <= MAX_DOWNLOAD_BYTES, f"oversized zip member {rel!r}")
                _write_member(rel, bundle.read(info))
    elif pin.filename.endswith(".tar.gz"):
        with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode="r:gz") as bundle:
            members = bundle.getmembers()
            _require(len(members) <= MAX_MEMBER_COUNT, "tar archive exceeds member limit")
            for member in members:
                if member.isdir():
                    continue
                rel = _validate_relative_member(member.name, pin.prefix)
                if rel is None or not _permitted(rel):
                    continue
                _require(member.isfile(), f"selected tar member {rel!r} is not a regular file")
                _require(rel not in extracted_digests, f"duplicate tar member {rel!r}")
                _require(0 <= member.size <= MAX_DOWNLOAD_BYTES, f"oversized tar member {rel!r}")
                stream = bundle.extractfile(member)
                if stream is None:
                    raise ValueError(f"unreadable tar member {rel!r}")
                with stream:
                    payload = read_bounded(stream, MAX_DOWNLOAD_BYTES)
                _write_member(rel, payload)
    else:
        raise ValueError(f"unsupported archive format: {pin.filename}")

    for required_rel, expected_digest in pin.required_sha256.items():
        actual_digest = extracted_digests.get(required_rel)
        _require(
            actual_digest == expected_digest,
            f"member digest mismatch for {required_rel}: expected {expected_digest}, got {actual_digest}",
        )
    return extracted_digests


def _stage_neovim(cache_dir: Path, stage_dir: Path) -> tuple[Path, dict[str, object]]:
    key = _platform_key()
    pin = NEOVIM_PINS[key]
    archive_bytes = _download_bytes(pin.url, pin.archive_sha256, cache_dir, pin.filename)
    license_bytes = _download_bytes(
        NEOVIM_LICENSE_URL,
        NEOVIM_LICENSE_SHA256,
        cache_dir,
        f"neovim-{NEOVIM_TAG}-LICENSE.txt",
    )
    nvim_root = stage_dir / "neovim"
    digests = extract_verified_archive(
        archive_bytes,
        pin,
        nvim_root,
        allow_predicate=("share/nvim/runtime/lua/",),
    )
    (nvim_root / "LICENSE.txt").write_bytes(license_bytes)
    executable = nvim_root / pin.executable
    done = subprocess.run(
        [str(executable), "--version"],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=30,
        check=False,
    )
    first_line = done.stdout.splitlines()[0].strip() if done.stdout else ""
    _require(
        done.returncode == 0 and first_line == f"NVIM v{NEOVIM_VERSION}",
        f"unexpected Neovim --version output: {first_line!r}",
    )
    return executable, {
        "name": "neovim",
        "version": NEOVIM_VERSION,
        "license": "Apache-2.0 AND Vim",
        "archive_url": pin.url,
        "archive_sha256": pin.archive_sha256,
        "license_url": NEOVIM_LICENSE_URL,
        "license_sha256": sha256_bytes(license_bytes),
        "executable_sha256": digests[pin.executable],
        "verified_files_sha256": {rel: digests[rel] for rel in sorted(pin.required_sha256)},
        "extracted_file_count": len(digests),
    }


def _check_vim_version(output: str, version: str) -> None:
    series, patch = version.rsplit(".", 1)
    _require(
        output.startswith(f"VIM - Vi IMproved {series} ")
        and re.search(rf"^Included patches: [0-9, -]+-{patch}$", output, re.MULTILINE) is not None,
        f"unexpected Vim --version output for {version}",
    )


def _stage_vim_and_plugin(cache_dir: Path, stage_dir: Path) -> tuple[Path, Path, dict[str, object]]:
    plugin_pin = ArchivePin(
        url=YEGAPPAN_LSP_URL,
        filename=f"yegappan-lsp-{YEGAPPAN_LSP_COMMIT[:12]}.tar.gz",
        archive_sha256=YEGAPPAN_LSP_ARCHIVE_SHA256,
        prefix=YEGAPPAN_LSP_PREFIX,
        executable="plugin/lsp.vim",
        required_sha256=YEGAPPAN_LSP_FILES_SHA256,
    )
    plugin_archive = _download_bytes(
        plugin_pin.url,
        plugin_pin.archive_sha256,
        cache_dir,
        plugin_pin.filename,
    )
    plugin_root = stage_dir / "yegappan-lsp"
    plugin_digests = extract_verified_archive(
        plugin_archive,
        plugin_pin,
        plugin_root,
        allow_predicate=("autoload/lsp/",),
    )

    key = _platform_key()
    if key[0] == "win32":
        vim_pin = VIM_WINDOWS_PINS[key[1]]
        vim_archive = _download_bytes(vim_pin.url, vim_pin.archive_sha256, cache_dir, vim_pin.filename)
        vim_root = stage_dir / "vim"
        vim_digests = extract_verified_archive(vim_archive, vim_pin, vim_root)
        # Never extract non-allowlisted third-party binaries/DLLs from the Windows installer zip.
        _require(
            set(vim_digests) == set(vim_pin.required_sha256),
            f"unexpected extracted files in Windows Vim staging tree: {sorted(vim_digests)}",
        )
        vim_exe = vim_root / vim_pin.executable
        vim_metadata: dict[str, object] = {
            "source": "vim-win32-installer",
            "archive_url": vim_pin.url,
            "archive_sha256": vim_pin.archive_sha256,
            "executable_sha256": vim_digests[vim_pin.executable],
            "verified_files_sha256": {rel: vim_digests[rel] for rel in sorted(vim_pin.required_sha256)},
        }
    else:
        _require(VIM_LINUX_BINARY.is_file(), f"missing pinned Linux Vim binary at {VIM_LINUX_BINARY}")
        _require(VIM_LINUX_UGANDA.is_file(), f"missing Vim license file at {VIM_LINUX_UGANDA}")
        _require(VIM_LINUX_COPYRIGHT.is_file(), f"missing Vim copyright file at {VIM_LINUX_COPYRIGHT}")
        uganda_sha = file_sha256(VIM_LINUX_UGANDA)
        copyright_sha = file_sha256(VIM_LINUX_COPYRIGHT)
        _require(
            uganda_sha == VIM_LINUX_UGANDA_SHA256,
            f"Linux Vim uganda.txt SHA-256 mismatch: {uganda_sha}",
        )
        _require(
            copyright_sha == VIM_LINUX_COPYRIGHT_SHA256,
            f"Linux Vim copyright SHA-256 mismatch: {copyright_sha}",
        )
        resolved_vim = VIM_LINUX_BINARY.resolve()
        exe_sha = file_sha256(resolved_vim)
        if key[1] == "aarch64":
            _require(
                exe_sha == VIM_LINUX_AARCH64_SHA256,
                f"Linux aarch64 Vim binary SHA-256 mismatch: {exe_sha}",
            )
        vim_exe = resolved_vim
        vim_metadata = {
            "source": "ubuntu-26.04-vim",
            "executable_path": str(resolved_vim),
            "executable_sha256": exe_sha,
            "uganda_sha256": uganda_sha,
            "copyright_sha256": copyright_sha,
        }

    done = subprocess.run(
        [str(vim_exe), "--version"],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=30,
        check=False,
    )
    _require(done.returncode == 0, "Vim --version failed")
    _check_vim_version(done.stdout, VIM_VERSION)
    return vim_exe, plugin_root, {
        "name": "vim-yegappan-lsp",
        "vim_version": VIM_VERSION,
        "vim_license": "Vim AND ISC AND MIT",
        "vim": vim_metadata,
        "plugin": {
            "repository": "https://github.com/yegappan/lsp",
            "commit": YEGAPPAN_LSP_COMMIT,
            "license": "MIT",
            "archive_url": YEGAPPAN_LSP_URL,
            "archive_sha256": YEGAPPAN_LSP_ARCHIVE_SHA256,
            "verified_files_sha256": {
                rel: plugin_digests[rel] for rel in sorted(YEGAPPAN_LSP_FILES_SHA256)
            },
            "extracted_file_count": len(plugin_digests),
        },
    }


def _discovery_expectations() -> dict[str, object]:
    detail = "public const Nat Square(const Nat value)"
    documentation = {"kind": "plaintext", "value": "Computes a square for caf\u00e9 \U0001f600."}
    return {
        "completion_square_call": {"isIncomplete": True, "items": [{
            "label": "Square", "kind": 3, "detail": detail, "documentation": documentation,
            "textEdit": {"range": {"start": {"line": 6, "character": 20},
                                   "end": {"line": 6, "character": 26}}, "newText": "Square"}}]},
        "signature_square_call": {"signatures": [{"label": detail,
            "parameters": [{"label": "const Nat value"}], "documentation": documentation}],
            "activeSignature": 0, "activeParameter": 0},
        "completion_start_value": {"isIncomplete": True, "items": [
            {"label": name, "kind": kind, "detail": label,
             "textEdit": {"range": {"start": {"line": 7, "character": 15},
                                    "end": {"line": 7, "character": 20}}, "newText": name}}
            for name, kind, label in (("Limit", 21, "const Nat Limit = 1000"),
                                      ("multiplier", 6, "const multiplier: Nat"),
                                      ("start", 21, "const Nat start"))]},
    }


def _recovery_completion_expectation() -> dict[str, object]:
    return {"isIncomplete": True, "items": [{"label": "amount", "kind": 6, "detail": "amount: Nat",
        "textEdit": {"range": {"start": {"line": 2, "character": 30},
                               "end": {"line": 2, "character": 35}}, "newText": "amount"}}]}


def expected_scenario_oracle(uri: str) -> dict[str, object]:
    """Compute the independent pure HoldFast oracle expectations for the 6-stage scenario."""
    snap1 = SourceSnapshot(uri, 1, INITIAL_SOURCE, 1)
    facts1 = validate_inspection(snap1, inspect_source(snap1.source))
    fmt1 = format_document(snap1.source)

    snap2 = SourceSnapshot(uri, 2, FORMATTED_SOURCE, 2)
    facts2 = validate_inspection(snap2, inspect_source(snap2.source))
    fmt2 = format_document(snap2.source)

    snap3 = SourceSnapshot(uri, 3, UNICODE_DOC_SOURCE, 3)
    facts3 = validate_inspection(snap3, inspect_source(snap3.source))

    snap4 = SourceSnapshot(uri, 4, TYPE_ERROR_SOURCE, 4)
    diag4_raw = diagnose(snap4.source)
    if diag4_raw is None or diag4_raw.get("kind") != "type":
        raise ValueError("oracle missing type error")
    diag4_pos = snap4.diagnostic_position(
        cast("int", diag4_raw["line"]),
        cast("int", diag4_raw["column"]),
    )

    snap5 = SourceSnapshot(uri, 5, UNSUPPORTED_ERROR_SOURCE, 5)
    diag5_raw = diagnose(snap5.source)
    if diag5_raw is None or diag5_raw.get("kind") != "unsupported":
        raise ValueError("oracle missing unsupported error")
    diag5_pos = snap5.diagnostic_position(
        cast("int", diag5_raw["line"]),
        cast("int", diag5_raw["column"]),
    )

    snap6 = SourceSnapshot(uri, 6, RECOVERED_SOURCE, 6)
    facts6 = validate_inspection(snap6, inspect_source(snap6.source))
    _require(diagnose(snap6.source) is None, "oracle recovery source failed")
    _require(translate(snap6.source).module == "Interop", "oracle module mismatch")

    return {
        "uri": uri,
        "capabilities": {
            "positionEncoding": "utf-16",
            "hoverProvider": True,
            "definitionProvider": True,
            "referencesProvider": True,
            "documentSymbolProvider": True,
            "inlayHintProvider": True,
            "completionProvider": {"resolveProvider": False},
            "signatureHelpProvider": {"triggerCharacters": ["(", ","], "retriggerCharacters": [","]},
            "documentFormattingProvider": True,
            "renameProvider": {"prepareProvider": True},
            "codeActionProvider": {"codeActionKinds": ["refactor.rewrite", "quickfix"]},
            "semanticTokensProvider": {
                "legend": {
                    "tokenTypes": list(SEMANTIC_TOKEN_TYPES),
                    "tokenModifiers": list(SEMANTIC_TOKEN_MODIFIERS),
                },
                "full": {"delta": True},
                "range": False,
            },
            "textDocumentSync": {
                "openClose": True,
                "change": 2,
                "save": {"includeText": False},
            },
        },
        "stage1": {
            **_discovery_expectations(),
            "hover_limit": project_inspection(snap1, facts1, "textDocument/hover", (2, 17), False),
            "hover_square_call": project_inspection(snap1, facts1, "textDocument/hover", (6, 20), False),
            "hover_multiplier": project_inspection(snap1, facts1, "textDocument/hover", (6, 27), False),
            "hover_scaled": project_inspection(snap1, facts1, "textDocument/hover", (7, 6), False),
            "hover_non_symbol": project_inspection(snap1, facts1, "textDocument/hover", (0, 3), False),
            "hover_half_open_end": project_inspection(snap1, facts1, "textDocument/hover", (6, 26), False),
            "definition_square_call": project_inspection(snap1, facts1, "textDocument/definition", (6, 20), False),
            "definition_branch_then": project_inspection(snap1, facts1, "textDocument/definition", (11, 11), False),
            "definition_branch_else": project_inspection(snap1, facts1, "textDocument/definition", (14, 11), False),
            "references_explicit_incl": project_inspection(snap1, facts1, "textDocument/references", (8, 10), True),
            "references_explicit_excl": project_inspection(snap1, facts1, "textDocument/references", (8, 10), False),
            "document_symbols": project_inspection(snap1, facts1, "textDocument/documentSymbol", None, False),
            "inlay_hints_full": project_inspection(
                snap1, facts1, "textDocument/inlayHint", None, False, ((0, 0), (17, 0))
            ),
            "inlay_hints_subrange": project_inspection(
                snap1, facts1, "textDocument/inlayHint", None, False, ((7, 0), (8, 0))
            ),
            "semantic_tokens_initial": project_inspection(
                snap1, facts1, "textDocument/semanticTokens/full", None, False
            ),
            "rename_prepared": {"range": {"start": {"line": 7, "character": 6},
                                           "end": {"line": 7, "character": 12}}, "placeholder": "scaled"},
            "rename_preview": {"documentChanges": [{"textDocument": {"uri": uri, "version": 1},
                "edits": [{"range": {"start": {"line": 7, "character": 6},
                                     "end": {"line": 7, "character": 12}}, "newText": "rescaled"},
                          {"range": {"start": {"line": 8, "character": 21},
                                     "end": {"line": 8, "character": 27}}, "newText": "rescaled"}]}]},
        },
        "stage2": {
            "formatting_edits_initial": formatting_edits(snap1, fmt1),
            "formatted_buffer_text": FORMATTED_SOURCE,
            "formatting_edits_idempotent": formatting_edits(snap2, fmt2),
            "semantic_tokens_formatted": project_inspection(
                snap2, facts2, "textDocument/semanticTokens/full", None, False
            ),
        },
        "stage3": {
            "hover_square_unicode_doc": project_inspection(snap3, facts3, "textDocument/hover", (6, 17), False),
        },
        "stage4": {
            "diagnostic": {
                "line": diag4_pos["line"],
                "character": diag4_pos["character"],
                "end_line": diag4_pos["line"],
                "end_character": diag4_pos["character"],
                "code": "type",
                "severity": 1,
                "source": "holdfast-pure-prototype",
                "message": str(diag4_raw["message"]),
            },
            "broken_hover": None,
            "broken_definition": None,
            "broken_references": [],
            "broken_document_symbols": [],
            "broken_inlay_hints": [],
            "broken_formatting": [],
            "broken_semantic_tokens": {"data": []},
        },
        "stage5": {
            "diagnostic": {
                "line": diag5_pos["line"],
                "character": diag5_pos["character"],
                "end_line": diag5_pos["line"],
                "end_character": diag5_pos["character"],
                "code": "unsupported",
                "severity": 1,
                "source": "holdfast-pure-prototype",
                "message": str(diag5_raw["message"]),
            },
        },
        "stage6": {
            "recovered_hover_square": project_inspection(snap6, facts6, "textDocument/hover", (11, 22), False),
            "recovered_definition_multiplier": project_inspection(
                snap6, facts6, "textDocument/definition", (11, 29), False
            ),
            "recovered_inlay_hints": project_inspection(
                snap6, facts6, "textDocument/inlayHint", None, False, ((0, 0), (25, 0))
            ),
            "recovered_semantic_tokens": project_inspection(
                snap6, facts6, "textDocument/semanticTokens/full", None, False
            ),
        },
    }


def _token_observation(key: str, value: object) -> object:
    if key == "rename_preview":
        result = _object(value)
        changes = _array(result.get("documentChanges"))
        _require(len(changes) == 1, "rename preview must edit exactly one document")
        document = _object(_object(changes[0]).get("textDocument"))
        version = document.get("version")
        _require(type(version) is int and -(2 ** 31) <= version < 2 ** 31,
                 "rename preview omits its document version")
        return {"documentChanges": [{**_object(changes[0]),
            "textDocument": {**document, "version": 1}}]}
    if "semantic_tokens" not in key or not isinstance(value, dict) or "resultId" not in value:
        return value
    identity = value["resultId"]
    _require(isinstance(identity, str) and len(identity) == 64
             and all(character in "0123456789abcdef" for character in identity),
             "semantic token resultId is malformed")
    return {field: item for field, item in value.items() if field != "resultId"}


def _token_integers(value: object) -> list[int]:
    items = _array(value)
    _require(len(items) <= 4096 * 5
             and all(type(item) is int and 0 <= item <= 0x7FFFFFFF for item in items),
             "token response contains invalid integers")
    return [cast("int", item) for item in items]


def _token_response_data(value: object, previous: list[int], *, delta: bool) -> list[int]:
    response = _object(value, "semantic token response")
    _token_observation("semantic_tokens", response)
    _require("resultId" in response, "delta-capable response has no resultId")
    field = "edits" if delta else "data"
    _require(set(response) == {"resultId", field}, f"expected token {field} response")
    data = previous.copy() if delta else _token_integers(response["data"])
    if delta:
        edits = _array(response["edits"])
        last_start = len(previous) + 1
        for raw_edit in reversed(edits):
            edit = _object(raw_edit)
            _require(set(edit) in ({"start", "deleteCount"}, {"start", "deleteCount", "data"}),
                     "invalid token edit fields")
            start, count = edit.get("start"), edit.get("deleteCount")
            _require(type(start) is int and type(count) is int, "non-integer token edit")
            start, count = cast("int", start), cast("int", count)
            _require(0 <= start <= start + count <= len(previous) and start + count < last_start,
                     "overlapping or out-of-bounds token edit")
            data[start:start + count] = _token_integers(edit.get("data", []))
            last_start = start
    _require(len(data) <= 4096 * 5 and len(data) % 5 == 0,
             "token response is not a bounded complete stream")
    return data


def _verify_delta_observation(value: object, base_data: list[int]) -> None:
    observation = _object(value, "delta observation")
    _require(set(observation) == {"base", "changed", "unchanged", "unknown", "invalidated"},
             "incomplete delta observation")
    base = _token_response_data(observation["base"], [], delta=False)
    _require(base == base_data, "delta base differs from recovered compiler facts")
    changed = _token_response_data(observation["changed"], base, delta=True)
    _require(changed == DELTA_TOKEN_DATA, "unsaved Unicode/CRLF delta reconstructed wrong tokens")
    unchanged = _token_response_data(observation["unchanged"], changed, delta=True)
    _require(unchanged == changed and _object(observation["unchanged"])["edits"] == [],
             "unchanged source did not return an empty delta")
    for key in ("unknown", "invalidated"):
        _require(_token_response_data(observation[key], [], delta=False) == DELTA_TOKEN_DATA,
                 f"{key} token base did not fall back to current full tokens")
    identities = [_object(item)["resultId"] for item in observation.values()]
    _require(len(set(identities)) == len(identities), "token response reused a published resultId")


def wire_messages(wire: dict[str, object]) -> Iterator[tuple[str, dict[str, object], int | str | None]]:
    """Check the recorded session and pair each client request with exactly one reply."""
    _require(type(wire.get("exit_code")) is int and wire["exit_code"] == 0, "unclean editor exit")
    seen: set[int | str] = set()
    pending: set[int | str] = set()
    for index, raw in enumerate(_array(wire.get("frames"))):
        frame = _object(raw)
        message = _object(frame.get("message"))
        _require(type(frame.get("index")) is int and frame["index"] == index and message.get("jsonrpc") == "2.0",
                 f"invalid wire frame at {index}")
        direction = frame.get("direction")
        if not isinstance(direction, str) or direction not in ("client_to_server", "server_to_client"):
            raise ValueError(f"invalid wire direction at {index}")
        identity: int | str | None = None
        if "id" in message:
            raw_id = message["id"]
            if not isinstance(raw_id, (int, str)) or isinstance(raw_id, bool):
                raise ValueError(f"invalid wire id at {index}")
            identity = raw_id
        if direction == "client_to_server":
            _require(isinstance(message.get("method"), str) and bool(message["method"]), "missing client method")
            if identity is not None:
                _require(identity not in seen, f"duplicate client request id {identity!r}")
                seen.add(identity)
                pending.add(identity)
        elif "method" not in message:
            if identity is None or identity not in pending:
                raise ValueError(f"duplicate or uncorrelated server response id {identity!r}")
            pending.remove(identity)
        yield direction, message, identity
    _require(not pending, "unanswered client request")


def _wire_source_edit(text: str, change: dict[str, object]) -> str:
    replacement = change.get("text")
    _require(isinstance(replacement, str), "wire edit has no source text")
    if "range" not in change:
        return cast("str", replacement)
    span = _object(change["range"])
    breaks = list(re.finditer(r"\r\n|\r|\n", text))
    offsets: list[int] = []
    for name in ("start", "end"):
        position = _object(span.get(name))
        line, character = position.get("line"), position.get("character")
        _require(type(line) is int and type(character) is int, "wire edit has invalid coordinates")
        line, character = cast("int", line), cast("int", character)
        _require(0 <= line <= len(breaks) and character >= 0, "wire edit lies outside source")
        start = 0 if line == 0 else breaks[line - 1].end()
        end = len(text) if line == len(breaks) else breaks[line].start()
        encoded = text[start:end].encode("utf-16-le")
        _require(2 * character <= len(encoded), "wire edit exceeds its UTF-16 line")
        prefix = encoded[:2 * character].decode("utf-16-le")
        offsets.append(start + len(prefix))
    _require(offsets[0] <= offsets[1], "wire edit has reversed coordinates")
    return text[:offsets[0]] + cast("str", replacement) + text[offsets[1]:]


def verify_client_observation(observation: dict[str, object], oracle: dict[str, object], *,
                              require_token_deltas: bool = False,
                              require_recovery_completion: bool = False) -> None:
    """Verify a client's recorded scenario observations against the independent oracle."""
    label = str(observation.get("client", "unknown"))
    _require(observation.get("offset_encoding") == "utf-16", f"{label}: offset_encoding is not utf-16")
    versioned_rename = observation.get("versioned_rename", True)
    _require(type(versioned_rename) is bool, "client rename capability observation is malformed")
    expected_caps = dict(_object(oracle["capabilities"]))
    if not versioned_rename:
        expected_caps.pop("renameProvider")
        expected_caps.pop("codeActionProvider")
    _require(
        observation.get("server_capabilities") == expected_caps,
        f"{label}: negotiated server_capabilities differ from oracle",
    )
    stage1 = _object(observation.get("stage1"), f"{label}.stage1")
    oracle1 = _object(oracle["stage1"])
    _require(stage1.get("diagnostics") == [], f"{label}: stage1 initial diagnostics not empty")
    for key, expected in oracle1.items():
        if key in {"rename_prepared", "rename_preview"} and not versioned_rename:
            _require(stage1.get(key) == {"code": -32803,
                "message": "Rename requires versioned documentChanges support"},
                f"{label}: unversioned client returned an unexpected rename reply: {stage1.get(key)!r}")
            continue
        _require(_token_observation(key, stage1.get(key)) == expected, f"{label}: stage1.{key} mismatch")
    if "goto_definition_cursor_1based" in stage1:
        _require(
            stage1["goto_definition_cursor_1based"] == [5, 18],
            f"{label}: :LspGotoDefinition landed at wrong 1-based cursor {stage1['goto_definition_cursor_1based']!r}",
        )

    stage2 = _object(observation.get("stage2"), f"{label}.stage2")
    oracle2 = _object(oracle["stage2"])
    _require(stage2.get("diagnostics") == [], f"{label}: stage2 formatted diagnostics not empty")
    for key, expected in oracle2.items():
        _require(_token_observation(key, stage2.get(key)) == expected, f"{label}: stage2.{key} mismatch")

    stage3 = _object(observation.get("stage3"), f"{label}.stage3")
    oracle3 = _object(oracle["stage3"])
    _require(stage3.get("diagnostics") == [], f"{label}: stage3 Unicode doc diagnostics not empty")
    _require(
        stage3.get("hover_square_unicode_doc") == oracle3["hover_square_unicode_doc"],
        f"{label}: stage3.hover_square_unicode_doc mismatch",
    )

    stage4 = _object(observation.get("stage4"), f"{label}.stage4")
    oracle4 = _object(oracle["stage4"])
    _require(
        stage4.get("diagnostics") == [oracle4["diagnostic"]],
        f"{label}: stage4 type diagnostic mismatch: {stage4.get('diagnostics')!r}",
    )
    for key in (
        "broken_hover",
        "broken_definition",
        "broken_references",
        "broken_document_symbols",
        "broken_inlay_hints",
        "broken_formatting",
        "broken_semantic_tokens",
    ):
        _require(_token_observation(key, stage4.get(key)) == oracle4[key],
                 f"{label}: stage4.{key} exposed stale facts")

    stage5 = _object(observation.get("stage5"), f"{label}.stage5")
    oracle5 = _object(oracle["stage5"])
    _require(
        stage5.get("diagnostics") == [oracle5["diagnostic"]],
        f"{label}: stage5 unsupported diagnostic mismatch: {stage5.get('diagnostics')!r}",
    )

    stage6 = _object(observation.get("stage6"), f"{label}.stage6")
    oracle6 = _object(oracle["stage6"])
    _require(stage6.get("diagnostics") == [], f"{label}: stage6 recovery diagnostics not empty")
    for key, expected in oracle6.items():
        _require(_token_observation(key, stage6.get(key)) == expected, f"{label}: stage6.{key} mismatch")
    if require_token_deltas:
        recovered = _object(oracle6["recovered_semantic_tokens"])
        _verify_delta_observation(observation.get("delta"), cast("list[int]", recovered["data"]))
    if require_recovery_completion:
        _require(observation.get("recovery_completion") == _recovery_completion_expectation(),
                 f"{label}: incomplete-source completion differs from the independent expectation")


def verify_wire_transcript(
    transcript_payload: dict[str, object],
    *,
    require_ranged_change: bool,
    require_token_deltas: bool = False,
    delta_observation: object = None,
    require_local_rename: bool = False,
    rename_observation: object = None,
    discovery_observation: object = None,
    recovery_observation: object = None,
) -> dict[str, object]:
    """Verify a server-recorded bidirectional JSON-RPC wire transcript."""
    frame_count = 0
    client_methods: list[str] = []
    server_methods: list[str] = []
    request_by_id: dict[object, str] = {}
    ranged_change_count = 0
    same_line_unicode_ranged_change = False
    published_codes: list[list[str]] = []
    token_requests: dict[object, dict[str, object]] = {}
    token_request_sources: dict[object, str | None] = {}
    token_streams: dict[str, tuple[object, list[int]]] = {}
    latest_token_ids: dict[str, str] = {}
    delta_responses = 0
    full_fallbacks = 0
    empty_deltas = 0
    crlf_delta_edit = False
    delta_negotiated = False
    sources: dict[str, str] = {}
    versions: dict[str, int] = {}
    rename_requests: dict[object, dict[str, object]] = {}
    rename_sources: dict[object, tuple[str, int]] = {}
    rename_responses: dict[str, object] = {}
    discovery_requests: dict[object, tuple[str, object, str | None]] = {}
    discovery_responses: dict[str, object] = {}
    recovery_requests: dict[object, tuple[object, str | None, bool]] = {}
    recovery_responses: list[object] = []
    recovery_diagnostics: set[str] = set()
    versioned_rename = False
    observed = {} if delta_observation is None else _object(delta_observation)
    if observed:
        _require(set(observed) == {"base", "changed", "unchanged", "unknown", "invalidated"},
                 "wire join has an incomplete delta observation")
    observed_on_wire: set[str] = set()

    for direction, message, req_id in wire_messages(transcript_payload):
        frame_count += 1
        if direction == "client_to_server":
            method = str(message["method"])
            client_methods.append(method)
            if req_id is not None:
                request_by_id[req_id] = method
                if discovery_observation is not None and method in {"textDocument/completion", "textDocument/signatureHelp"}:
                    params = _object(message.get("params"))
                    uri = str(_object(params.get("textDocument")).get("uri"))
                    if recovery_observation is not None and sources.get(uri) == RECOVERY_COMPLETION_SOURCE:
                        _require(method == "textDocument/completion", "recovery probe requested unsupported signature help")
                        recovery_requests[req_id] = (params.get("position"), sources.get(uri), uri in recovery_diagnostics)
                    else:
                        discovery_requests[req_id] = (method, params.get("position"), sources.get(uri))
                if method.startswith("textDocument/semanticTokens/full"):
                    token_requests[req_id] = _object(message.get("params"))
                    uri = str(_object(token_requests[req_id].get("textDocument")).get("uri"))
                    token_request_sources[req_id] = sources.get(uri)
                if require_local_rename and method in {"textDocument/prepareRename", "textDocument/rename"}:
                    params = _object(message.get("params"))
                    uri = str(_object(params.get("textDocument")).get("uri"))
                    _require(uri in sources and uri in versions, "rename request has no current open source")
                    rename_requests[req_id] = params
                    rename_sources[req_id] = (sources[uri], versions[uri])
            if method == "initialize":
                caps = _object(_object(message.get("params")).get("capabilities"))
                document = _object(caps.get("textDocument", {}))
                semantic = _object(document.get("semanticTokens", {}))
                full = _object(semantic.get("requests", {})).get("full")
                delta_negotiated = isinstance(full, dict) and full.get("delta") is True
                workspace = _object(caps.get("workspace", {}))
                versioned_rename = _object(workspace.get("workspaceEdit", {})).get("documentChanges") is True
            if method == "textDocument/didOpen":
                document = _object(_object(message.get("params")).get("textDocument"))
                sources[str(document.get("uri"))] = str(document.get("text"))
                versions[str(document.get("uri"))] = cast("int", document.get("version"))
            if method in {"workspace/didChangeConfiguration", "workspace/didChangeWatchedFiles"}:
                latest_token_ids.clear()
            if method in {"textDocument/didSave", "textDocument/didClose"}:
                document = _object(_object(message.get("params")).get("textDocument"))
                latest_token_ids.pop(str(document.get("uri")), None)
            if method == "textDocument/didChange":
                params = _object(message.get("params"))
                changes = _array(params.get("contentChanges"))
                uri = str(_object(params.get("textDocument")).get("uri"))
                recovery_diagnostics.discard(uri)
                versions[uri] = cast("int", _object(params.get("textDocument")).get("version"))
                for raw_change in changes:
                    change = _object(raw_change)
                    if require_token_deltas or require_local_rename or recovery_observation is not None:
                        _require(uri in sources, "wire edit has no open source")
                        sources[uri] = _wire_source_edit(sources[uri], change)
                        crlf_delta_edit |= sources[uri] == DELTA_SOURCE
                    if "range" in change:
                        ranged_change_count += 1
                        span = _object(change["range"])
                        start = _object(span.get("start"))
                        if start.get("line") == 5:
                            same_line_unicode_ranged_change = True
        elif direction == "server_to_client":
            if "method" in message:
                method = str(message["method"])
                server_methods.append(method)
                if method == "textDocument/publishDiagnostics":
                    params = _object(message.get("params"))
                    diags = _array(params.get("diagnostics"))
                    codes: list[str] = []
                    for raw_diag in diags:
                        diag = _object(raw_diag)
                        data = _object(diag.get("data"))
                        _require(
                            data.get("unqualified") is True
                            and isinstance(data.get("snapshot"), str)
                            and isinstance(data.get("generation"), int),
                            "published diagnostic missing unqualified snapshot provenance",
                        )
                        codes.append(str(diag.get("code", "")))
                    published_codes.append(codes)
                    uri = str(params.get("uri"))
                    if sources.get(uri) == RECOVERY_COMPLETION_SOURCE and codes == ["name"]:
                        recovery_diagnostics.add(uri)
                    else:
                        recovery_diagnostics.discard(uri)
            else:
                if req_id in rename_requests and not versioned_rename:
                    _require(message.get("error") == {"code": -32803,
                        "message": "Rename requires versioned documentChanges support"},
                        "unversioned client did not receive the required rename refusal")
                    key = "rename_prepared" if request_by_id[req_id].endswith("prepareRename") else "rename_preview"
                    rename_responses[key] = message["error"]
                    continue
                _require("error" not in message, f"unexpected error reply on wire: {message!r}")
                if req_id in recovery_requests:
                    position, source, original_diagnostic = recovery_requests[req_id]
                    _require(position == {"line": 2, "character": 32}
                             and source == RECOVERY_COMPLETION_SOURCE and original_diagnostic,
                             "wire recovery probe used a different source or cursor")
                    _require(message.get("result") == _recovery_completion_expectation(),
                             "wire recovery completion differs from the independent expectation")
                    recovery_responses.append(message["result"])
                if req_id in discovery_requests:
                    method, position, source = discovery_requests[req_id]
                    key = next((name for name, operation, line, column in (
                        ("completion_square_call", "textDocument/completion", 6, 22),
                        ("completion_start_value", "textDocument/completion", 7, 15),
                        ("signature_square_call", "textDocument/signatureHelp", 6, 27))
                        if method == operation and position == {"line": line, "character": column}), None)
                    _require(source == INITIAL_SOURCE and key is not None,
                             "discovery probe used an unexpected source or position")
                    key = cast("str", key)
                    _require(message.get("result") == _discovery_expectations()[key],
                             "wire discovery differs from the independent expected result")
                    discovery_responses[key] = message["result"]
                if req_id in rename_requests:
                    params = rename_requests[req_id]
                    uri = str(_object(params.get("textDocument")).get("uri"))
                    source, version = rename_sources[req_id]
                    _require(source == INITIAL_SOURCE and params.get("position") == {"line": 7, "character": 7},
                             "rename probe used an unexpected source or selected symbol")
                    response = _object(message.get("result"))
                    if request_by_id[req_id] == "textDocument/prepareRename":
                        _require(response == {"range": {"start": {"line": 7, "character": 6},
                            "end": {"line": 7, "character": 12}}, "placeholder": "scaled"},
                                 "wire prepareRename differs from the expected local identifier")
                        rename_responses["rename_prepared"] = response
                    else:
                        _require(params.get("newName") == "rescaled", "wire rename used an unexpected new name")
                        changes = _array(response.get("documentChanges"))
                        _require(len(changes) == 1, "wire rename edited an unexpected document set")
                        change = _object(changes[0])
                        document = _object(change.get("textDocument"))
                        _require(type(document.get("version")) is int
                                 and document == {"uri": uri, "version": version},
                                 "wire rename edit used a stale source version")
                        renamed = source
                        for raw_edit in reversed(_array(change.get("edits"))):
                            edit = _object(raw_edit)
                            renamed = _wire_source_edit(renamed, {"range": edit.get("range"),
                                                                 "text": edit.get("newText")})
                        _require(renamed == INITIAL_SOURCE.replace("scaled", "rescaled"),
                                 "wire rename preview changed unrelated bytes or missed a reference")
                        rename_responses["rename_preview"] = response
                if req_id in token_requests and require_token_deltas:
                    params = token_requests[req_id]
                    response = _object(message.get("result"))
                    uri = _object(params.get("textDocument")).get("uri")
                    delta = "edits" in response
                    delta_request = request_by_id[req_id].endswith("/delta")
                    if delta_request:
                        valid_base = latest_token_ids.get(str(uri)) == params.get("previousResultId")
                        _require(delta == valid_base,
                                 "wire token response violates current-base or invalidation semantics")
                    else:
                        _require(not delta, "wire full-token request returned edits")
                    previous: list[int] = []
                    if delta:
                        prior = token_streams.get(str(params.get("previousResultId")))
                        _require(prior is not None and prior[0] == uri,
                                 "wire delta references an unknown or foreign stream")
                        previous = cast("tuple[object, list[int]]", prior)[1]
                    data = _token_response_data(response, previous, delta=delta)
                    identity = str(response["resultId"])
                    _require(identity not in token_streams, "wire response reused a token resultId")
                    if token_request_sources[req_id] == DELTA_SOURCE:
                        _require(data == DELTA_TOKEN_DATA, "wire delta reconstructed wrong current tokens")
                    for key, raw_observed in observed.items():
                        expected = _object(raw_observed)
                        if expected.get("resultId") != identity:
                            continue
                        _require(response == expected, "observed token response differs from wire evidence")
                        expected_source = RECOVERED_SOURCE if key == "base" else DELTA_SOURCE
                        _require(token_request_sources[req_id] == expected_source,
                                 "observed token response was bound to the wrong source")
                        if key == "base":
                            expected_previous = None
                        elif key == "unknown":
                            expected_previous = "unknown-client-base"
                        else:
                            prior_key = {"changed": "base", "unchanged": "changed",
                                         "invalidated": "unknown"}[key]
                            expected_previous = _object(observed[prior_key])["resultId"]
                        _require(params.get("previousResultId") == expected_previous
                                 and delta_request == (key != "base"),
                                 "observed token response was bound to the wrong request/base")
                        observed_on_wire.add(key)
                    token_streams[str(response["resultId"])] = (uri, data)
                    latest_token_ids[str(uri)] = str(response["resultId"])
                    if delta_request:
                        delta_responses += int(delta)
                        full_fallbacks += int(not delta)
                        empty_deltas += int(delta and response["edits"] == [])
    _require(frame_count >= 40, f"wire transcript has too few frames: {frame_count}")
    _require(
        client_methods[0] == "initialize" and client_methods[1] == "initialized",
        f"session did not begin with initialize -> initialized: {client_methods[:3]!r}",
    )
    _require(
        client_methods[-2:] == ["shutdown", "exit"],
        f"session did not end with shutdown -> exit: {client_methods[-3:]!r}",
    )
    required_methods = {
        "initialize",
        "initialized",
        "textDocument/didOpen",
        "textDocument/didChange",
        "textDocument/didClose",
        "textDocument/hover",
        "textDocument/definition",
        "textDocument/references",
        "textDocument/documentSymbol",
        "textDocument/inlayHint",
        "textDocument/formatting",
        "textDocument/semanticTokens/full",
        "workspace/didChangeConfiguration",
        "workspace/didChangeWatchedFiles",
        "$/cancelRequest",
        "shutdown",
        "exit",
    }
    missing = required_methods - set(client_methods)
    _require(not missing, f"wire transcript missing required client methods: {sorted(missing)}")
    _require(
        ["type"] in published_codes and ["unsupported"] in published_codes and published_codes[-1] == [],
        f"wire transcript missing expected diagnostic lifecycle: {published_codes!r}",
    )
    if require_ranged_change:
        _require(ranged_change_count > 0, "incremental client session sent no ranged didChange edits")
        _require(
            same_line_unicode_ranged_change,
            "incremental client session did not send a ranged edit after 😀 on line 5",
        )
    if require_token_deltas:
        _require(delta_negotiated and crlf_delta_edit,
                 f"wire session omitted delta negotiation ({delta_negotiated}) "
                 f"or unsaved Unicode/CRLF edit ({crlf_delta_edit})")
        _require(delta_responses >= 2 and full_fallbacks >= 2 and empty_deltas >= 1,
                 "wire session omitted changed/unchanged deltas or full fallbacks")
        _require(observed_on_wire == set(observed), "observed token responses are absent from wire evidence")
    if require_local_rename:
        _require(set(rename_responses) == {"rename_prepared", "rename_preview"},
                 "wire session omitted local rename preparation or preview")
        if rename_observation is not None:
            observation = _object(rename_observation)
            _require(all(observation.get(key) == value for key, value in rename_responses.items()),
                     "observed rename responses differ from wire evidence")
    if discovery_observation is not None:
        observation = _object(discovery_observation)
        _require(set(discovery_responses) == set(_discovery_expectations()),
                 "wire session omitted callable/value completion or signature help")
        _require(all(observation.get(key) == value for key, value in discovery_responses.items()),
                 "observed discovery differs from wire evidence")
    if recovery_observation is not None:
        _require(recovery_responses == [recovery_observation] and ["name"] in published_codes,
                 "wire session omitted or changed incomplete-source completion or its original diagnostic")
    return {
        "frame_count": frame_count,
        "client_frame_count": len(client_methods),
        "server_frame_count": frame_count - len(client_methods),
        "request_count": len(request_by_id),
        "ranged_did_change_count": ranged_change_count,
        "same_line_unicode_ranged_change": same_line_unicode_ranged_change,
        "diagnostic_publications": len(published_codes),
        "semantic_delta_responses": delta_responses,
        "semantic_full_fallbacks": full_fallbacks,
        "semantic_empty_deltas": empty_deltas,
        "unsaved_unicode_crlf_delta_edit": crlf_delta_edit,
        "local_rename_responses": len(rename_responses),
        "callable_discovery_responses": len(discovery_responses) - int("completion_start_value" in discovery_responses),
        "value_completion_responses": int("completion_start_value" in discovery_responses),
        "recovery_completion_responses": len(recovery_responses),
        "versioned_local_rename": versioned_rename,
    }


def _verify_editor_session_artifacts(
    target_file: Path,
    client_out_file: Path,
    transcript_file: Path,
    *,
    label: str,
    require_ranged_change: bool,
) -> dict[str, object]:
    _require(target_file.read_text(encoding="utf-8") == DISK_SENTINEL,
             f"{label} session modified or replaced the on-disk sentinel file")
    observation_raw = client_out_file.read_bytes()
    transcript_raw = transcript_file.read_bytes()
    observation = _object(json.loads(observation_raw), f"{label} observation")
    transcript = _object(json.loads(transcript_raw), f"{label} transcript")
    oracle = expected_scenario_oracle(str(observation.get("uri", "")))
    verify_client_observation(observation, oracle, require_token_deltas=True, require_recovery_completion=True)
    summary = verify_wire_transcript(transcript, require_ranged_change=require_ranged_change,
                                     require_token_deltas=True, delta_observation=observation["delta"],
                                     require_local_rename=True, rename_observation=observation["stage1"],
                                     discovery_observation=observation["stage1"],
                                     recovery_observation=observation["recovery_completion"])
    return {
        "observation_sha256": sha256_bytes(observation_raw), "transcript_sha256": sha256_bytes(transcript_raw),
        "observation_json": observation_raw.decode("utf-8"), "transcript_json": transcript_raw.decode("utf-8"),
        "summary": summary,
    }


def _run_editor_session(executable: Path, run_py: Path, session_dir: Path, *,
                        plugin_root: Path | None = None, incremental: bool = True) -> dict[str, object]:
    if plugin_root is None:
        workspace = session_dir / "workspace"
        script_file = session_dir / "neovim_client.lua"
        script = NEOVIM_SCRIPT
        stem, label = "neovim", "Neovim"
        arguments = ["--headless", "-u", "NONE", "-i", "NONE", "-n", "-l", str(script_file)]
        editor_env: dict[str, str] = {}
        metadata = {"client": "neovim", "version": NEOVIM_VERSION}
    else:
        mode = "incremental" if incremental else "full"
        workspace = session_dir / f"workspace-{mode}"
        script_file = session_dir / f"vim_client_{mode}.vim"
        script = VIM_SCRIPT
        stem, label = f"vim-{mode}", f"Vim ({mode})"
        arguments = ["-u", "NONE", "-U", "NONE", "-i", "NONE", "--noplugin", "-N", "--not-a-term",
                     "--cmd", "set nomore | set debug=beep | set encoding=utf-8 | set noswapfile",
                     "-S", str(script_file), "-c", "qall!"]
        editor_env = {"HOLDFAST_YEGAPPAN_LSP_ROOT": plugin_root.as_posix(),
                      "HOLDFAST_VIM_INCREMENTAL": "1" if incremental else "0"}
        metadata = {"client": "vim-yegappan-lsp", "version": VIM_VERSION,
                    "plugin_commit": YEGAPPAN_LSP_COMMIT, "sync_mode": mode}

    workspace.mkdir(parents=True, exist_ok=True)
    target_file = workspace / "interop.hf"
    target_file.write_text(DISK_SENTINEL, encoding="utf-8", newline="")
    script_file.write_text(script, encoding="utf-8", newline="")
    transcript_file = session_dir / f"{stem}-transcript.json"
    client_out_file = session_dir / f"{stem}-observation.json"
    path_text = str if plugin_root is None else Path.as_posix
    env = {
        **os.environ, **editor_env,
        "HOLDFAST_TARGET_FILE": path_text(target_file), "HOLDFAST_RUN_PY": path_text(run_py),
        "HOLDFAST_PYTHON_EXE": path_text(Path(sys.executable)),
        "HOLDFAST_TRANSCRIPT_FILE": path_text(transcript_file), "HOLDFAST_CLIENT_OUT": path_text(client_out_file),
    }
    started = time.monotonic()
    done = subprocess.run([str(executable), *arguments], cwd=workspace, env=env, capture_output=True,
                          encoding="utf-8", errors="replace", timeout=TIMEOUT_SECONDS, check=False)
    elapsed = round(time.monotonic() - started, 4)
    if done.returncode or (plugin_root is not None and not client_out_file.is_file()):
        err_file = Path(f"{client_out_file}.err")
        detail = err_file.read_text(encoding="utf-8").strip() if plugin_root is not None and err_file.is_file() else ""
        raise ValueError(f"{label} session exited {done.returncode}: {detail or done.stderr.strip() or done.stdout.strip()}")
    evidence = _verify_editor_session_artifacts(target_file, client_out_file, transcript_file,
                                                label=label, require_ranged_change=incremental)
    return {**metadata, "seconds": elapsed, **evidence}


def _default_cache_root() -> Path:
    return Path(tempfile.gettempdir()) / "holdfast-lsp-clients-v1"


def qualify_clients(*, cache_root: Path | None = None) -> dict[str, object]:
    """Authenticate and run the pinned Neovim and Vim LSP clients against holdfast-lsp."""
    root = Path(__file__).resolve().parents[2]
    run_py = root / "tools" / "run.py"
    effective_cache = _default_cache_root() if cache_root is None else cache_root
    effective_cache.mkdir(parents=True, exist_ok=True)
    downloads_dir = effective_cache / "downloads"

    with (FileLock(effective_cache / "clients.lock", timeout=TIMEOUT_SECONDS),
          tempfile.TemporaryDirectory(prefix="run-", dir=effective_cache, ignore_cleanup_errors=True) as temporary):
        stage_dir = Path(temporary)
        nvim_exe, nvim_meta = _stage_neovim(downloads_dir, stage_dir)
        vim_exe, plugin_root, vim_meta = _stage_vim_and_plugin(downloads_dir, stage_dir)
        sessions = {"neovim": _run_editor_session(nvim_exe, run_py, stage_dir / "neovim-session")}
        for mode, incremental in (("full", False), ("incremental", True)):
            sessions[f"vim_{mode}_sync"] = _run_editor_session(
                vim_exe, run_py, stage_dir / "vim-session", plugin_root=plugin_root, incremental=incremental)
        system, arch = _platform_key()
        return {
            "schema": 2, "scope": "holdfast-lsp-two-client-interoperability", "status": "passed",
            "platform": {"os": system, "arch": arch}, "clients": {"neovim": nvim_meta, "vim": vim_meta},
            "sessions": sessions,
        }
