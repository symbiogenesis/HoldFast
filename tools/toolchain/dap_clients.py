# SPDX-License-Identifier: Apache-2.0
"""Run the packet debugger through pinned Neovim and Emacs DAP clients."""

import json
import os
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

from toolchain import dwarf_debug, lsp_clients, lsp_rename_clients
from toolchain.hashing import file_sha256

NEOVIM_REVISION = "b8abfc6baba5d9a561ca5d1a82aa790bc8175e6a"
DAPE_REVISION = "1d45904b40bfdbdbe0e29546a13d7859a478f710"
SPEC_REVISION = "33b31f1f5243fc56bb531af1846974c383fe6877"
NEOVIM_PLUGIN = lsp_clients.ArchivePin(
    url=f"https://codeload.github.com/mfussenegger/nvim-dap/tar.gz/{NEOVIM_REVISION}",
    filename=f"nvim-dap-{NEOVIM_REVISION}.tar.gz",
    archive_sha256="d1fa52b24d9309f6c3e74634e079df6c011df7c78f96294b3d4799206cd17b0f",
    prefix=f"nvim-dap-{NEOVIM_REVISION}",
    executable="",
    required_sha256={
        "LICENSE.txt": "ca372a7d92560b1fa9f6d832b440e8bcd62d9adfa8870c98287deab66d98310e",
        "lua/dap.lua": "2e0b56fd9abc2879a44fc2ea4a91fec1f20b7f94efb1a4dcb23e71b963d66993",
    },
)
EMACS_PLUGIN = lsp_clients.ArchivePin(
    url=f"https://codeload.github.com/svaante/dape/tar.gz/{DAPE_REVISION}",
    filename=f"dape-{DAPE_REVISION}.tar.gz",
    archive_sha256="59290533f4e54813f3995dbe88f64ef20c191793104db556ae8e519fd9b82e97",
    prefix=f"dape-{DAPE_REVISION}",
    executable="",
    required_sha256={
        "LICENSE": "c53a65c2fd561c87eaabf1072ef5dcab8653042bc15308465f52413585eb6271",
        "dape.el": "d7443ab4c144698ee0bb297468b72058750beb25c6b97ef7a613ed4efc8a1a46",
    },
)
PROTOCOL = lsp_clients.ArchivePin(
    url=f"https://codeload.github.com/microsoft/debug-adapter-protocol/tar.gz/{SPEC_REVISION}",
    filename=f"dap-spec-{SPEC_REVISION}.tar.gz",
    archive_sha256="c605486a1942f7377915ec847abb84fbfe83282474b0ecdc844b5334c0fc107f",
    prefix=f"debug-adapter-protocol-{SPEC_REVISION}",
    executable="",
    required_sha256={
        "debugAdapterProtocol.json": "5dc16664b5cd7a08a769c14dc19be900dc4c3e7d227cd922583780d25480877a",
        "specification.md": "eb748cbaf83a3157f7d7b0fc34925ddf483647f79b9d91075b804f4f1cdf2e92",
        "License.txt": "e55d617bc6a67d3d224ace6bc227f19067597ad7e2da809c340fd5b404565b52",
        "License-code.txt": "646f8936b8ddcd14e13e578ff6857e368780b0d1a4f6066bee89211923a373e2",
    },
)
EMACS_PINS = {
    path: digest for path, digest in lsp_rename_clients.EMACS_PINS.items()
    if path != lsp_rename_clients.EGLOT
}
JSONRPC = Path("/usr/share/emacs/30.2/lisp/jsonrpc.elc")
EMACS_PINS[JSONRPC] = "4a5cc7f4b173cf0719c0e9db690fa4a55b02bf6d91216033c33fdcd47650bc71"


def _stage(pin: lsp_clients.ArchivePin, cache: Path, destination: Path,
           *extra_paths: str) -> dict[str, object]:
    archive = lsp_clients._download_bytes(pin.url, pin.archive_sha256, cache, pin.filename)
    files = lsp_clients.extract_verified_archive(archive, pin, destination, allow_predicate=extra_paths)
    return {"revision": pin.prefix.rsplit("-", 1)[1], "archive_sha256": pin.archive_sha256, "files": files}


def _run_session(root: Path, directory: Path, editor: list[str], plugin: Path,
                 simulator: Path, profile: Path) -> dict[str, object]:
    bundle = dwarf_debug.emit_packet_debug_bundle("pass", directory)
    query_line = 102
    lines = bundle.source.splitlines()
    if lines[query_line - 1].strip() != "cgetlen t0, c13":
        raise ValueError("the passing packet control changed at the frozen length-query site")
    comment, = [line for line, value in enumerate(lines, 1) if "# Narrow PayloadView capability" in value]
    report = directory / "observations.json"
    config = directory / "case.json"
    config.write_text(json.dumps({
        "command": [sys.executable, str(root / "tools/run.py"), "holdfast-parser", "dap"],
        "plugin": str(plugin),
        "launch": {
            "simulator": str(simulator), "profile": str(profile), "program": str(bundle.executable_path),
            "sidecar": str(bundle.sidecar_path), "manifest": str(bundle.manifest_path),
            "source": str(bundle.source_path),
        },
        "breakpoint": query_line, "comment": comment, "observations": str(report),
    }), encoding="utf-8")
    completed = subprocess.run(
        editor, cwd=directory, capture_output=True, timeout=100, check=False,
        env={**os.environ, "HOLDFAST_DAP_CASE": str(config), "XDG_STATE_HOME": str(directory / "state")},
    )
    if completed.returncode or not report.is_file():
        raise ValueError(f"DAP editor session failed ({Path(editor[0]).name}): "
                         f"{(completed.stdout + completed.stderr)[-6000:].decode(errors='replace')}")
    actual = json.loads(report.read_bytes())
    expected = {
        "breakpoints": {str(query_line): True, str(comment): False},
        "stops": ["entry", "breakpoint", "step", "step", "step"], "thread": "hart-0",
        "stack": ["main", "_start"], "pc": "0x80000164", "caller": "_start",
        "erased": "<erased / optimized away>", "tag": "1",
        "before_length": "unavailable", "after_length": "4", "base": "unavailable",
        "exit_code": 0,
    }
    for field, value in expected.items():
        if actual.get(field) != value:
            raise ValueError(f"DAP editor observation {field!r} is {actual.get(field)!r}, expected {value!r}")
    return {
        "observations": actual,
        "inputs": {
            "source_sha256": bundle.source_sha256, "image_sha256": bundle.executable_sha256,
            "sidecar_sha256": bundle.sidecar_sha256, "manifest_sha256": file_sha256(bundle.manifest_path),
            "script_sha256": file_sha256(Path(editor[-1])),
        },
    }


def qualify(root: Path, simulator: Path, profile: Path) -> dict[str, object]:
    """Check source breakpoints, stepping, scopes and read-only refusals in both editors."""
    if sys.platform != "linux" or platform.machine() != "aarch64":
        raise ValueError("the pinned Emacs DAP client requires Ubuntu 26.04 ARM64")
    for path, digest in EMACS_PINS.items():
        if file_sha256(path) != digest:
            raise ValueError(f"unexpected Emacs qualification file: {path}")
    simulator, profile = simulator.resolve(strict=True), profile.resolve(strict=True)
    toolchain = Path(__file__).parent
    cache = lsp_clients._default_cache_root() / "downloads"
    with tempfile.TemporaryDirectory(prefix="holdfast-dap-clients-") as temporary:
        stage = Path(temporary)
        neovim, neovim_id = lsp_clients._stage_neovim(cache, stage)
        nvim_dir, dape_dir = stage / "nvim-dap", stage / "dape"
        nvim_dap = _stage(NEOVIM_PLUGIN, cache, nvim_dir, "lua/")
        dape = _stage(EMACS_PLUGIN, cache, dape_dir)
        protocol = _stage(PROTOCOL, cache, stage / "protocol")
        nvim_result = _run_session(
            root, stage / "Neovim packet", [str(neovim), "--headless", "-u", "NONE", "-i", "NONE", "-n",
                                           "-l", str(toolchain / "dap_neovim.lua")],
            nvim_dir, simulator, profile,
        )
        emacs_result = _run_session(
            root, stage / "Emacs packet", [str(lsp_rename_clients.EMACS), "--batch", "-Q", "-l", str(JSONRPC),
                                          "-L", str(dape_dir), "-l", str(toolchain / "dap_emacs.el")],
            dape_dir, simulator, profile,
        )
        return {
            "status": "passed", "scope": "sail-packet-control",
            "protocol": protocol,
            "backend": {
                "simulator_sha256": file_sha256(simulator), "profile_sha256": file_sha256(profile),
                "adapter_sha256": file_sha256(toolchain / "dap_server.py"),
            },
            "clients": {
                "neovim": {"editor": neovim_id, "plugin": nvim_dap, **nvim_result},
                "emacs": {"editor": {str(path): digest for path, digest in EMACS_PINS.items()},
                          "plugin": dape, **emacs_result},
            },
        }
