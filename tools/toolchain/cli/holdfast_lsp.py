# SPDX-License-Identifier: Apache-2.0
"""Serve HoldFast editor requests over stdio or run a pinned client qualification."""

import argparse
import json
import subprocess
import sys
from functools import partial
from pathlib import Path

from filelock import Timeout

from toolchain import (
    lsp_action_clients,
    lsp_clients,
    lsp_package_proof_clients,
    lsp_proof_clients,
    lsp_rename_clients,
    lsp_verification_clients,
    lsp_workspace,
    lsp_workspace_clients,
)
from toolchain.atomic import atomic_path
from toolchain.lsp import serve


def _serve_proof_hover(frames: list[dict[str, object]] | None) -> int:
    from toolchain import parser as holdfast_parser
    from toolchain.hashing import file_sha256
    from toolchain.playground import run_compiler_request

    with holdfast_parser.cached_build(Path(__file__).resolve().parents[3]) as compiled:
        parser_sha256 = file_sha256(compiled.executable)

        def compile_source(request: dict[str, object]) -> dict[str, object]:
            return run_compiler_request(request, mathematical_parser=compiled.executable,
                                        parser_sha256=parser_sha256)

        return serve(sys.stdin.buffer, sys.stdout.buffer, transcript=frames, proof_compiler=compile_source)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(suggest_on_error=True, description=__doc__)
    parser.add_argument(
        "--transcript",
        type=Path,
        metavar="FILE",
        help="Write a JSON bidirectional wire transcript on session termination",
    )
    qualifiers = parser.add_mutually_exclusive_group()
    qualifiers.add_argument("--check-protocol", type=Path, metavar="LSPDEV",
                            help="Probe the pure server with the pinned lspdev executable")
    qualifiers.add_argument("--clause-diagnostics", action="store_true",
                            help="Publish mathematical clause failures on unsaved standalone source")
    parser.add_argument("--smt", action="store_true", help="Use Z3 for linear clause counterexamples")
    qualifiers.add_argument("--proof-hover", action="store_true",
                            help="Inspect mathematical holes and assertions through standard hover in the native lane")
    qualifiers.add_argument("--verification-hover", action="store_true",
                            help="Inspect the copy-service SlotIndex mask and guard in unsaved source")
    qualifiers.add_argument("--qualify-verification-hover", action="store_const", dest="qualification",
                            const=lsp_verification_clients.qualify,
                            help="Check SlotIndex verification hover in Neovim and Emacs Eglot")
    qualifiers.add_argument("--package-definition", type=Path, nargs=2, metavar=("WORKSPACE", "LOCK"),
                            help="Serve locked math navigation, proof probes, hover, signature help, completion and checked rename")
    parser.add_argument("--package-diagnostics", action="store_true",
                        help="Check open authored modules against --package-definition and show the failing caller and requirement")
    qualifiers.add_argument(
        "--qualify-clients",
        action="store_const",
        dest="qualification",
        const=lsp_clients.qualify_clients,
        help="Run the pinned two-client Neovim and Vim LSP interoperability qualification",
    )
    qualifiers.add_argument(
        "--qualify-rename",
        action="store_const",
        dest="qualification",
        const=lsp_rename_clients.qualify,
        help="Qualify applied and stale versioned edits in Neovim and Emacs Eglot on Ubuntu ARM64",
    )
    qualifiers.add_argument(
        "--qualify-actions",
        action="store_const",
        dest="qualification",
        const=lsp_action_clients.qualify,
        help="Qualify applied and stale comparison actions in Neovim and Emacs Eglot on Ubuntu ARM64",
    )
    qualifiers.add_argument(
        "--qualify-proof-hover",
        action="store_const",
        dest="qualification",
        const=lsp_proof_clients.qualify,
        help="Qualify unsaved mathematical proof hover in Neovim and Emacs Eglot on Ubuntu ARM64",
    )
    qualifiers.add_argument(
        "--qualify-package-proof",
        action="store_const",
        dest="qualification",
        const=lsp_package_proof_clients.qualify,
        help="Qualify locked proof probes and hover in Neovim and Emacs Eglot on Ubuntu ARM64",
    )
    qualifiers.add_argument(
        "--qualify-package-definition",
        action="store_const",
        dest="qualification",
        const=lsp_workspace_clients.qualify,
        help="Qualify locked package navigation in Neovim and Emacs Eglot on Ubuntu ARM64",
    )
    parser.add_argument(
        "--output",
        type=Path,
        metavar="FILE",
        help="Write the JSON qualification report to FILE instead of standard output",
    )
    args = parser.parse_args(argv)
    if args.package_diagnostics and args.package_definition is None:
        parser.error("--package-diagnostics requires --package-definition WORKSPACE LOCK")
    if args.smt and not args.clause_diagnostics:
        parser.error("--smt requires --clause-diagnostics")
    if args.check_protocol is not None:
        # The [offline starter](../../starter.py) serves locked packages without repository probes.
        from toolchain import lspdev

        args.qualification = partial(lspdev.check, args.check_protocol)
    if args.qualification is not None:
        if args.transcript is not None:
            parser.error("--transcript cannot be combined with client qualification")
        try:
            report = args.qualification()
            serialized = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
            if args.output is not None:
                with atomic_path(args.output) as pending:
                    pending.write_text(serialized, encoding="utf-8", newline="")
            else:
                sys.stdout.buffer.write(serialized.encode("utf-8"))
                sys.stdout.buffer.flush()
        except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as error:
            print(f"holdfast-lsp: qualification failed: {error}", file=sys.stderr)
            return 1
        return 0
    if args.output is not None:
        parser.error("--output requires a client qualification")
    frames: list[dict[str, object]] | None = [] if args.transcript is not None else None
    if args.clause_diagnostics:
        from toolchain import clause_diagnostics
        from toolchain import parser as holdfast_parser

        try:
            with holdfast_parser.cached_build(Path(__file__).resolve().parents[3]) as compiled:
                checker = partial(clause_diagnostics.lsp_diagnostics, compiled, smt=args.smt)
                exit_code = serve(sys.stdin.buffer, sys.stdout.buffer, transcript=frames, clause_checker=checker)
        except (OSError, RuntimeError, ValueError, Timeout) as error:
            print(f"holdfast-lsp: clause diagnostics unavailable: {str(error)[:256]}", file=sys.stderr)
            return 1
    elif args.verification_hover:
        from toolchain import parser as holdfast_parser
        from toolchain import verification_site

        root = Path(__file__).resolve().parents[3]
        try:
            with holdfast_parser.cached_build(root) as compiled:
                hover = partial(verification_site.hover, root, compiled)
                exit_code = serve(sys.stdin.buffer, sys.stdout.buffer, transcript=frames, verification_hover=hover)
        except (OSError, RuntimeError, ValueError, Timeout) as error:
            print(f"holdfast-lsp: verification hover unavailable: {str(error)[:256]}", file=sys.stderr)
            return 1
    elif args.proof_hover:
        try:
            exit_code = _serve_proof_hover(frames)
        except (OSError, RuntimeError, ValueError, Timeout) as error:
            print(f"holdfast-lsp: proof hover unavailable: {str(error)[:256]}", file=sys.stderr)
            return 1
    elif args.package_definition is not None:
        workspace, lock = (path.resolve() for path in args.package_definition)
        checker = partial(lsp_workspace.diagnostics, workspace, lock) if args.package_diagnostics else None
        exit_code = serve(sys.stdin.buffer, sys.stdout.buffer, transcript=frames,
                          workspace_checker=checker,
                          workspace_probe=partial(lsp_workspace.probe, workspace, lock),
                          workspace_lookup=partial(lsp_workspace.lookup, workspace, lock),
                          workspace_symbols=partial(lsp_workspace.symbols, workspace, lock))
    else:
        exit_code = serve(sys.stdin.buffer, sys.stdout.buffer, transcript=frames)
    if args.transcript is not None and frames is not None:
        try:
            payload = {"exit_code": exit_code, "frames": frames}
            with atomic_path(args.transcript) as pending:
                pending.write_text(
                    json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
                    encoding="utf-8",
                    newline="",
                )
        except OSError as error:
            print(f"holdfast-lsp: transcript write failed: {str(error)[:256]}", file=sys.stderr)
            return 1
    return exit_code
