# SPDX-License-Identifier: Apache-2.0
"""Command descriptions and dispatch requirements for the repository tools."""

from collections.abc import MutableMapping
from dataclasses import dataclass, field
from typing import Literal

type Environment = Literal["runtime", "inspection", "site", "dev"]

# Dispatch, parser bootstrap and the setup check must see the same WSL account and switches.
WSL_PYTHON = ("wsl", "-u", "root", "-e", "/usr/bin/env", "OPAMROOT=/root/.opam", "python3", "-B")
WSL_RUNNER = (*WSL_PYTHON, "tools/run.py")
NO_CACHE_ENV = "HOLDFAST_NO_CACHE"


def forward_cache_setting(env: MutableMapping[str, str]) -> None:
    """Forward a [clean-room replay](../../docs/assurance/threat-model.md#clean-room-replay-commands) to WSL."""
    if env.get(NO_CACHE_ENV, ""):
        # A preexisting /w entry only travels out of WSL. Forward the raw value once.
        entries = [entry for entry in env.get("WSLENV", "").split(":")
                   if entry and entry.partition("/")[0].upper() != NO_CACHE_ENV]
        env["WSLENV"] = ":".join([*entries, NO_CACHE_ENV])


@dataclass(frozen=True)
class Command:
    """Identify a command's handler, help text, and execution lane."""

    name: str
    handler_module: str
    description: str
    default_lane: str = "host"
    host_first_args: frozenset[str] = field(default_factory=frozenset)
    environment: Literal["stdlib"] | Environment = "dev"
    guest_flags: frozenset[str] = field(default_factory=frozenset)
    guest_subcommands: frozenset[str] = field(default_factory=frozenset)

    def guest_only(self, argv: list[str]) -> bool:
        """Return whether this invocation needs WSL when launched on Windows."""
        if argv and argv[0] in self.guest_subcommands:
            return True
        if any(arg.partition("=")[0] in self.guest_flags for arg in argv):
            return True
        if self.default_lane != "guest":
            return False
        return not argv or argv[0] not in self.host_first_args


COMMANDS: tuple[Command, ...] = (
    Command("doctor", "toolchain.cli.doctor",
            "check local parser and proof prerequisites without installing or building", environment="stdlib"),
    Command("validate", "toolchain.cli.validate",
            "run logged local checks and tests; --static and --full select explicit coverage"),
    Command("freehold-ready", "toolchain.cli.freehold_ready",
            "run the FreeHold guest tests or prepare a frozen review with Q35 and protected rechecks",
            default_lane="guest"),
    Command("worktree", "toolchain.cli.worktree",
            "provision, list, and verify isolated Git worktrees under .worktrees/", environment="stdlib"),
    Command("fanout", "toolchain.cli.fanout",
            "integrate worktree lanes onto local main, validate, and safely retire them", environment="stdlib"),
    Command("gate", "toolchain.cli.gate",
            "run check, markdown, and typecheck in one static verdict"),
    Command("check", "toolchain.cli.check",
            "repository hygiene, licensing, source-comment links, and plan-summary arithmetic"),
    Command("licensing", "toolchain.cli.licensing",
            "inspect tracked SPDX policy or run the independent REUSE audit", environment="stdlib"),
    Command("markdown", "toolchain.cli.markdown",
            "closed-world Markdown linting and link validation under pinned rumdl"),
    Command("typecheck", "toolchain.cli.typecheck",
            "the tools' own Python, under two pinned checkers"),
    Command("prepare", "toolchain.cli.prepare",
            "format selected Python or Markdown files with locked tools, without builds"),
    Command("dependencies", "toolchain.cli.dependencies",
            "audit repository dependencies and optionally apply validated upgrades", environment="runtime"),
    Command("test", "toolchain.cli.test",
            "the HoldFast toolchain's behavioral tests"),
    Command("holdfast", "toolchain.cli.holdfast",
            "check, evaluate, format, lint, emit Gallina, test packages or verify proofs (WSL)",
            guest_subcommands=frozenset({"audit", "test", "verify"}), environment="runtime"),
    Command("holdfast-borrow-compare", "toolchain.cli.holdfast_borrow_compare",
            "replay pinned Rust and optional Ante borrow decisions and observation tests", environment="runtime",
            guest_flags=frozenset({
                "--rack-holdfast", "--rack-ante", "--indexed-windows-holdfast", "--indexed-windows-ante",
                "--windows", "--windows-ante",
            })),
    Command("holdfast-copy-trial", "toolchain.cli.holdfast_copy_trial",
            "replay the frozen copy-service trial observations with a native C compiler", default_lane="guest", environment="runtime"),
    Command("arena-lifetimes", "toolchain.arena_lifetimes",
            "export verified lifetimes and optionally plan with the pinned ArenaPlan binding", default_lane="guest", environment="runtime"),
    Command("arena-placement", "toolchain.arena_placement",
            "check a proposed arena placement and optionally emit a bounded consumer", default_lane="guest", environment="runtime"),
    Command("holdfast-lsp", "toolchain.cli.holdfast_lsp",
            "serve HoldFast over stdio or run pinned LSP client qualification", environment="runtime",
            guest_flags=frozenset({"--package-definition", "--proof-hover", "--clause-diagnostics", "--qualify-package-definition",
                                   "--qualify-proof-hover", "--verification-hover", "--qualify-verification-hover"})),
    Command("holdfast-highlight", "toolchain.cli.holdfast_highlight",
            "generate and qualify syntax-only Tree-sitter and TextMate editor assets", environment="runtime",
            default_lane="guest", host_first_args=frozenset({"check", "generate", "--help", "-h"})),
    Command("holdfast-playground", "toolchain.cli.holdfast_playground",
            "serve the unified HoldFast browser editor with dependent mathematics", default_lane="guest", environment="site"),
    Command("holdfast-site", "toolchain.cli.holdfast_site",
            "build the static Playground and Markdown documentation for GitHub Pages", environment="site"),
    Command("holdfast-parser", "toolchain.cli.holdfast_parser",
            "parse HoldFast, elaborate dependent mathematics and replay proofs", default_lane="guest", environment="inspection"),
)

BY_NAME: dict[str, Command] = {command.name: command for command in COMMANDS}
