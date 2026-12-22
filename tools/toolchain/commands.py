# SPDX-License-Identifier: Apache-2.0
"""Command descriptions and dispatch requirements for the repository tools."""

from dataclasses import dataclass, field


@dataclass(frozen=True)
class Command:
    """Identify a command's handler, help text, and execution lane."""

    name: str
    module: str
    description: str
    lane: str = "host"
    host_first_args: frozenset[str] = field(default_factory=frozenset)
    bootstrap: bool = True
    guest_flags: frozenset[str] = field(default_factory=frozenset)
    guest_first_args: frozenset[str] = field(default_factory=frozenset)

    def guest_only(self, argv: list[str]) -> bool:
        """Return whether this invocation needs WSL when launched on Windows."""
        if self.guest_flags.intersection(argv) or (argv and argv[0] in self.guest_first_args):
            return True
        if self.lane != "guest":
            return False
        return not argv or argv[0] not in self.host_first_args


COMMANDS: tuple[Command, ...] = (
    Command("validate", "toolchain.cli.validate",
            "run logged local checks and tests; --static and --full select explicit coverage"),
    Command("worktree", "toolchain.cli.worktree",
            "provision, list, and verify isolated Git worktrees under .worktrees/"),
    Command("fanout", "toolchain.cli.fanout",
            "integrate worktree lanes onto local main, validate, and safely retire them"),
    Command("gate", "toolchain.cli.gate",
            "run check, markdown, and typecheck in one static verdict"),
    Command("check", "toolchain.cli.check",
            "repository hygiene, licensing, source-comment links, and plan-summary arithmetic"),
    Command("markdown", "toolchain.cli.markdown",
            "closed-world Markdown linting and link validation under pinned rumdl"),
    Command("typecheck", "toolchain.cli.typecheck",
            "the tools' own Python, under two pinned checkers"),
    Command("prepare", "toolchain.cli.prepare",
            "format selected Python or Markdown files with locked tools, without builds"),
    Command("dependencies", "toolchain.cli.dependencies",
            "audit repository dependencies and optionally apply validated upgrades", bootstrap=False),
    Command("test", "toolchain.cli.test",
            "the HoldFast toolchain's behavioral tests"),
    Command("holdfast", "toolchain.cli.holdfast",
            "check, format and lint pure HoldFast, emit Gallina or audit mathematical source (WSL)",
            guest_first_args=frozenset({"audit"})),
    Command("holdfast-borrow-compare", "toolchain.cli.holdfast_borrow_compare",
            "replay pinned Rust and optional Ante borrow decisions and observation tests",
            guest_flags=frozenset({"--rack-holdfast", "--rack-ante", "--windows", "--windows-ante"})),
    Command("holdfast-copy-trial", "toolchain.cli.holdfast_copy_trial",
            "replay the frozen copy-service trial observations with a native C compiler", lane="guest"),
    Command("arena-lifetimes", "toolchain.arena_lifetimes",
            "export a bounded HoldFast event contract to ArenaPlan after Rocq replay", lane="guest"),
    Command("arena-placement", "toolchain.arena_placement",
            "check an ArenaPlan placement and optionally emit a bounded consumer", lane="guest"),
    Command("holdfast-lsp", "toolchain.cli.holdfast_lsp",
            "serve HoldFast over stdio or run pinned LSP client qualification",
            guest_flags=frozenset({"--package-definition", "--proof-hover", "--clause-diagnostics", "--qualify-package-definition",
                                   "--qualify-proof-hover", "--verification-hover", "--qualify-verification-hover"})),
    Command("holdfast-highlight", "toolchain.cli.holdfast_highlight",
            "generate and qualify syntax-only Tree-sitter and TextMate editor assets",
            lane="guest", host_first_args=frozenset({"check", "generate", "--help", "-h"})),
    Command("holdfast-playground", "toolchain.cli.holdfast_playground",
            "serve the unified HoldFast browser editor with dependent mathematics", lane="guest"),
    Command("holdfast-site", "toolchain.cli.holdfast_site",
            "build the static Playground and Markdown documentation for GitHub Pages"),
    Command("holdfast-parser", "toolchain.cli.holdfast_parser",
            "parse HoldFast, elaborate dependent mathematics and replay proofs", lane="guest"),
)

BY_NAME: dict[str, Command] = {command.name: command for command in COMMANDS}
