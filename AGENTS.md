# Working rules

Read [README.md](README.md) first for purpose, goals and status.

[PLAN.md](PLAN.md) owns outstanding work. Edit shared agent rules here.
Read the linked contracts before editing and resolve disagreements at the source.
Follow the local [Git workflow](#git-workflow-and-worktrees) and [validation handoff](#tool-execution-and-validation).

## Repository map

| Artifact | Purpose |
| --- | --- |
| [README.md](README.md) | Overview, scope, and document map |
| [docs/language/reference.md](docs/language/reference.md) | HoldFast language reference and semantic rules |
| [docs/language/surface-grammar.md](docs/language/surface-grammar.md) | Lexical, syntactic, and formatting rules |
| [docs/tooling/elaboration-prototype.md](docs/tooling/elaboration-prototype.md) | Dependent mathematics, elaboration, and proof kernel boundary |
| [docs/assurance/verification-strategy.md](docs/assurance/verification-strategy.md) | Mechanization, proof-tooling qualification, and extraction boundaries |
| [docs/tooling/tooling-protocols.md](docs/tooling/tooling-protocols.md) | Formatter, linter, LSP, and generated-test contracts |
| [docs/tooling/playground.md](docs/tooling/playground.md) | Browser playground architecture and security boundary |
| [PLAN.md](PLAN.md) | Backlog, build order, acceptance predicates, and execution state |
| [docs/assurance/completion-log.md](docs/assurance/completion-log.md) | Recorded landing evidence |
| [tools/README.md](tools/README.md) | Commands, toolchain, validation, and tool-development rules |
| [tools/fanout.md](tools/fanout.md) | Worktree provisioning, fan-out integration, validation, and safe retirement contract |
| [COPYRIGHT.md](COPYRIGHT.md) | Repository licensing and file-marking policy |
| [THIRD-PARTY.md](THIRD-PARTY.md) | Upstream licenses and incorporation status |

## Before editing a document

- Describe current behavior, contracts and decisions. Keep backlog state in [PLAN.md](PLAN.md), landing evidence in the [completion log](docs/assurance/completion-log.md), and other history in Git. Use `n/a` for inapplicable table cells.
- Read and link to the rule's owner. `python tools/run.py markdown` checks tracked relative links, heading fragments and explicit `<a id="...">` anchors.
- Give each landed or struck item one completion-log entry with the exact label. Follow the [checklist conventions](PLAN.md#checklist-conventions).

## Before incorporating an upstream

At the incorporation milestone, read the selected revision's license files. A pin or project lineage alone gives no permission to copy source.
Record use and distribution in [THIRD-PARTY.md](THIRD-PARTY.md) under the [licensing rules](COPYRIGHT.md#terms-this-tree-does-not-carry).

## Dependency audits

Run `python tools/run.py dependencies` for every dependency audit. On Linux and
WSL, use `python3`. Use the [full audit and upgrade workflow](tools/README.md#dependency-and-version-policy)
for release reviews and dependency maintenance. For authorized upgrades, run
the same command with `--apply` in a clean dedicated worktree. Review its
report and diff, and resolve any remaining findings with the qualification
and licensing evidence they require.

## Before writing source comments

Link local files, sections and declarations with
[checked Markdown references](tools/README.md#checked-references-in-source-comments).
`python tools/run.py check` reports stale references in tracked source.

<a id="git-workflow-and-worktrees"></a>

## GitFanout

Follow the [local GitFanout workflow](README.md#gitfanout) for every change,
even when working alone. Use the checkout itself when developing GitFanout.
In consumers, use the pinned dependency and never vendor its source. Reserve
local `main` for integration. Leave pushes and hosted CI to the user.

1. **Isolate.** Run `worktree create` with an explicit base and `--json`.
   Give each writer or builder a separate checkout, its absolute path, base
   commit, owned files and focused checks. Verify existing assignments with
   `worktree verify`. Read-only reviewers can share a clean, idle checkout.
2. **Hand off.** Run focused checks. Review `git status --short` and
   `git diff -- <path>`, stage only your changes by path and commit each
   logical change separately. Report the clean tip, results and risks.
   Stop using the worktree before integration.
3. **Integrate.** One integrator runs `complete` from clean `main` with a
   unique batch name and the project's validation options. Pass each absolute
   path with `--worktree` to retire an owned checkout and branch or
   `--host-worktree` to preserve them.
4. **Confirm.** If interrupted, inspect `status`, resolve and commit repairs
   on `main`, then resume the same batch with `finish` and any required check
   arguments. Confirm validation and cleanup with `status` and `worktree list`.
   Report the integrated commit and any deferred checks.

## Tool execution and validation

The integrator owns shared instructions, the derived plan summary and final
candidate validation. Workers run focused tests and file-level preparation.
Leave repository-wide checks and repairs to integration unless needed to
diagnose a failure. Keep the checkout still during qualification.
See [batch options and recovery](tools/fanout.md#fan-out-usage).

Use the exact Python release pinned by `project.requires-python` in [tools/pyproject.toml](tools/pyproject.toml) for bootstrap, Windows, WSL, CI, standalone scripts and developer commands.
Upgrade all consumers together and keep one version without compatibility paths.

Run `python tools/run.py <command>` on Windows, which dispatches guest-only commands to WSL. On Linux and in WSL use `python3 tools/run.py <command>`.
Use `--help` for commands and options. Read the [tool guide](tools/README.md) before changing Python tools or configuration.

Follow the [Git workflow](#git-workflow-and-worktrees) for provisioning,
focused checks, integration, candidate validation and retirement. When manual
promotion is needed, validate the exact commit in a dedicated integration
worktree, then fast-forward local `main` with `git merge --ff-only <commit>`.

Record the settled local revision, local validation verdicts and any deferred
acceptance checks in the handoff. Validate an independently shippable
intermediate commit as its own candidate. A local landing is complete after
validation and retirement. Pending, skipped or canceled hosted checks supply
no passing verdict.

See [validation profiles](tools/README.md#validation-profiles) for broader
local `--full` qualification and CI's `--static` profile.
