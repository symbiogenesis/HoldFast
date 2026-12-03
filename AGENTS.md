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

## Git workflow and worktrees

- Edit in dedicated worktrees (`git worktree add .worktrees/<branch> -b <branch>`).
- Commit each logical change separately. Review with `git status --short` and `git diff -- <path>`. Stage by path with `git add -- <path>`. Never use `git add -A`.
- Give each landing one integration worktree. A single worker's worktree can serve this purpose. For parallel changes, merge the worker commits into the integration worktree, resolve interactions, and include current local `main` before qualification.
- After validation, fast-forward local `main` to the exact commit printed by the candidate run using `git merge --ff-only <commit>`. If the histories diverge, integrate the new `main` and validate the resulting candidate. Remove the finished worktrees with `git worktree remove .worktrees/<branch>` and delete merged branches with `git branch -d <branch>`.
- Validate locally. Remote `main` pushes and hosted CI dispatch require explicit user direction.

## Tool execution and validation

Use the Python minor version set by `project.requires-python` in [tools/pyproject.toml](tools/pyproject.toml) for bootstrap, Windows, WSL, CI, standalone scripts and developer commands.
Upgrade all consumers together and keep one version without compatibility paths.

Run `python tools/run.py <command>` on Windows, which dispatches guest-only commands to WSL. On Linux and in WSL use `python3 tools/run.py <command>`.
Use `--help` for commands and options. Read the [tool guide](tools/README.md) before changing Python tools or configuration.

For a landing:

1. In each worker worktree, reproduce the change through its normal entry point and check the affected success and refusal cases. Commit each logical change and identify the native or independent qualifications its guarantees require.
2. On the clean combined commit, run `python tools/run.py validate --candidate` once in each required environment. This runs the full default gate (`check`, `markdown`, `typecheck`) and behavioral suite. Add the applicable profile and claim-specific commands as described in the [validation profiles](tools/README.md#validation-profiles). Keep the candidate free of edits during qualification.
3. Promote that commit as above. A fast-forward preserves the validated commit and its logs. Validate an independently shippable intermediate commit as its own candidate.

See [validation profiles](tools/README.md#validation-profiles) for broader
local `--full` qualification and CI's `--static` profile.
