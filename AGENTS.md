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

## Git workflow and worktrees

**Never push anything.** The user owns all pushes, including branches and tags,
and all hosted CI dispatch. Finish with the session's commits integrated into
local `main` and its batch-owned worktrees and branches retired.

Reserve the primary `main` checkout for integration, conflict resolution,
post-merge repairs, candidate validation and retirement. Author changes and
run development builds in dedicated worktrees. Preserve other sessions'
uncommitted work and coordinate integration if `main` is busy.

**Use the Python fan-out workflow for every editing, build, or mutating
session—including single-agent sessions with no subagents.** Run
`python tools/run.py worktree` for setup and `python tools/run.py fanout` for
integration, validation, and cleanup. On Linux and in WSL, use `python3`.

1. **Create and verify worktrees before editing or dispatch.** From the host,
   provision dedicated Git worktrees (each on its own fresh branch under
   `.worktrees/`) at the intended committed revision for **all work**—both a
   single-agent session's own edits, builds, or mutating runs and every
   **writing** subagent or subagent running builds or mutating tools—using
   `python tools/run.py worktree create <lane1> [<lane2> ...] --base HEAD --json`
   (or `worktree verify` for host-provisioned worktrees). **Read-only sessions,
   scouts, and reviewers** do not need a dedicated worktree when reading a
   clean, quiescent checkout (such as clean `main` before integration edits
   begin, or a committed, stopped worker checkout) and running no gates or
   builds; isolate a reader only if its target checkout is concurrently mutated.
   Give each isolated worker its absolute path, base revision, owned files,
   focused checks, and integrator; only integration touches `main`.
   [Provisioning worktrees](tools/fanout.md#provisioning-worktrees)
2. **Author in the worktree, commit each logical change separately, and run
   narrow feedback.** Run `git status --short` and `git diff -- <path>` before
   staging. Inspect each hunk, investigate unexpected paths and leave other
   sessions' changes to their owners, including changes in a file you share.
   Stage explicitly by path and commit each logical change separately. Never
   use `git add -A`. Run only narrow feedback needed to guide the lane's own
   edit (such as `test --only <edited_module>`, `prepare python --path <file>`,
   `prepare markdown --path <file>`, or targeted producer checks for the
   affected success and refusal cases). Lanes **do not** run whole-repo `check`,
   `check --fix`, `gate`, `typecheck`, `markdown`, bare `run.py`, or
   `validate --candidate` unless debugging a failure that requires them, and
   **do not** modify or commit shared derived tables (`PLAN.md` aggregate
   estimate summary) unless explicitly assigned. Skip separate pre-merge vetting
   loops on unmerged branches unless a merge-blocking design question requires
   it. Leave each worktree clean with all logical commits recorded, report the
   handoff revision, narrow check results, and open risks, and stop using the
   worktree before integration. The integrator owns shared instructions in a
   multi-lane batch, the derived plan summary and final candidate validation.
3. **Integrate everything back to `main`, validate once, and clean up worktrees
   and branches.** From clean `main`, run
   `python tools/run.py fanout complete <batch> --worktree <path> ...` (using
   `--host-worktree` for host-managed lanes, and passing `--full`, `--guest`,
   `--qualify`, `--jobs`, or `--defer` as required) to initialize, merge every
   lane into local `main`, run `check --fix`, validate the exact settled commit
   via `validate --candidate`, and retire every eligible batch-owned worktree
   and its local branch in one pass. If conflicts, shared edits, `check --fix`
   diffs, or validation findings stop completion, resolve them on settled
   `main`, commit explicit repairs by path (or via
   `fanout finish <batch> --path ... --message ...`), and resume with
   `python tools/run.py fanout finish <batch>` (`fanout init` and
   `fanout integrate` remain available when stepping manually). Confirm
   afterward that no batch-owned worktrees or temporary local branches remain
   behind; keep host-managed worktrees at their assigned locations and leave
   their cleanup to the host. Use `fanout status <batch>` to read the journal.
   [Fan-out usage](tools/fanout.md#fan-out-usage) ·
   [Validation handoff](#tool-execution-and-validation) ·
   [Retirement rules](tools/fanout.md#required-behavior)
4. **Verify once after merge.** Let `fanout` run `validate --candidate` once on
   the settled revision rather than duplicating whole-repo gates and full test
   suites in worker lanes and again on `main`. Pass `--guest` (on Windows, to
   run default WSL guest `validate --candidate` after host validation),
   `--full`, or repeatable `--qualify "<command>"` when the change's guarantees
   require broader native or claim-specific qualification. Keep the settled
   checkout free of edits during qualification.

## Tool execution and validation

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
