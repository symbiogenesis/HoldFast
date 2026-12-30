# Fan-out completion contract

Use [`worktree`](#provisioning-worktrees) to give each worker an isolated
checkout. Once the workers have committed and stopped, use
[`fanout complete`](#fan-out-usage) to merge their changes into local
`main`, validate the result and retire the worktrees you own.

## Shared GitFanout manager

[GitFanout](https://github.com/symbiogenesis/GitFanout) provisions worktrees,
merges frozen worker commits, journals progress and retires lanes. Use the
HoldFast runner for the project-specific [guest build paths](toolchain/cli/worktree.py),
[repair and validation policy](toolchain/cli/fanout.py) and
[native output locks](toolchain/fanout_retire.py).

Use Git 2.53 or newer on every host and guest running GitFanout.
Git and the [pinned Python](pyproject.toml) standard library suffice to
provision workers and inspect batches. Repair and validation also use
uv to run the [locked tools](README.md#dependency-and-version-policy).

HoldFast's [entry point](gitfanout_bootstrap.py) checks the [pinned commit
and SHA-256 digest](gitfanout-pin.json) of GitFanout's standalone loader
before running those bytes. GitFanout verifies the module inventory and
digests on every use. It publishes the complete package under
`out/gitfanout/<commit>/`. Each checkout has its own ignored cache.

Run `python tools/run.py worktree list --json` once in the primary checkout
to prepare for offline work. A new worker can copy that revision from the
primary cache. GitFanout checks the files against the worker's own pin and
publishes independent copies. No Git source access is needed for this step.

On a cache miss, `GITFANOUT_REPO` selects a local clone and takes precedence
over copying from the primary cache. Without either source, the
[Git source helper](toolchain/git_source.py) looks for a GitFanout clone
beside the primary HoldFast checkout. If the commit is unavailable locally,
it makes a shallow bare clone of that commit using `git clone --revision`.
Set `GITFANOUT_OFFLINE=1` to disable the network fallback. If verification
fails, inspect the affected cache and move its commit directory aside
before retrying.

Make shared changes upstream. Review the code, license and notices at the
selected revision under the [incorporation rules](../AGENTS.md#before-incorporating-an-upstream).
From a HoldFast worktree, update the pin using a local GitFanout checkout.

```console
python <GitFanout>/scripts/sync.py tools --pin-only --revision <full-commit>
python <GitFanout>/scripts/sync.py tools --pin-only --revision <full-commit> --check
python tools/run.py test --only test_gitfanout
python tools/run.py test --only test_worktree
python tools/run.py test --only test_fanout
```

Review and commit the pin. The portable gate verifies the cached package
and rejects tracked copies under `tools/gitfanout/`.

## Publication and completion invariant

Follow the [Git workflow](../AGENTS.md#git-workflow-and-worktrees) for
handoffs and publication. Integration and retirement use local Git
operations. Leave pushes and hosted CI to the user. For offline validation,
prepare the [native tools](README.md#native-tooling), parser inputs and
locked dependencies before starting the batch.

## Provisioning worktrees

From any checkout, preview the paths, branches and resolved base for one or
more lanes. The preview reserves no names. Copy the full `base` commit ID
from the preview into the second command to create the lanes at that revision.

```console
python tools/run.py worktree create hf-a hf-b --base HEAD --dry-run --json
python tools/run.py worktree create hf-a hf-b --base <full-commit> --json
```

Use `python3` on Linux or in WSL. Each lane gets `.worktrees/<lane>` on branch
`work/<lane>` (override with `--branch` for a single lane), relative `.git`
pointers across Windows and WSL, and its isolated guest build root under
`lane-<lane>`. Repositories sharing a [guest build root](README.md#wsl-guest-layout)
also share this namespace. Choose distinct worktree names across projects
so each retirement moves only its own outputs.

- `worktree list [--json]` reports the primary checkout, `.worktrees` root, and
  all registered worktrees with their `lane` and `lane_root`. Use `--json`
  for full commit IDs, lock and pruning flags, and reasons when available.
- `worktree verify PATH --base REV [--branch NAME] [--exact] [--json]` checks
  that the worktree is registered, each enclosing checkout ignores its
  directory, and its HEAD contains REV. Use `--exact` to require HEAD to equal REV.
- `--repo PATH` targets an explicit repository checkout instead of discovering
  the current repository root.

## Fan-out usage

From clean local `main`, choose a unique batch name and supply each
worker's absolute path.

```console
python tools/run.py fanout complete batch-name --worktree <absolute-worker-path>
```

`complete` initializes the batch, merges each worker, refreshes the plan
summary with `prepare plan` and [validates the candidate](README.md#validation-profiles)
before retirement. To integrate in stages, use `init`, `integrate` and `finish`
in place of `complete`.

```console
python tools/run.py fanout init batch-name --worktree <absolute-worker-path>
python tools/run.py fanout integrate batch-name
python tools/run.py fanout finish batch-name
```

Repeat `--worktree` for each batch-owned lane. Use `--host-worktree` to merge a
lane whose checkout and branch the host retains. A locked checkout requires
`--host-worktree`. Omit both options for an integrator-only batch.

- `--full` runs `validate --candidate --full` (which includes the WSL guest
  suite on Windows).
- `--guest` on Windows also runs default `validate --candidate` inside WSL after
  host candidate validation (cannot be combined with `--full`).
- `--qualify COMMAND` appends a quoted `tools/run.py` command to
  `validate --candidate` (repeatable).
- `--jobs N` overrides behavioral-test worker concurrency passed to
  `validate --candidate`.
- `--defer TEXT` records acceptance checks tracked outside the local batch.

`integrate` uses `--no-ff` merges. Each merge subject names the lane and,
when available, includes the subject of its latest unmerged non-merge commit.

### Resume an interrupted batch

Inspect `python tools/run.py fanout status batch-name --json` first. Resolve
any conflicts or findings on `main` and commit the repairs. Resume the same
batch with `python tools/run.py fanout finish batch-name`.

`finish` merges the remaining handoffs, refreshes the plan summary and
requires a clean tree before validation. It reuses the recorded profile,
`--guest`, `--jobs` and `--qualify` options. A finding, failure, timeout or checkout change
before retirement preserves the worker worktrees and branches. For an
unchanged batch already in `retiring`, `finish` without `--path` resumes
retirement without repeating repair or validation.

To commit integrator edits through `finish` (or an integrator-only `complete`),
start with an empty staging area and pass a checkout-relative `--path <file>`
for each file together with `--message <message>`. `complete` refuses `--path`
together with worker lanes so clean merges precede explicit integrator commits.
The command prints status, diffs, new UTF-8 contents, and new binary sizes and
SHA-256 digests. It stages the named files and commits only those paths after
repair. Staged edits run `check --fix` before commit. With an unchanged index,
`prepare plan` refreshes only the estimate summary. The complete repository
checks run in the candidate gate on the settled commit in both cases.

### Confirm validation and cleanup

```console
python tools/run.py fanout status batch-name --json
python tools/run.py worktree list --json
```

Check that the batch is `complete` and that `validated_revision` names the
settled commit. Compare retirement receipts with the remaining worktrees.
`status` reads the last saved journal even while a batch is active.
Use `--json` for the journal alone.
The journal at `out/fanout/<batch>/state.json` records the local `main`
checkout, base, validation options, lane ownership, settled revision,
`validated_revision`, `changed_paths`, retirement receipts, and batch status. A
completed batch at the same revision returns without rerunning validation or
retirement; initialize a new batch for another revision.

## Required behavior

- Require local `main` for initialization and completion. Refuse changed
  handoffs and dirty workers. Stop on conflicts and leave Git's merge state for
  the integrator.
- Never retire lanes before `validate --candidate` passes on the exact settled
  revision.
- Retire only explicitly batch-owned, clean, and integrated worktrees under the
  primary checkout's `.worktrees/`. Verify resolved containment, branch
  identity, and ancestry before non-forced removal of each checkout and branch.
  Preserve host-managed checkouts. Leave any worktree with an unexpected
  branch change intact.
- Move ignored checkout outputs into `out/fanout/<batch>/retained/` via
  same-filesystem renames. Retain native guest outputs under
  `<VOS_BUILD_ROOT>/fanout-retained/<batch>/<lane>/lane` only while holding
  non-blocking `flock` locks on the lane directory and all `*.lock` files within
  it, re-checking the lock selection before moving.
- Record durable atomic receipts (`retirement.json` and `state.json`) so
  interrupted validation-to-retirement or mid-retention runs resume safely
  without duplicating work or losing outputs.

## Acceptance

Use real temporary Git repositories (`tools/tests/test_worktree.py`,
`tools/tests/test_fanout_retire.py`, and `tools/tests/test_fanout.py`) to test
provisioning, isolation, `.gitignore` enforcement, Windows-reserved-name
refusals, one-shot `complete`, conflict preservation and resume, explicit
`--path` staging, validation failure blocking retirement, unchanged `"retiring"`
resume, and native guest lock-checked output retention.
