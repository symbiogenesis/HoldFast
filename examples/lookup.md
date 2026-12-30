# Find the first matching byte

The sorted keys are `3, 8, 8`. Index 0 holds the first key. How can a caller
tell a match from a gap when both have the same insertion point?

In the offline reference, search for
`module:Sequences.Search sig:"(in Span<byte>, byte) -> usize" effect:reads`.
You get three operations. Add `requires:forall` to find the two that need
the keys in sorted order. Compare
`Sequences.Search.BinarySearch` with `Sequences.Search.LowerBound`.
The search returns the length on a miss. The lower bound returns the
insertion point.

| Query | BinarySearch | LowerBound | What the caller knows |
| --- | --- | --- | --- |
| 8 | 1 | 1 | Index 1 holds the first 8. |
| 6 | 3 | 1 | Insert 6 between 3 and 8. |

Open the [calling package](math-packages/settings/v1/Lookup.hf)
and look at the last guarantee of `FirstMatch`. Every key before the
result must be strictly smaller.

## Install the starter

Use the proof-replayed bundle on a host provisioned like its producer.
You need the Python and uv versions pinned in `artifacts/tools/pyproject.toml`,
the cached wheels, a C11 compiler, the two locked opam switches and the
pinned Menhir generator or cached source archive. The starter runs offline.
On Linux replace `python` with `python3`. On Windows, install Python on
the host and provision the native tools in the default WSL guest for root.
The lock binds the guest tools, including their paths and binary digests.

Start in the directory containing `manifest.json`. Compare the SHA-256 of
`artifacts/tools/starter.py` with the trusted producer's `installer_sha256`
before running it. Use `Get-FileHash artifacts/tools/starter.py` in PowerShell
or `sha256sum artifacts/tools/starter.py` on Linux. Replace `DIGEST` below
with the producer's separate `manifest_sha256`. Pick a fresh installation
directory. The installer refuses an existing destination or changed artifact.

```console
python -I artifacts/tools/starter.py install my-tools DIGEST
cd my-tools
python -I tools/starter.py verify
python -I tools/starter.py new lesson
```

Stay in `my-tools` for the remaining commands. Open `reference/index.html`
for the library reference. Edit only the files under `lesson`. You can
repeat `new` with another directory for a fresh copy.

## Run both checks

```console
python -I tools/starter.py build-package lesson/math-packages lesson/settings.lock.json
python -I tools/starter.py test-package lesson/lookup.cases.toml
```

The [native test](lookup.c) runs the search twice at different optimization
levels. Expect `First 8 at index 1. Missing 6 inserts at index 1. Bytes unchanged.`
The `lookup-proof` case checks the source contracts with Rocq. Look for
`source-verified` and an empty `kernel_assumptions` list. Save this first
test report for comparison after recovery.

## Break and repair the caller

In `lesson/math-packages/settings/v1/Lookup.hf`, go to `Locate`.
Before saving, try the change in a Linux or WSL editor with this command
as its stdio language server, started in the installation directory.

```console
python3 -I tools/starter.py lsp lesson/math-packages lesson/settings.lock.json
```

Remove only this line. The editor should point to the call in `Locate`
and show the sortedness requirement from `Sequences.Search`. Save the edit.

```hf
    requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])
```

The original lock still describes the working program. Keep it and make
a second lock for the edited program.

```console
python -I tools/starter.py lock-package lesson/math-packages settings v1 --output lesson/edited.lock.json
python -I tools/starter.py build-package lesson/math-packages lesson/edited.lock.json --explain
```

The build should fail. Use the two locations in the explanation to
inspect the call and the requirement in your editor.

- `Settings.Lookup:71:12` points to `return Search.LowerBound(in keys, query);`.
  The remaining premise allows reads. It says nothing about key order.
- After `Unproved precondition`, `Sequences.Search:9:5` shows the exact
  requirement on `LowerBound`. For any two in-range indices `i <= j`, the
  earlier key must be at most the later one. Equal keys are allowed.

Restore the missing line in `Locate` just below `requires keys.CanRead`.
Save the original bytes, including line endings. The case manifest uses
`settings.lock.json`. Run just the repaired proof with that working lock.

```console
python -I tools/starter.py test-package lesson/lookup.cases.toml --case lookup-proof
```

## Change a guarantee without changing the code

In the copied [search module](math-packages/sequences/v1/Search.hf), remove
the following guarantee from `LowerBound`.

```hf
    ensures (forall (usize i) when 0usize <= i < result => keys[i] < key)
```

Run the two commands for `edited.lock.json` again.
Look for `Unproved postcondition` at `Settings.Lookup:29:5`.
For query 8, the remaining guarantees allow either index 1 or index 2.
The strict inequality excludes index 2 because the preceding key is
already 8. `FirstMatch` needs that proof even though the native search
still finds the first 8. Restore the provider line before the next change.

## Try a dependency change

In the copied search module, replace `LowerBound` with `NewCut` throughout.
Rerun the `lookup-proof` case. A `stale package lock` message means
the provider bytes changed. Checking stopped before the caller proof.
Repeat the two commands for `edited.lock.json`. The new lock accepts the
provider bytes. Now a name error points to the caller's first remaining
reference to `Search.LowerBound`.

## Recover offline

Create a fresh working directory with the original lock. Run both checks there.

```console
python -I tools/starter.py new recovered
python -I tools/starter.py build-package recovered/math-packages recovered/settings.lock.json
python -I tools/starter.py test-package recovered/lookup.cases.toml
```

Compare the two test reports by case name. For `duplicate-and-miss`, check
`observations.stdout` and the results at `-O0` and `-O2`. For `lookup-proof`,
check `lock_sha256`, `gallina_sha256`, `checked_claims` and `kernel_assumptions`.
All should match the first report. If the original lock still fails, make
sure the tools and bundle come from the same build.
