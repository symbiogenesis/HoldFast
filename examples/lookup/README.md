# Find the first matching byte

In the sorted list `[3, 8, 8]`, the first place you could insert either
6 or 8 is index 1. Only 8 is already there. How can you tell the difference?

The native test checks these bytes. A proof explains why a match at
the insertion point is the **first** match. You'll change one guarantee
and see the test pass while the caller loses its proof.

## Try it from a checkout

With the native tools set up, run these commands from the repository root.
Use `python3` on Linux or in WSL. Pick a fresh output directory.

```console
python tools/run.py holdfast-parser build-reference out/library
python tools/run.py holdfast test out/library --list
python tools/run.py holdfast test out/library
python tools/run.py holdfast verify out/library
```

Open `out/library/reference/index.html` to explore the search operations.
For the full offline exercise, start with a proof-replayed bundle and
[install the starter](#install-the-starter).

## Choose a search operation

In the offline reference, search for
`module:Sequences.Search sig:"(in Span<byte>, byte) -> usize" effect:reads`.
You get three operations. Add `requires:forall` to find the two that need
sorted keys. Remove the filter to bring back `Find`, which can scan
unsorted keys. For sorted keys, `BinarySearch` returns the first match or
the list length on a miss. `LowerBound` always returns the insertion point.

| Query | BinarySearch | LowerBound | What the caller knows |
| --- | --- | --- | --- |
| 8 | 1 | 1 | Index 1 holds the first 8. |
| 6 | 3 | 1 | Insert 6 between 3 and 8. |

Open the [calling package](../library-clients/settings/Lookup.hf)
and look at the last guarantee of `FirstMatch`. Every key before the
result must be strictly smaller. The [workspace](../../holdfast-workspace.toml)
connects this example to the [standard library search operations](../../stdlib/sequences/byte-sequences/Search.hf).

## Install the starter

Use a bundle whose producer has replayed the proofs. The starter runs
offline and needs the same tools the producer used.

- Install the Python and uv versions in `artifacts/tools/pyproject.toml`
  and have the cached wheels ready.
- Provide a C11 compiler, both locked opam switches and the pinned Menhir
  generator or its cached source archive.
- On Linux use `python3` in place of `python`. On Windows, install Python
  on the host and set up the native tools for root in the default WSL
  guest. The tools' paths and binary digests must match the lock.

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

The first `verify` checks the installed files. Stay in `my-tools` for the
remaining commands. Open `reference/index.html` to [choose a search operation](#choose-a-search-operation).
Edit only the files under `lesson`. You can repeat `new` with another
directory for a fresh copy.

## Run both checks

`new` puts a test suite in `lesson/holdfast.tests.toml` alongside the
workspace. Pass the directory to `holdfast test` to run the suite.

```console
python -I tools/starter.py build-package lesson lesson/examples/settings.lock.json
python -I tools/starter.py holdfast test lesson --format json
```

Save this first test report for comparison after recovery. Check both cases.

- `duplicate-and-miss` runs the [native test](lookup.c) against the compiled
  search functions at `-O0` and `-O2`. Expect
  `First 8 at index 1. Missing 6 inserts at index 1. Bytes unchanged.`
- `lookup-proof` checks the settings package and its dependencies with Rocq.
  Look for `source-verified` and an empty `kernel_assumptions` list.

## Break and repair the caller

To see the error before you save, configure your Linux or WSL editor to
start this language server in the installation directory over standard
input and output.

```console
python3 -I tools/starter.py lsp lesson lesson/examples/settings.lock.json
```

In `lesson/examples/library-clients/settings/Lookup.hf`, find `Locate` and remove
only this line from that function.

```hf
    requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])
```

The editor should point to the call in `Locate` and show that
`Sequences.Search` requires sorted keys. Save the edit. Keep the original
lock so you can restore the working program. Make a second lock for the edit.

```console
python -I tools/starter.py lock-package lesson settings v1 --output lesson/edited.lock.json
python -I tools/starter.py build-package lesson lesson/edited.lock.json --explain
```

The build should fail. Use the two locations in the explanation to
inspect the call and the requirement in your editor.

- `Settings.Lookup:71:12` points to `return Search.LowerBound(in keys, query);`.
  The remaining premise allows reads. It says nothing about key order.
- After `Unproved precondition`, `Sequences.Search:9:5` shows the exact
  requirement on `LowerBound`. For any two in-range indices `i <= j`, the
  earlier key must be at most the later one. Equal keys are allowed.

Put the missing line back in `Locate` just below `requires keys.CanRead`.
Save the file with its original line endings. Use `holdfast verify` to
rerun only the proof against the original `lesson/examples/settings.lock.json`.

```console
python -I tools/starter.py holdfast verify lesson
```

## Change a guarantee without changing the code

In `lesson/stdlib/sequences/byte-sequences/Search.hf`, remove this guarantee
from [`LowerBound`](../../stdlib/sequences/byte-sequences/Search.hf).

```hf
    ensures (forall (usize i) when 0usize <= i < result => keys[i] < key)
```

Run the native test by itself. It compiles the edited search module
directly and should still pass. Then check the caller with a new lock.

```console
python -I tools/starter.py holdfast test lesson --integration
python -I tools/starter.py lock-package lesson settings v1 --output lesson/edited.lock.json
python -I tools/starter.py build-package lesson lesson/edited.lock.json --explain
```

The build should report `Unproved postcondition` at `Settings.Lookup:29:5`.
For query 8, the remaining guarantees allow either index 1 or index 2.
The strict inequality excludes index 2 because the preceding key is
already 8. `FirstMatch` needs that proof even though the native search
still finds the first 8. Restore the provider line before the next change.

## Try a dependency change

In the copied search module, replace `LowerBound` with `NewCut` throughout.
Run `python -I tools/starter.py holdfast verify lesson` again.
The `stale package lock` message means the search module changed.
Checking stopped before the caller proof.
Repeat the two commands for `edited.lock.json`. The new lock matches the
edited module. Now the checker points to the caller's first remaining
reference to the old name, `Search.LowerBound`.

## Recover offline

Create a fresh working directory with the original lock. Run both checks there.

```console
python -I tools/starter.py new recovered
python -I tools/starter.py build-package recovered recovered/examples/settings.lock.json
python -I tools/starter.py holdfast test recovered --format json
```

The `target` path and case timings will differ. Compare `target_sha256`
and both cases by name. For `duplicate-and-miss`, check
`observations.stdout` and the results at `-O0` and `-O2`. For `lookup-proof`,
check `lock_sha256`, `gallina_sha256`, `checked_claims` and `kernel_assumptions`.
All should match the first report. If the original lock still fails, make
sure the tools and bundle come from the same build.
