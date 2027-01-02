# Find the first matching byte

In the sorted list `[3, 8, 8]`, the first place you could insert either
6 or 8 is index 1. Only 8 is already there. How can you tell the difference?

In the offline reference, search for
`module:Sequences.Search sig:"(in Span<byte>, byte) -> usize" effect:reads`.
You get three operations. Add `requires:forall` to find the two that need
sorted keys. `BinarySearch` returns the first match or the list length
on a miss. `LowerBound` always returns the insertion point.

| Query | BinarySearch | LowerBound | What the caller knows |
| --- | --- | --- | --- |
| 8 | 1 | 1 | Index 1 holds the first 8. |
| 6 | 3 | 1 | Insert 6 between 3 and 8. |

Open the [calling package](math-packages/settings/Lookup.hf)
and look at the last guarantee of `FirstMatch`. Every key before the
result must be strictly smaller. The [workspace](../holdfast-workspace.toml)
connects this example to the [standard library search operations](../stdlib/sequences/byte-sequences/Search.hf).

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

Stay in `my-tools` for the remaining commands. Open `reference/index.html`
for the library reference. Edit only the files under `lesson`. You can
repeat `new` with another directory for a fresh copy.

## Run both checks

```console
python -I tools/starter.py build-package lesson lesson/examples/settings.lock.json
python -I tools/starter.py test-package lesson/lookup.cases.toml
```

Save this first test report for comparison after recovery. Check both cases.

- `duplicate-and-miss` runs the [native test](lookup.c) at two optimization
  levels. Expect `First 8 at index 1. Missing 6 inserts at index 1. Bytes unchanged.`
- `lookup-proof` checks the source contracts with Rocq. Look for
  `source-verified` and an empty `kernel_assumptions` list.

## Break and repair the caller

To see the error before you save, configure your Linux or WSL editor to
start this language server in the installation directory over standard
input and output.

```console
python3 -I tools/starter.py lsp lesson lesson/examples/settings.lock.json
```

In `lesson/examples/math-packages/settings/Lookup.hf`, find `Locate` and remove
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
Save the file with its original line endings. Run just the repaired proof.
The test uses the original `lesson/examples/settings.lock.json`.

```console
python -I tools/starter.py test-package lesson/lookup.cases.toml --case lookup-proof
```

## Change a guarantee without changing the code

In `lesson/stdlib/sequences/byte-sequences/Search.hf`, remove this guarantee
from [`LowerBound`](../stdlib/sequences/byte-sequences/Search.hf).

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
Rerun the `lookup-proof` case. The `stale package lock` message means the
search module changed. Checking stopped before the caller proof.
Repeat the two commands for `edited.lock.json`. The new lock matches the
edited module. Now the checker points to the caller's first remaining
reference to the old name, `Search.LowerBound`.

## Recover offline

Create a fresh working directory with the original lock. Run both checks there.

```console
python -I tools/starter.py new recovered
python -I tools/starter.py build-package recovered recovered/examples/settings.lock.json
python -I tools/starter.py test-package recovered/lookup.cases.toml
```

Compare the two test reports by case name. For `duplicate-and-miss`, check
`observations.stdout` and the results at `-O0` and `-O2`. For `lookup-proof`,
check `lock_sha256`, `gallina_sha256`, `checked_claims` and `kernel_assumptions`.
All should match the first report. If the original lock still fails, make
sure the tools and bundle come from the same build.
