# Find the first matching byte

The sorted keys are `3, 8, 8`. Index 0 holds the first key. How can a caller
tell a match from a gap when both have the same insertion point?

In the offline reference, choose **Look up a key**. Compare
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

## Run both checks

Use the HoldFast development tools that built this bundle. Run commands
from their checkout. On Linux replace `python` with `python3`. On Windows
the native tools run inside WSL.

Copy the bundle's entire `artifacts/examples` folder to a new
`out/lesson` directory. Check that `out/lesson/settings.lock.json`
and [lookup.cases.toml](lookup.cases.toml) sit together.

```console
python tools/run.py holdfast-parser build-package out/lesson/math-packages out/lesson/settings.lock.json
python tools/run.py holdfast-parser test-package out/lesson/lookup.cases.toml
```

The [native test](lookup.c) runs the search twice at different optimization
levels. Expect `First 8 at index 1. Missing 6 inserts at index 1. Bytes unchanged.`
The `lookup-proof` case checks the source contracts with Rocq. Look for
`source-verified` and an empty `kernel_assumptions` list. Save this first
test report for comparison after recovery.

## Break and repair the caller

In your copy of `math-packages/settings/v1/Lookup.hf`, go to `Locate`.
Remove only this line and save.

```hf
    requires (forall (usize i, usize j) when i <= j < keys.Length => keys[i] <= keys[j])
```

The original lock still describes the working program. Keep it and make
a second lock for the edited program.

```console
python tools/run.py holdfast-parser lock-package out/lesson/math-packages settings v1 --output out/lesson/edited.lock.json
python tools/run.py holdfast-parser build-package out/lesson/math-packages out/lesson/edited.lock.json --explain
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
python tools/run.py holdfast-parser test-package out/lesson/lookup.cases.toml --case lookup-proof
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

Copy the original bundle's `artifacts/examples` folder to a fresh
`out/recovered` directory. Keep its original lock. Run both checks there.

```console
python tools/run.py holdfast-parser build-package out/recovered/math-packages out/recovered/settings.lock.json
python tools/run.py holdfast-parser test-package out/recovered/lookup.cases.toml
```

Compare the two test reports by case name. For `duplicate-and-miss`, check
`observations.stdout` and the results at `-O0` and `-O2`. For `lookup-proof`,
check `lock_sha256`, `gallina_sha256`, `checked_claims` and `kernel_assumptions`.
All should match the first report. If the original lock still fails, make
sure the tools and bundle come from the same build.
