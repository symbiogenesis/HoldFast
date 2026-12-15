# Find the first matching byte

The sorted keys are `3, 8, 8`. The first `8` is at index 1. The missing key
`6` would go at index 1 too. How can a caller tell the two answers apart?

In the offline reference, choose **Look up a key**. Compare
`Sequences.Search.BinarySearch` with `Sequences.Search.LowerBound`.
The search returns the length on a miss. The lower bound returns the
insertion point. Open the [calling package](math-packages/settings/v1/Lookup.hf)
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
`source-verified` and an empty `kernel_assumptions` list.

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
python tools/run.py holdfast-parser build-package out/lesson/math-packages out/lesson/edited.lock.json
```

The call to `Search.LowerBound` fails because the caller has lost its
evidence that the keys are sorted. Restore the original line and save
the original bytes, including line endings. Replay just the repaired case.

```console
python tools/run.py holdfast-parser test-package out/lesson/lookup.cases.toml --case lookup-proof
```

## Try a dependency change

In the copied [search module](math-packages/sequences/v1/Search.hf), replace
`LowerBound` with `NewCut` throughout. Run the last command again. The
original lock rejects the new provider. Repeat the two commands for
`edited.lock.json`. The new lock accepts the provider bytes, but the
caller still refers to `Search.LowerBound`.

For a clean recovery, copy the original bundle's `artifacts/examples`
to another empty directory. Use its path in the first two commands.
Compare the output and proof hashes with the first run.
