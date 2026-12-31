<!-- seo-title: HoldFast contracts over lists of arbitrary length -->
<!-- description: Lift checked HoldFast predicates to list invariants, membership equivalence and Boolean fold summaries. -->

# Hosted collection contracts

[Collection proofs](../../tools/toolchain/hosted_collections.py) lift properties
of [pure HoldFast functions](pure-prototype.md#source-fragment) to lists of
arbitrary length. The compiler checks the callback signatures and emits
induction proofs. A caller must replay the translation, scalar laws and
collection proofs together, check every theorem and reject extra assumptions.
[Independent replay tests](../../tools/tests/test_holdfast_hosted_collections.py)

`collection_proofs` takes checked source, a nonempty tuple of contracts and
the names of the source unit, scalar property unit, scalar property module
and new proof module. Each contract names the resulting theorem first.
Each scalar law must be proved universally against that same source.
The generated proof checks the exact law by definitional equality, so
an unrelated theorem with the same arguments cannot discharge the premise.

## Filter coverage

`FilterCoverage(name, accept, law)` concerns a list of distinct items,
another list of keys and a Boolean predicate that tests key membership.
The acceptance function reads a flag, item count, key count and number of
items passing this test. Both functions take `(bool, Nat, Nat, Nat)`
and return `bool`. The law must establish the following implication.

```hf
public bool Counts(bool ok, Nat items, Nat keys, Nat hits)
    => !Ready(ok, items, keys, hits) || (ok && items == keys && items == hits);
```

Acceptance implies a true flag and equivalent membership in both lists
for every element type. Key uniqueness is unnecessary. Filtering preserves
the whole item list, and distinct items already account for all key slots.

## Fold invariant

`FoldInvariant(name, step, allowed, invariant, law)` covers a left fold.
The accumulator can be a natural number or Boolean. The allowed predicate
accepts one through eight natural or Boolean event fields. The step accepts
the accumulator followed by the event fields and returns a new accumulator.
The invariant accepts the accumulator. The Boolean law takes the step inputs.

```hf
public bool Stable(Nat state, Nat n, bool active)
    => !Positive(state) || !Enabled(n, active) || Positive(Next(state, n, active));
```

If the invariant initially holds and every event is allowed, it still holds
after folding the step over the complete list.

## Boolean summary

`AnySummary(name, step, observe, expected)` relates a left fold over Booleans
to an independently specified observation. The step maps two Booleans to
a Boolean. Both observation functions return a natural number, given one
Boolean state and up to seven additional Boolean inputs. The observed fold
equals the expected result on the initial state OR any true list member.
Induction handles list length. Case analysis on the state, item and remaining
flags checks both the empty list and the inductive step.
