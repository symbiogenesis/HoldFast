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

## Finite mathematical modules

[Finite contracts](../../tools/toolchain/finite_contracts.py) take one HoldFast
source and an optional ordered chain of clients. Each client imports its
immediate predecessor. The API `finite_contracts(source, *clients)` uses
the surface parser and returns one proof unit, its module name and its
theorem names. Every input contributes its own source digest. Only the
compiler supplies proof-language syntax. The input contains typed expressions
and named proof operations.

The caller must check the expected theorem inventory, replay the complete
unit, inspect the assumptions of every theorem and run the independent kernel
checker. Translation alone gives no proof verdict. The surface parser,
elaboration, mathematical library mapping and interpretation of external
data remain trusted. [Positive and negative controls](../../tools/tests/test_holdfast_finite_contracts.py)

### Data and decisions

The fragment has public aliases, records with positional constructors,
definitions and theorems. Its mathematical `Nat` uses unbounded binary
naturals. `Subtract` truncates at zero. `Equal`, `Less` and `AtMost` compute
Booleans. Propositional comparisons, conjunction, disjunction, negation,
implication and equivalence occur in `Prop`. An `Arrow<A, B>` maps `A` to
`B`. A type parameter may precede the values that depend on it.

`Every` and `Any` quantify over list members. `Decide` builds a constructive
decision for a supported proposition. Unsupported decisions fail replay.
The proof of a Boolean characterization can use `Decision` when its
parameters match the method's inputs in order and name.

```hf
module Capacity;
public record Entry(Nat used, Nat limit);
public definition Prop fits(List<Entry> xs) =>
    Every(xs, (Entry x) => x.used <= x.limit);
public definition bool check(List<Entry> xs) => Decide(fits(xs));
public theorem accepts(List<Entry> xs)
    ensures check(xs) == true <==> fits(xs)
    proof by Decision(check);
```

### Enumeration and proof operations

Lists support constructors, map, concatenation, filter, left and right
folds, membership and uniqueness. `Through(n)` includes both zero and
`n`. `Product(xs, choices)` enumerates one choice per member in order,
including the empty tuple for an empty input. `BitVectors(n)` enumerates
exactly the Boolean lists of length `n`. `OneBasedBit` takes a positive
index and defaults to false beyond the list. Callers must check numbering
separately. No implicit bound limits the Cartesian product. Check concrete
replay budgets before enumerating.

Theorems use a single `ensures` clause and `proof by` expression.
`Steps` composes operations. `Given`, `Unpack`, `Keep` and `Prove` introduce
hypotheses. `By` supplies a proof term, `Use` applies a lemma and `Both`
checks the two children independently. `Branch`, `OptionCases` and `Either`
require both cases. `InductList` and `InductNat` require a base case and a
step with its induction hypothesis. `Arithmetic` checks linear arithmetic
and `Evaluate` checks closed computations. All operations must produce
terms accepted by the kernel. This fragment does not claim a correspondence
to a machine representation or to a foreign implementation.
