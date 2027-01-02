<!-- seo-title: HoldFast mutation testing -->
<!-- description: Change one operation in a checked HoldFast function, replay its proofs and tests, and inspect surviving edits and Rocq witnesses. -->

# Mutation testing

Which mistakes would your proofs and tests catch? Run the mutation cases
in the [example suite](../../holdfast.tests.toml) from the repository root
with the [native tools](../../tools/README.md#native-tooling) installed.

```console
python tools/run.py holdfast test --mutation
```

[Send](../../examples/testing/dispatch/Dispatch.hf) promises that sending implies
the connection is online. The first edit sends when offline. The checker
rejects it at the postcondition. The second edit sends whenever online,
even with an empty queue. The postcondition still holds. The `unready`
test catches the change at `Send(true, false)`.

## Choose edits

Add a `mutation` case to a schema-2 [test suite](testing.md). This case
tries two edits independently against the original source.

```toml
[[case]]
name = "change-dispatch"
kind = "mutation"
source = "examples/testing/dispatch/Dispatch.hf"
function = "Send"
tests = ["unready", "truth-table", "transport"]
edits = [
    { before = "false", after = "true" },
    { before = "ready", after = "true", occurrence = 1 },
]
```

Select a top-level function or definition in one standalone file.
`tests` names unit, property or integration cases for the same source,
in execution order. Omit it to use every such case in manifest order.
If the file has no runtime cases, the checker and proof replay run alone.

Supply 1 to 64 distinct edits. Each changes one identifier, Boolean,
decimal integer or binary operator. The optional `occurrence` counts
eligible matches from one in source order. A missing match fails selection.
The [runner](../../tools/toolchain/suite_mutation.py) reads the checked
body, skipping the signature, contracts, proof statements, assignment targets
and comments. It visits ordinary expressions, arguments, initializers,
returns, branches and while conditions. Eligible operands have a known
Boolean, natural or fixed-width integer representation. Binary operators
can change within each group below.

| Group | Possible replacements |
| --- | --- |
| Equality | `==`, `!=` |
| Ordering | `<`, `<=`, `>`, `>=` |
| Addition and subtraction | `+`, `-` |
| Multiplication and division | `*`, `/`, `%` |
| Logic | `&&`, `\|\|` |

For automatic selection, replace `edits` with `limit = 8`. Omit both
fields for up to 16 edits. The limit accepts integers from 1 to 64.
The runner tries sites in byte order, flips Boolean literals, substitutes
Boolean constants for names and changes numbers to zero or one. It swaps
comparisons at the boundary and changes arithmetic or logical operators.
The limit counts edits, including invalid ones. A campaign with no eligible
edits fails.

## Read the results

The [proof policy](tooling-protocols.md#proof-aware-mutation-checks)
requires a passing baseline. The checker validates the original source,
Rocq and `rocqchk` replay the emitted unit with the proof cache disabled,
and the selected runtime cases must pass. The runner refuses solver assumptions.
Each edit starts from the same bytes in memory and repeats these checks,
stopping at the first decisive result.

| Status | Meaning |
| --- | --- |
| `killed` | A proof, contract, refinement, loan or resource check rejected the change, or a runtime case detected it. Inspect `detection` and the diagnostic or test details. |
| `equivalent` | Rocq proved equality of the two Boolean results for every input and the selected runtime checks passed. |
| `survived` | All checks passed and no equivalence proof was established. Review the requirement and add a distinguishing test or theorem if needed. |
| `invalid` | The edited program failed before a relevant obligation, for example because of incompatible types. |
| `inconclusive` | A tool failed, the budget expired, an assumption remained or an obligation was unknown. |

The case passes only when every edit is killed or proved equivalent.
The report identifies each baseline declaration and half-open UTF-8 byte
range, the original representation, the replacement and the digest of
the resulting source. Line and column numbers start at one.

For a Boolean result with up to four Boolean arguments, the runner can
ask Rocq to prove a difference at a concrete input or equality by complete
case analysis. This requires a statically evaluable, nongeneric definition
or a function with `~> none`, without preconditions or grades.
A checked difference explains a survivor when no selected requirement
distinguishes the results. Equality covers the emitted Boolean result.
Native behavior and requirements outside that observation need separate
evidence. The [locked dispatch trial](tooling-protocols.md#replaying-the-dispatch-trial)
shows how an importing client can miss a changed result.
