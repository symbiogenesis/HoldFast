<!-- description: Compare checked HoldFast signatures and resolved references across two source revisions. -->

# Compare compiler facts

## Compare checked sources

Run `python tools/run.py holdfast inspect-diff BASE.hf HEAD.hf` with two
revisions of the same pure module. The command checks both files with the
current [inspection producer](tooling-protocols.md#pure-development-snapshot-increment)
and emits a schema-1 JSON report. The report records both source and snapshot
digests, the common producer version, configuration and target, and the module.
[Report schema](../../tools/toolchain/inspection_diff.schema.json)

Declarations are matched by kind and name within the module. Each change gives
the signature, including named parameters and their order, on the sides where
the declaration exists. An added or removed dependency names the resolved
module declaration and lists the relevant use spans on the side where that edge
exists. Spans are half-open UTF-8 byte ranges in the indicated source. Multiple
uses supply evidence for one dependency edge. The report ignores changed
coordinates, trivia, local bindings and the number of uses of existing edges.

An empty `changes` array means these selected facts agree. Body behavior,
constant values, imports, proofs and target facts are outside this comparison.
Both changed and empty checked reports exit zero. Unavailable or incomplete
inputs, mismatched modules, stale inputs or oversized reports exit nonzero
with a diagnostic and no report. The command reads both files without writes.

The [derived compiler facts contract](tooling-protocols.md#derived-compiler-facts)
defines package rule evaluation and explanations.
[Cinch relational metaprogramming](https://cinch.systems/reference/14-staging-and-macros/)
