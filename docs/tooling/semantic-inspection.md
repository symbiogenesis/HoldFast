<!-- description: Compare checked HoldFast signatures, references and retained C11 lowering across two revisions. -->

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

## Compare retained lowerings

For each revision of a synchronous module, keep its source, the JSON from
`inspect-lowering --output` and the C from `lower-sync --output`.
[Export and verification commands](tooling-protocols.md#retained-lowering-snapshots)

```console
python tools/run.py holdfast-parser diff-lowering --base old.hf old.json old.c --head new.hf new.json new.c
```

This command works offline. It checks both sets of files independently.
Both must name the same module, producer, configuration and target. The
schema-1 JSON report binds each side to its own snapshot and artifact digests.
A failed check or a file that changes during comparison gives a diagnostic
and a nonzero exit without a report. Successful comparisons exit zero.

Each entry in `changes` gives the first difference in one view. For example,
changing the second argument of `Write(ref buf, 2u8)` inside `Update` can give a
path starting with `["functions", "Update", "body"]` and passing through
`"argument[1]"`. Changing the callee instead points to the `"function"` field
of a call expression. Look up the one-based C line and half-open source byte
span on each side. An absent side or an unavailable source origin is null.

| Path starts with | What the comparison checks |
| --- | --- |
| `functions` | Top-level C function bodies in name order. The path follows syntax nodes and fields or zero-based child numbers. |
| `declarations` | The rest of the C syntax tree in emission order, including prototypes, type definitions and helpers under preprocessor guards. |
| `executable_signatures` | Runtime names, ordered parameter names and representations, and result types. |
| `resolved_calls`, `two_phase_calls` | Caller and callee plus the recorded receiver details for two-phase calls. |
| `operation_receipts` | Enclosing declaration, HoldFast operation, C symbol and Rocq theorem. |
| `erased_proof_sites` | Declaration, kind and digest of the exact erased source bytes. |
| `pending_external_producers` | The first changed external evidence requirement by key. |

The C comparison skips comments and uses syntax and token spelling.
Receipt lists compare in recorded order, ignoring coordinates. An edit to
an erased assertion can therefore appear on its own while the C digests
stay identical. Whitespace within the assertion changes its erased source digest.
An empty list means the selected structures agree. The comparison establishes
no program equivalence, proof validity or deployed behavior. The command
refuses syntax comparisons deeper than 128 edges and reports above 256 KiB
in compact JSON.

[Lowering comparison](../../tools/toolchain/lowering_diff.py) ·
[Test cases](../../tools/tests/test_holdfast_lowering_diff.py) ·
[Cinch Core comparison](https://github.com/iand675/cinch/blob/main/reference/01-using-the-compiler.md#format-verification-and-diffing)
