<!-- description: Compare checked HoldFast signatures, references and retained C11 lowering across two revisions. -->

# Compare compiler facts

Use [`inspect-diff`](#compare-checked-sources) to find changes to a pure
module's signatures or dependencies. Use [`diff-lowering`](#compare-retained-lowerings)
to compare generated C and the records that connect it to the source.
Both commands exit zero on a successful comparison, even when they find
differences. Inspect the `changes` array for the result.

## Compare checked sources

Run `python tools/run.py holdfast inspect-diff BASE.hf HEAD.hf` with two
revisions of the same pure module. The command checks both files with the
current [inspection producer](tooling-protocols.md#pure-development-snapshot-increment)
and emits a schema-1 JSON report. The report records both source and snapshot
digests, the common producer version, configuration and target, and the module.
[Report schema](../../tools/toolchain/inspection_diff.schema.json)

The checker matches declarations by kind and name. For a changed signature
it shows parameter names and order in each revision where the declaration
exists. For an added or removed dependency it shows the resolved declaration
and all use sites in the revision that contains the dependency. Spans are
half-open UTF-8 byte ranges. Moving a use or adding another use of an
existing dependency leaves the comparison unchanged. The report also
ignores trivia and local bindings.

An empty `changes` array means these selected facts agree. Body behavior,
constant values, imports, proofs and target facts are outside this comparison.
The command leaves both inputs unchanged. If either input is unavailable,
incomplete or stale, the modules differ in name or the report exceeds its
size limit, the command exits nonzero with a diagnostic and no report.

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
and a nonzero exit without a report.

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
