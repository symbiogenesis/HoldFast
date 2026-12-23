# Suggest an imported lemma

[This Python example](suggest.py) looks for a public lemma or theorem whose
conclusion matches a missing [calculation step](../../docs/language/reference.md#calculational-proofs).
It uses only the standard library and the JSON on standard input. It never opens
package files or imports the compiler. Use the [project Python](../../tools/pyproject.toml)
from the repository root, or copy the script into an empty directory.

```console
python -I examples/proof-suggestions/suggest.py
```

## Request

Send one UTF-8 JSON object of at most 1 MiB, then close standard input.

| Field | Value |
| --- | --- |
| `schema` | Integer 1 |
| `producer` | Nonempty producer version from the [mathematical inspection](../../tools/toolchain/math_inspection.schema.json) binding |
| `snapshot` | The binding's `snapshot_sha256` |
| `probe` | Shared fields of a [locked proof probe](../../docs/tooling/lsp-prototype.md#locked-package-proof-attempts) for the opened hole, omitting the candidates' `results` and editor version |
| `laws` | Imported public laws in search order |

Each law supplies the import `alias`, the public inspection `declaration` and
arrays of `requires` and `ensures` expressions without clause keywords. The
host checks the lock and supplies only the public interface. Omit the source
of the previous justification and all provider bodies.

For the [slice example](../math-packages/slices/v1/Slices.hf), the probe
displays `Eq(bool, <(+(start, offset), limit), true)`. Matching the conclusion
`a + b < c` binds `a` to `start`, `b` to `offset` and `c` to `limit`. A lemma
with parameters in the order `a, c, b` therefore takes the arguments
`start, limit, offset`.

The first match wins. Each parameter must be a plain `Nat` and must occur
in the conclusion. Repeated occurrences must bind the same local `Nat` name
from the displayed context. The matcher handles `<`, `<=`, `>` and `>=`
between identifiers or decimal literals, with at most one `+`, `-` or `*`
on each side. It relies on the probe's displayed syntax. A different display
can leave a goal unmatched.

## Reply and checking

The reply has `schema` 1, `requestHash` over the exact request bytes,
`candidate` for the proposed application and `candidateHash` over its UTF-8
bytes. Both hashes are lowercase SHA-256 hex. If no law matches, both
candidate fields are null. An unsupported schema or oversized request
exits with a nonzero status and no reply.

A match makes no claim about the premises. Follow the
[suggestion protocol](../../docs/tooling/tooling-protocols.md#independent-proof-suggestions)
to check freshness and try the application against the same hole in memory.
The hashes identify the exchange. Only an explicit edit, a fresh lock and
independent [proof replay](../../docs/assurance/workflow-contract.md#proof-search-and-replay-under-change)
can close the obligation.
