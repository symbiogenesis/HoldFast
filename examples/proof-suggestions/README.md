# Suggest an imported lemma

[`suggest.py`](suggest.py) looks for a public lemma or theorem that could
justify a missing [calculation step](../../docs/language/reference.md#calculational-proofs).
It reads JSON from standard input and uses only the Python standard library.
Run it from the repository root with the [pinned Python](../../tools/pyproject.toml).
Use `python3` on Linux or in WSL.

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

In [`SliceIndex`](../math-packages/slices/v1/Slices.hf), the missing step
is `start + offset < limit`. The probe displays it as
`Eq(bool, <(+(start, offset), limit), true)`. The conclusion of
[`OffsetBound`](../math-packages/common/v1/Common.hf) matches. The script
uses the lemma's parameter order to suggest
`Common.OffsetBound(start, limit, offset)`.

The script returns the first matching application of at most 4,096 UTF-8
bytes. Each parameter must be a plain `Nat` and must occur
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

The script matches conclusions only. Follow the
[suggestion protocol](../../docs/tooling/tooling-protocols.md#independent-proof-suggestions)
to check that the reply still applies, test the premises in memory and
replay the proof after accepting the edit.
