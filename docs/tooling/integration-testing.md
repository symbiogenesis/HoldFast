<!-- description: Link HoldFast and C test providers, pin checked claims, and test diagnostics by source fragment. -->

# Integration, proof and rejection cases

Run these cases from the repository root with the
[native tools](../../tools/README.md#native-tooling). On Linux and in WSL,
use `python3`. To inspect the exact inputs and results, add `--format json`.

```console
python tools/run.py holdfast test --integration
python tools/run.py holdfast test --reject
python tools/run.py holdfast verify
```

The examples below use schema 2. Existing [schema-1 manifests](tooling-protocols.md#package-owned-acceptance-cases)
use `native` for `integration` and `replay` for `proof`. Both use `reject`.
All paths resolve inside the manifest directory.

## Exercise a client across a link boundary

The dispatch client calls the lowered decision function, then hands
the result to a separate C transport. The client checks the number
of deliveries after each call.

```toml
[[case]]
name = "transport"
kind = "integration"
source = "examples/testing/dispatch/Dispatch.hf"
harness = "examples/testing/dispatch/client.c"
providers = ["examples/testing/dispatch/transport.c"]
expected_trace = ["offline", "waiting", "delivered-once"]
expected_stdout = ""
timeout_seconds = 10
```

The compiler appends the harness to the lowered module so it can call
generated functions directly. Each provider compiles as a separate C11
translation unit. Include up to 16 distinct provider entries, or leave out
`providers` for a single unit. Use a path for C. For another HoldFast
module, supply a C adapter that exports the operations the client needs.
The adapter shares the translation unit with its own lowered module, so
its exported functions can call that module's internal functions.

```toml
providers = ["wire.c", { source = "clock.hf", adapter = "adapter.c" }]
```

For example, if the clock defines `Ready(bool busy)`, its adapter can
expose the decision across the C boundary.

```c
_Bool read_clock(_Bool busy) { return Ready(busy); }
```

Declare the corresponding prototype in the caller. The
[integration test](../../tools/tests/test_holdfast_package_cases.py#_integration)
links both providers, exercises the call chain and checks that changing
any provider input selects the case again. Provider modules must support
standalone synchronous lowering. The report records each source digest,
the translation unit digest, and any adapter digest and lowering receipt
in provider order.

The runner builds and runs at `-O0` and `-O2` in a temporary directory.
Each run must exit zero, satisfy every [required observation](tooling-protocols.md#required-native-observations)
and agree on observation counts and UTF-8 standard output. Supply
`expected_stdout` for an independent comparison, including line endings.
An empty string requires silence. The execution timeout per build defaults
to 60 seconds and accepts integers from 1 to 300.

Use `expected_trace` when event order or repetition matters. Each successful
`holdfast_expect` contributes one label. The sequence must match exactly,
including repeated labels. The runner reports the first differing event
and records the SHA-256 of each successful sequence encoded as canonical
JSON. A trace contains one to 1,024 labels with up to 64 distinct names.
If you also declare `required_observations`, the sets of names must agree.

Run only trusted packages. Harnesses and adapters execute with the caller's
permissions. Keep fixtures deterministic and self-contained. The
[affected selector](tooling-protocols.md#selecting-affected-checks-proofs-and-tests)
reruns cases with preprocessor directives. During mutation testing a failed
observation or nonzero harness exit detects a change. A failed build, signal
or timeout leaves execution inconclusive. The mutation build allows a
newly unused parameter or local to compile with a warning.

## Require specific proof obligations

A replay can still succeed if an edit deletes the theorem of interest.
Use `required_claims` to require one to 64 distinct, module-qualified
public declarations with at least one `ensures` clause.

```toml
[[case]]
name = "inverse"
kind = "proof"
source = "stdlib/math/arithmetic/Arithmetic.hf"
required_claims = ["Math.Arithmetic.Offset", "Math.Arithmetic.RecoverOffset"]
```

This checks the [arithmetic module](../../stdlib/math/arithmetic/Arithmetic.hf).
A locked package can use `workspace` and `lock` in place of `source`.
Add [production_lock](tooling-protocols.md#locked-client-isolation) to
compare the production package with its projection from the client build.
Replay still checks the entire module or closure, including the kernel
assumption audit. A required declaration must resolve uniquely, have its
proof exports in the audit and pass the empty caller domain check.

To guard against weakened statements, review the
[checked statement](authoring-tools.md#reviewing-a-checked-statement) and
copy its approved digest from the JSON result into an optional
`claim_sha256` table. Quote each fully qualified key. Every pin must name
a required claim. Only the claims you pin require matching digests.

```toml
[case.claim_sha256]
"Math.Arithmetic.Offset" = "<64 lowercase hexadecimal digits>"
```

The digest covers the displayed statement graph including transparent
helpers. A change to a proof term can keep the same digest. An unsupported
statement or missing export fails the case. The digest alone cannot
establish that the statement captures the intended requirement.

## Pin a diagnostic to source text

The [overlapping call](../../examples/testing/copy-service/Overlapping.hf)
passes a shared slice and a mutable slice that both cover byte one.

```toml
[[case]]
name = "overlapping-loans"
kind = "reject"
source = "examples/testing/copy-service/Overlapping.hf"
diagnostic = { kind = "type", at = "in src, ref dst", rule = "loan.span-argument-disjointness", related = ["in src", "ref dst"] }
```

Use either `line` and `column` or `at`. The diagnostic must start exactly
at the first character of the specified fragment. The fragment must occur
once in the failing source, counting comments and overlapping occurrences.
This keeps a case stable when preceding lines move. In a locked case,
include `module` when using `at`. The report gives the resolved one-based
line and Unicode code point column.

The optional `related` list compares one to 64 additional source spans by
exact text in checker order. Here it requires both arguments. Combine this
with a [checker rule](tooling-protocols.md#diagnostic-rules-for-rejection-cases),
a named `clause` or `message_contains` as needed. Checking the program
successfully, rejecting at another location or reporting an unrelated
error fails the case.
