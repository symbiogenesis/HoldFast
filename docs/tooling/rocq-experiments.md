<!-- description: Try reading packet bytes, recovering from a failed proof step and substituting under a binder in an isolated Rocq environment for HoldFast. -->

# Isolated Rocq experiments

Use the [interactive proof harness](agent-proof-playbook.md#retrying-a-rocq-proof)
for routine edits and [profiling](agent-proof-playbook.md#timing-a-proof)
to locate expensive steps. The following comparisons use a disposable opam
switch and private scratch directories. Keep them outside the
[qualified environment](../../tools/README.md#native-tooling), proof
caches and release evidence. See the [licenses and distribution boundaries](../../THIRD-PARTY.md#optional-rocq-diagnostics).

## Prepare the comparison

In Linux or WSL, import the [Rocq switch lock](../../tools/opam/rocq.lock)
into a fresh switch in a separate opam root. Select that root and switch
with `OPAMROOT` and `OPAMSWITCH` for the following commands. The first
installation can rebuild the Rocq runtime with `memprof-limits`.

```sh
opam pin add -n rocq-read-file 'git+https://github.com/theorem-labs/rocq-read-file.git#4549a0691ae4168e22d39142995400522c04ef54'
opam pin add -n rocq-mcp-evolve 'git+https://github.com/LLM4Rocq/rocq-mcp-evolve.git#e21543c32252b3026c69c862c5e49ad11b345df8'
opam install rocq-read-file rocq-mcp-evolve
opam repository add rocq-released https://rocq-prover.org/opam/released --rank=-1
opam pin add -n rocq-sulfur 'git+https://github.com/TheoWinterhalter/rocq-sulfur.git#234fbc56a818bbef4ef5ffb4db63bfbffc56fd1c'
opam install rocq-equations.1.3.2+9.3 rocq-sulfur
```

## Read packet bytes

Copy [the packet source](../../examples/first_slice.hf) to `source.hf`
in an empty directory. Save this probe as `Direct.v` beside it and run
`opam exec -- rocq c -q Direct.v`.

```coq
From ReadFile Require Import ReadFile NestedArray.
Open Scope uint63_scope.
ReadFileBytes "source.hf" As packet.
Goal PArray.length packet = 20787. Proof. reflexivity. Qed.
Goal packet.[0] = Byte.x2f. Proof. reflexivity. Qed.
```

Replace the first byte in the scratch copy without changing the file
length, then compile again. The first goal should pass and the second
must fail. These checks cover length and a sentinel byte only.
Measure import cost separately from the goals. Compare with a definition
using the same bytes and the [packet list encoder](../../tools/toolchain/packet_source_core.py#_byte_term).
The array has a different type from the list of naturals that the packet
proofs consume. Replacing the list would require a checked conversion,
review under the [kernel profile](../../tools/toolchain/solver_ledger.py)
and binding both input bytes and plugin identity into the
[compilation cache](../../tools/toolchain/rocq_cache.py).

## Try a proof after a failed step

In an empty directory, create `Trial.v` with this single statement.

```coq
Theorem t2 : forall n : nat, n + 0 = n.
```

Launch `opam exec -- rocq-mcp-evolve` with `ROCQ_PROJECT_ROOT` and `ROCQ_WORKDIR`
pointing at the directory, `ROCQ_PRELOAD=0` and
`ROCQ_ENABLE_TOOLS=open,step,rollback,state,try`. Use a local MCP client
to initialize the server and make these calls in order.

| Tool | Arguments | Check |
| --- | --- | --- |
| `open` | `{"file":"Trial.v","theorem":"t2"}` | One goal |
| `step` | `{"text":"intros n. reflexivity."}` | One sentence committed and the next failed |
| `rollback` | `{"count":1}` | Zero committed sentences |
| `state` | `{}` | Original quantified goal |
| `try` | `{"candidates":["intros n. reflexivity.","Proof. intros n. induction n. reflexivity. simpl. rewrite IHn. reflexivity."]}` | Second candidate committed and proof complete |

Read the actual goals and error text. A failed tactic can return
`isError=false`, and a committed candidate can leave goals open.
Inspect `candidate.v` for the exact statement and a proof ending in `Qed.`.
Independently check the statement, assumptions and cold `rocqchk` replay
in the [original proof environment](agent-proof-playbook.md).

## Substitute through a binder

Save the following as `Binder.v` and run `opam exec -- rocq c -q Binder.v`.
The substitution is lifted under the binder in the body only. Check that
Rocq reports the lemma closed under the global context.

```coq
From Sulfur Require Import All.

Sulfur Syntax expr :=
| literal : nat -> expr
| let_in : expr -> (expr -> expr) -> expr.

Lemma substitute_let : forall s value body,
  substitute s (let_in value body) =
  let_in (substitute s value) (substitute (up_subst s) body).
Proof. intros. ssimpl. reflexivity. Qed.
Print Assumptions substitute_let.
```

Sulfur generates its own syntax. Extending this result to the
[graded core](../../tools/rocq/graded_core_meta_subst_helpers.v) requires
a correspondence proof for that syntax and its substitution operation.
