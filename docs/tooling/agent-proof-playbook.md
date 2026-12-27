<!-- description: Practical workflow for engineers and AI agents authoring HoldFast contracts, stateless proofs, and kernel-checked verifications. -->

# Agent and engineer proof-authoring playbook

HoldFast favors **local, stateless, kernel-checked proofs** over brittle
imperative tactic scripts. Both human authors and coding agents should follow
this loop when adding or repairing contracts and proofs.

For the assurance boundary and clean-room trust rules, see the
[threat model](../assurance/threat-model.md).

## 1. Authoring contracts and stateless proofs

Keep code, contracts, and proofs together in one `.hf` file:

1. **Try an empty `proof {}` first.** HoldFast's elaborator automatically
   runs bounded, stateless proof-producing engines before asking for manual
   steps:
   - `PropositionalPrechecker` for Boolean tautologies, forward chaining, and
     contradictions.
   - `FiniteDomainCaseProver` for exhaustive case splitting over Booleans and
     monomorphic nullary unions (with automatic convoy equality specialization
     and delegation of symbolic leaves to the arithmetic and propositional
     engines).
   - `NatDifferenceLogicProver`, `NatAffineProver`, `FixedWidthIntOrderProver`,
     and `NatModularProver` for arithmetic bounds and congruences.
   - [Slotted e-graphs](../extensions/proof-automation-kernel-diversity.md#slotted-e-graphs-for-binders)
     and congruence closure for equalities under binders.
2. **Use `calc` and `assert ... by ...` when a step needs structure.** Keep
   each intermediate step small and local so diffs stay readable and repairable.
   See [calculational proofs](../language/reference.md#calculational-proofs).
3. **Leave named holes (`?name`) during exploration.** Each hole reports its
   exact expected proposition and local hypotheses without blocking discovery
   of neighboring goals. Open holes still fail the build.
4. **Never silence a failure by weakening contracts or adding axioms.** Verify
   zero-axiom status on every proof you land.

## 2. Using the firewalled proof harness (MCP)

[proof_harness.py](../../tools/toolchain/proof_harness.py) exposes a clean-room
stdio MCP server (`holdfast-parser proof-harness --serve-mcp`) with seven tools
behind HoldFast's license, minimal-CIC, zero-axiom, statement-digest, and cold
`rocqchk` firewall:

| Tool | Use |
| --- | --- |
| `list_obligations` | Enumerate `.hf` or `tools/rocq/*.v` obligations with locations and SHA-256 statement digests |
| `probe_proof` | [Compare proof expressions](#trying-a-proof-expression) in the local context of a named hole |
| `search_premises` | Deterministically retrieve tracked `tools/rocq/*.v` lemmas ranked by identifier/symbol overlap |
| `step_proof` | [Try Rocq tactics](#retrying-a-rocq-proof) from the theorem statement via pinned `pyrocq-server` |
| `verify_candidate_proof` | Check a candidate Rocq proof against the exact expected statement digest with cold `rocqchk` |
| `golf_proof` | Shorten an already verified proof while preserving its exact statement digest and zero-axiom verdict |
| `query_rocq_cache` | Read-only inspection of `rocq_cache` state, entry counts, and `cache_bypassed` status |

### Retrying a Rocq proof

Send the complete Rocq source and the full list of tactics on each
`step_proof` request. For example, if `["intros n.", "reflexivity."]`
fails after introducing `n`, try `["intros n.", "lia."]` with the same
source and theorem and the appropriate imports. Each attempt starts at
the theorem statement. The result includes the initial goals, each step
and whether the script finished the proof.

One [interactive session](../../tools/toolchain/proof_session.py) can
keep the initial state for up to 32 attempts on one MCP connection.
`session_reused` reports when this happened. A failed tactic can be
retried from that same state. Editing the source, switching the theorem
or changing the backend starts a fresh session. Sources or tactics that
load local dependencies run in a fresh process. A timeout or broken
connection discards the session.

A finished script is feedback for the author. Submit the complete
candidate to `verify_candidate_proof` for the separate statement,
assumption and cold kernel checks. Starting the harness with
`--no-rocq` disables `step_proof`.

### Trying a proof expression

Pass the standalone mathematical module text as `source`, the zero-based
UTF-8 byte offset of the `?` in `by ?step` as `offset`, and one expression
such as `Identity(n)` as `candidate` to `probe_proof`. The candidate can use
up to 4,096 UTF-8 bytes. It must fill the whole justification of an
assertion, a calculation step or a `proof by` declaration and contain no
holes. The native parser checks the proposed replacement in memory.

The reply identifies the original source, candidate, occurrence, expected
proposition and local context. `fits` reports whether elaboration built a
proof there. The checker shows the candidate's inferred type when available,
and on failure gives a diagnostic and the first missing premise it can
identify. Earlier errors can prevent reaching the site. Other open goals
can contribute provisional hypotheses.

To compare alternatives, supply `candidates` in place of `candidate`. For
example, `"candidates": ["Identity(n)", "n", "Identity(n)"]` requests three
independent observations at one occurrence. The reply gives the original
source hash, offset, hole, expected type and context once. Each entry of
`results` carries its own `candidateHash`, `fits`, `inferred`,
`missingPremise` and `diagnostic`, in request order. A syntax or type error
in one proposal leaves the other observations available.

A batch accepts one to eight nonblank expressions of up to 4,096 UTF-8
bytes each. The worker checks the module up to the selected justification
once. Each branch parses its entire replacement buffer and starts with a
private copy of the inference state, branch facts, caches and remaining
work and reduction budgets. All branches share the request's five-second
deadline and reply size limit. A worker timeout discards the batch.
The worker releases the [snapshot](../../tools/toolchain/proof_probe.py)
when the request ends.

Even a fitting candidate leaves the goal unresolved. To establish the
claim, edit the source and run the [ordinary audit](authoring-tools.md#compiler-commands-and-publication).
The [editor request](lsp-prototype.md#mathematical-proof-hover) also works
on an unsaved buffer. To compare imported lemmas, use the
[locked package server](lsp-prototype.md#locked-package-proof-attempts)
and reopen one checked justification.

To check the same overlay from an agent, start the MCP server with
`holdfast-parser proof-harness --serve-mcp --proof-package WORKSPACE LOCK SOURCE`.
Select the workspace, lock and file at launch. Send the edited module text
and hole offset to `probe_proof` as above. A locked observation includes
`module` and `lockHash`. A stale provider or another edit prevents the
worker from reopening the justification. The
[independent suggestion example](../../examples/proof-suggestions/README.md)
uses this check before replaying the repaired package.

[Probe tests](../../tools/tests/test_holdfast_proof_probe.py) ·
[Rattle proof probes](https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md#proofs)

## 3. Preventing contract drift and verifying passes

Run these focused commands (using `python3` on Linux or in WSL):

```console
# Audit standalone contracts, zero axioms, and kernel replay (clean-room)
python tools/run.py holdfast audit --no-cache path/to/file.hf

# Prevent public contract drift or obligation-tier regressions
python tools/run.py holdfast audit --no-cache --freeze-contracts baseline.hf --ratchet ledger.json path/to/file.hf

# Cross-check minimal-CIC Gallina in both Rocq and the independent Python checker
python tools/run.py holdfast-parser --no-cache check-minicic Consumer.v --dependency Support.v --dual

# Qualify the verified Stage-0 IR optimization passes and Rocq proofs
python tools/run.py holdfast-parser --no-cache check-native-opt

# Optimize a Stage-0 schema 2 IR export for a HoldFast source file
python tools/run.py holdfast-parser optimize-native-ir examples/first_slice.hf
```

## 4. Repair checklist

- **If `FiniteDomainCaseProver` does not close a lemma:** check that the split
  variables are `bool` or monomorphic nullary unions (no generic parameters,
  no payload fields, at most 16 constructors, at most 4 variables, and product
  of domain sizes at most 64).
- **If an optimization rejects a rewrite**, check whether evaluating `x`
  in `x * 0` or `x & 0` could trap. The [Stage 0 optimizer](../../tools/toolchain/native_stage0_opt.py)
  can fold closed literal expressions such as `7 * 0`. It must preserve
  capability register reads because they trap in arithmetic expressions.
- **Before landing:** follow the [worktree and validation workflow](../../AGENTS.md#git-workflow-and-worktrees)
  so `fanout complete` runs `check --fix` and `validate --candidate` once on
  settled `main`.
