<!-- description: Summary of what HoldFast verifies today, what sits inside the trusted computing base, explicit non-goals, and clean-room replay commands. -->

# HoldFast threat model

This page gives a single-page view of HoldFast's assurance boundary: what is
checked mechanically today, what must be trusted, what is explicitly *not*
guaranteed, and how to run a clean-room replay without reusing cached verdicts.

For the full proof architecture from source to target bytes, see the
[verification strategy](verification-strategy.md) and
[compiler route contract](compiler-route-contract.md).

## What HoldFast verifies today

- **Source semantics and contracts:** The [mathematical elaborator](../tooling/elaboration-prototype.md)
  checks dependent types, parameter modes (`in`, `ref`, `out`, `move`), closed
  effect bounds (`~>`), preconditions (`requires`), postconditions (`ensures`),
  loop invariants, termination measures (`decreases`), and inline proofs in
  `.hf` files, emitting Gallina for zero-axiom Rocq / `rocqchk` replay.
- **Stateless proof automation:** Bounded decision procedures
  (`PropositionalPrechecker`, `FiniteDomainCaseProver`, `NatDifferenceLogicProver`,
  `NatAffineProver`, `FixedWidthIntOrderProver`, `NatModularProver`, and
  [slotted e-graphs](../extensions/proof-automation-kernel-diversity.md#slotted-e-graphs-for-binders))
  produce explicit proof terms checked by Rocq rather than trusting solver verdicts.
- **Dual-kernel checking (minimal-CIC subset):**
  `holdfast-parser check-minicic --dual` cross-checks identical Gallina bytes
  with both Rocq (`rocq c` and `rocqchk`) and the standalone Python
  [minimal-CIC checker](../extensions/proof-automation-kernel-diversity.md#independent-minimal-cic-second-checker).
- **Packet validator source and Clight increments:** Zero-axiom Rocq proofs
  cover the packet validator's source model and selected Clight operations,
  types, checksum loop, and rejection branch. See the
  [release status](../../README.md#release-status) and
  [evidence for each deployed claim](compiler-route-contract.md#evidence-for-each-deployed-claim).
- **Stage-0 explicit-memory capability IR and verified passes:**
  [native_stage0_ir.v](../../tools/rocq/native_stage0_ir.v) proves 8 zero-axiom
  theorems for the 9-family closed grammar, capability monotonicity, static
  purecap frames, bounded loops, loan restoration, and proof erasure.
  [native_stage0_opt.v](../../tools/rocq/native_stage0_opt.v) proves 8 zero-axiom
  theorems for constant folding, definedness-preserving algebraic identities,
  no-op capability attenuation, dead-branch/nop/zero-loop/post-`fail_exit`
  elimination, interprocedural forward and backward simulation, loan
  preservation, and a counterexample showing why naive `x * 0 -> 0` is unsound
  on capability-tagged registers.
- **Finite-state design checks:** `holdfast-parser model-check` performs exact
  BFS exploration on authored [`machine` declarations](../language/reference.md#finite-state-model-checking)
  and replays shortest counterexample traces.

## Trusted computing base (TCB)

If any component below contains a defect, affected guarantees may fail:

| Component | Role and mitigation |
| --- | --- |
| **[Rocq 9.3.1](../../tools/opam/rocq.lock) (`rocq c` / `rocqchk`)** | Primary proof kernel. Mitigated for the minimal-CIC subset by dual checking via [minicic_checker.py](../../tools/toolchain/minicic_checker.py). |
| **Independent minimal-CIC checker** | Separate Python implementation sharing no Rocq code. The [verified checker](../extensions/proof-automation-kernel-diversity.md#what-the-verified-checker-proves) covers a narrower proof fragment. The optional [Rocq4All comparison](../extensions/proof-automation-kernel-diversity.md#rocq4all-trial) shares the Python parser and fails a recursion control. Its verdict supplies no acceptance evidence. |
| **Menhir parser and mathematical elaborator** | Translate authored `.hf` syntax to Gallina prior to whole-frontend source correspondence. Mitigated by pure-parser extraction, located syntax checks, and source-map/inspection bindings. |
| **Sail ISA and target definitions** | Anchor hardware refinement and simulator observations; target mismatches invalidate deployed claims. |
| **Persistent Rocq caches (`rocq_cache`)** | Content-addressed `.vo`, prelude, compile, `rocqchk`, and graded-replay caches speed up iteration. They sit in the trust boundary unless bypassed with `HOLDFAST_NO_CACHE=1` or `--no-cache`. |
| **Host OS, toolchain binaries, and build machine** | Compilers, Python, opam switches, WSL, and filesystem integrity are assumed trustworthy during builds and replays. |

## Explicit non-goals and open boundaries

- **Deployed executable claims remain open:** As tracked in
  [release status](../../README.md#release-status) and the
  [first-release contract](../language/first-release.md), pre-metadata
  descriptor validity, full deployed return/byte correspondence, and
  returned-view authority still require end-to-end target-image proofs.
- **Hostile build environments and dependencies:** Verification does not
  defend against a compromised build host, malicious compiler/toolchain
  binaries, malicious build inputs, or untrusted shared cache directories.
- **Side channels, timing, and resource exhaustion:** Ordinary contracts do not
  establish execution-time bounds, memory-footprint bounds, or side-channel
  resistance. Those require the dedicated
  [relational IFC](../extensions/quotients-relational-sessions.md#relational-and-information-flow-contracts)
  or [systems profile](../language/systems-profile.md) obligations.
- **Environmental hardware faults:** Target hardware faults and physical
  storage behavior beyond declared syscall/I/O models are outside source-proof
  scope.

## Clean-room replay commands

Never share persistent cache directories with untrusted jobs. To bypass all
persistent Rocq caches (`support`, `compile`, `prelude`, `rocqchk`, and
`graded-replay`) and force clean-room replay—including across Windows-to-WSL
dispatch via `WSLENV`—pass `--no-cache` or set `HOLDFAST_NO_CACHE=1`:

```console
python tools/run.py holdfast audit --no-cache examples/arithmetic.hf
python tools/run.py holdfast-parser --no-cache check-native-opt
python tools/run.py holdfast-parser --no-cache check-minicic Consumer.v --dependency Support.v --dual
python tools/run.py validate --candidate --no-cache
```

On Linux or in WSL, use `python3`. The standalone contract audit also accepts
`--freeze-contracts BASELINE` and `--ratchet LEDGER` to reject weakened public
contracts or assumption regressions.
