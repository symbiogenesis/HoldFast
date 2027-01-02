<!-- description: Summary of what HoldFast verifies today, what sits inside the trusted computing base, explicit non-goals, and clean-room replay commands. -->

# HoldFast threat model

The [verification strategy](verification-strategy.md) describes how to
connect a source proof to the program that runs on a device. Each check
below covers one part of that work.

## What HoldFast verifies today

| Check | What a passing result means |
| --- | --- |
| [Source contracts](../tooling/elaboration-prototype.md#elaboration-boundary) | The elaborator checks supported types, argument modes, effects and contracts. Rocq checks the proofs in the generated Gallina. A proof applies to the translation. Connecting it to the original source requires [separate evidence](verification-strategy.md#mechanically-produced-evidence). |
| [Proof automation](../../tools/toolchain/proof_certificates.py) | For supported goals, including [equalities under binders](../extensions/proof-automation-kernel-diversity.md#slotted-e-graphs-for-binders), the solver supplies a proof term for Rocq to check. |
| [Dual-kernel replay](workflow-contract.md#dual-kernel-replay) | On the minimal-CIC subset, `check-minicic --dual` requires the independent checker and Rocq to accept the same Gallina files. |
| [Packet validator](compiler-route-contract.md#evidence-for-each-deployed-claim) | The source proof and [conditional Clight proof](../../tools/README.md#packet-compiler-instance) cover all five exits. The [compiled examples](../../tools/README.md#protected-packet-histories) exercise particular inputs under development assumptions. |
| [Stage 0 compiler](../../tools/rocq/native_stage0_ir.v) | Rocq checks the modeled memory, capability, loan and erasure rules. The [optimizer proofs](../extensions/unified-source-contract.md#stage-0-optimizer-replay) relate execution before and after the supported transformations. |
| [Finite-state checks](../tooling/model-checking.md#finding-states-and-deadlocks) | The checker explores the declared machine in breadth-first order and can replay a shortest counterexample. The result depends on which states and transitions the author modeled. |

## Trusted computing base (TCB)

A defect in any of these components can invalidate the claims that depend on it.

| Component | What the check relies on |
| --- | --- |
| [Pinned Rocq kernel](../../tools/opam/rocq.lock) | `rocq c` and `rocqchk` check the proof terms. The [second checker](../extensions/proof-automation-kernel-diversity.md#independent-minimal-cic-second-checker) offers an independent check for a subset. |
| Independent minimal-CIC checker | The Python implementation shares no Rocq code. Its [verified core](../extensions/proof-automation-kernel-diversity.md#what-the-verified-checker-proves) covers a narrower fragment. The optional [Rocq4All trial](../extensions/proof-automation-kernel-diversity.md#rocq4all-trial) shares the Python parser and fails a recursion test, so its verdict cannot establish acceptance. |
| [Parser](../tooling/parser.md) and mathematical elaborator | Where source correspondence remains unproved, users rely on the frontend to translate the intended program and claims correctly. |
| Sail instruction set and target definitions | Simulator observations and hardware refinement must use the same machine model as the deployed claims. |
| [Rocq caches](../../tools/toolchain/rocq_cache.py) | Replaying cached work assumes the stored proofs and verdicts are intact. [Bypass the caches](#clean-room-replay-commands) when checking from scratch. |
| Host and build tools | Builds rely on the operating system, filesystem, compilers, Python, opam environment and, on Windows, WSL. |

## Explicit non-goals and open boundaries

- [Deployment](compiler-route-contract.md#evidence-for-each-deployed-claim) still
  requires proof on the installed image. Running the development examples
  cannot establish the result for every permitted caller.
- A compromised host, malicious build inputs or an untrusted shared cache
  can invalidate a replay.
- Ordinary functional contracts give no bound on runtime, memory use or
  information leakage. These require [resource bounds](../language/systems-profile.md)
  or [information-flow proofs](../extensions/quotients-relational-sessions.md#relational-and-information-flow-contracts).
- Source proofs cover hardware and storage behavior only to the extent
  specified by the device and I/O models.

## Clean-room replay commands

Keep persistent caches private to trusted jobs. For a fresh proof replay,
pass `--no-cache` as shown below or set `HOLDFAST_NO_CACHE=1`. The runner
forwards the setting to WSL. For [candidate validation](../../tools/README.md#validation-profiles),
`--no-cache` also reruns behavioral tests without reusing passing verdicts.

```console
python tools/run.py holdfast audit --no-cache stdlib/math/arithmetic/Arithmetic.hf
python tools/run.py holdfast-parser --no-cache check-native-opt
python tools/run.py validate --candidate --no-cache
```

Use `python3` on Linux or in WSL. For your own Gallina files, follow the
[dual replay example](../extensions/proof-automation-kernel-diversity.md#local-gallina-packages).
To detect changes in public contracts or assumptions, see the
[contract audit](../tooling/authoring-tools.md#reviewing-a-checked-statement).
