# HoldFast extension designs

These proposals extend the [first-release subset](../language/first-release.md#release-boundary).
That contract defines the selection criteria. The
[extension plan](../../PLAN.md#language-extensions) tracks prerequisites and implementation.

| Document | Extension it designs |
| --- | --- |
| [Graded foundation](graded-foundation.md) | First-release natural grades and type-use accounting, user-defined domains and their qualification protocol |
| [Handlers and async lifecycles](handlers-async.md) | Effect handlers, one-shot and multi-shot control, async tasks, structured scopes and cancellation |
| [Interior mutability](interior-mutability.md) | Cells, snapshots, invariant opening and lifting, and local aliases |
| [Metaprogramming](metaprogramming.md) | Typed introspection, derivation, hygienic generation and compiler services |
| [Modal and staged polymorphism](modal-staged-polymorphism.md) | Unified five-axis modal/capture algebra and two-level compile-time mode/effect-row polymorphism |
| [Quotients, IFC, and sessions](quotients-relational-sessions.md) | Axiom-free PER/AdapTT/Trocq transfer, relational/CT contracts, and priority-ordered session choreographies |
| [Credits, ITrees, and layouts](credits-reactive-layouts.md) | Linear/amortized time credits in `Delta`, cofixpoint-free guarded ITrees, and bit-level CHERI layout lenses |
| [Slotted e-graphs and kernel diversity](proof-automation-kernel-diversity.md) | Binder-aware slotted equality saturation and independent minimal-CIC second proof checking |
| [Unified source contract](unified-source-contract.md) | One HoldFast codebase for software, proofs, the machine model and hardware, and native self-hosting |
| [Assurance profiles](assurance-profiles.md) | Proposed Safe, Contracted and Complete presets and evidence presentation beside declarations |
| [Hosted application profile](../language/application-profile.md) | Host execution, foreign lifetimes, cancellation, durable recovery and adoption |
| [Systems profile](../language/systems-profile.md) | Device, porting, exact cost and secret-observation claims beyond the initial substrate |
| [Extension composition](full-language-review.md) | Combined client, proof obligations and runtime storage |
| [Numerical workload candidates](numerical-workloads.md) | Deferred e-means, data-parallel/GPU, and numerical qualification prerequisites |
