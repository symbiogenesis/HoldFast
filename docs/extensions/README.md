<!-- seo-title: HoldFast language extension designs -->
<!-- description: Explore proposed HoldFast extensions for effect handlers, structured concurrency, interior mutability, and metaprogramming, plus their proof requirements. -->

# HoldFast extension designs

The [first-release contract](../language/first-release.md#release-boundary)
includes natural grades and separate counts for type use. The designs
below also cover proposed extensions, prototypes and target profiles.
See the [extension plan](../../PLAN.md#language-extensions) for prerequisites
and qualification.

| Document | Subject |
| --- | --- |
| [Graded foundation](graded-foundation.md) | First-release natural grades and type-use accounting, user-defined domains and their qualification protocol |
| [Ownership loops](../language/reference.md#ownership-loops) | Bounded iteration with explicit ownership transfers and a result on each normal exit |
| [Handlers and async lifecycles](handlers-async.md) | Effect handlers, one-shot and multi-shot control, async tasks, structured scopes and cancellation |
| [Interior mutability](interior-mutability.md) | Cells, snapshots, invariant opening and lifting, and local aliases |
| [Metaprogramming](metaprogramming.md) | Typed introspection, derivation, hygienic generation and compiler services |
| [Modal and staged polymorphism](modal-staged-polymorphism.md) | Five-axis modal algebra, capture tracking and compile-time mode and effect parameters |
| [Quotients, information flow and sessions](quotients-relational-sessions.md) | Quotients by partial equivalence relations, proof transfer, relational contracts and session priorities |
| [Credits, interaction trees and layouts](credits-reactive-layouts.md) | Linear work credits, guarded interaction trees and packed CHERI field layouts |
| [Slotted e-graphs and kernel diversity](proof-automation-kernel-diversity.md) | Equality saturation under binders and independent checking of minimal CIC |
| [Unified source contract](unified-source-contract.md) | Using HoldFast for software, proofs, machine models, hardware and the compiler itself |
| [Assurance profiles](assurance-profiles.md) | Safe, Contracted and Complete presets, the source evidence checked for locked mathematical packages, and the evidence required for deployed artifacts |
| [Hosted application profile](../language/application-profile.md) | Host execution, static service providers, foreign lifetimes, cancellation, durable recovery and adoption |
| [Systems profile](../language/systems-profile.md) | Device ownership, portability, runtime costs and observations that could reveal secrets |
| [Extension composition](full-language-review.md) | How a packet service combines handlers, tasks and an atomic counter |
| [Numerical workload candidates](numerical-workloads.md) | Deferred clustering pilot and numerical qualification prerequisites |
