<!-- seo-title: HoldFast language extension designs -->
<!-- description: Explore proposed HoldFast extensions for effect handlers, structured concurrency, interior mutability, and metaprogramming, plus their proof requirements. -->

# HoldFast extension designs

These documents specify the graded foundation, proposed extensions and target
profiles. The [first-release contract](../language/first-release.md#release-boundary)
defines the release boundary. The [extension plan](../../PLAN.md#language-extensions)
tracks prerequisites and qualification.

| Document | Subject |
| --- | --- |
| [Graded foundation](graded-foundation.md) | First-release natural grades and type-use accounting, user-defined domains and their qualification protocol |
| [Ownership loops](../language/reference.md#ownership-loops) | Bounded iteration with explicit ownership transfers and a result on each normal exit |
| [Handlers and async lifecycles](handlers-async.md) | Effect handlers, one-shot and multi-shot control, async tasks, structured scopes and cancellation |
| [Interior mutability](interior-mutability.md) | Cells, snapshots, invariant opening and lifting, and local aliases |
| [Metaprogramming](metaprogramming.md) | Typed introspection, derivation, hygienic generation and compiler services |
| [Modal and staged polymorphism](modal-staged-polymorphism.md) | Five-axis modal algebra, capture tracking and compile-time mode and effect parameters |
| [Quotients, IFC, and sessions](quotients-relational-sessions.md) | Partial-equivalence-relation quotients, proof transfer, relational contracts and session priorities |
| [Credits, ITrees, and layouts](credits-reactive-layouts.md) | Linear work credits, guarded interaction trees and packed CHERI field layouts |
| [Slotted e-graphs and kernel diversity](proof-automation-kernel-diversity.md) | Equality saturation under binders and independent checking of minimal CIC |
| [Unified source contract](unified-source-contract.md) | One HoldFast codebase for software, proofs, the machine model and hardware, and native self-hosting |
| [Assurance profiles](assurance-profiles.md) | Safe, Contracted and Complete presets, the source evidence checked for locked mathematical packages, and the evidence required for deployed artifacts |
| [Hosted application profile](../language/application-profile.md) | Host execution, static service providers, foreign lifetimes, cancellation, durable recovery and adoption |
| [Systems profile](../language/systems-profile.md) | Device, porting, exact cost and secret-observation claims beyond the initial substrate |
| [Extension composition](full-language-review.md) | Combined client, proof obligations and runtime storage |
| [Numerical workload candidates](numerical-workloads.md) | Deferred clustering pilot and numerical qualification prerequisites |
