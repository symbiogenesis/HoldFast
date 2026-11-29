# Surface quotients, relational contracts, and session choreographies

> Design for axiom-free quotient/Trocq transfer, relational information-flow and
> constant-time contracts, and deadlock-free dependent session choreographies
> beyond the [first-release subset](../language/first-release.md#release-boundary).

## Scope and boundary

Three higher-level specification and protocol mechanisms target verification
expressiveness and cryptographic/multi-compartment OS assurance while
preserving HoldFast's zero-axiom [minimal CIC profile](../assurance/verification-strategy.md#research-and-semantic-boundaries):

1. **Surface quotients, AdapTT functorial casts, and Trocq parametricity transfer**
   let libraries expose extensional mathematical APIs over concrete machine
   representations without adding `propext`, `funext`, UIP, or univalence axioms.
2. **First-class relational and information-flow contracts (IFC)** elevate
   secret/public security labels and constant-time leakage obligations (`EvBranch`,
   `EvAddr`) into language contracts checked via self-composed product programs.
3. **Dependent linear session types and verified choreographies** replace ad-hoc
   protocol token plumbing with dual endpoints, global choreographies, endpoint
   projection (EPP), and static priority ordering for deadlock freedom.

<a id="surface-quotients-adaptt-and-trocq-transfer"></a>

## Surface quotients, AdapTT casts, and Trocq transfer

- **Axiom-free Setoid/PER quotients:** A surface `quotient Q = Rep by eq_rel`
  elaborates into a partial equivalence relation (`PER`) on `Rep` paired with
  respectfulness obligations (`Respectful f`) for every lifted operation.
  Non-respectful operations (`non_respectful_mod_refused`, e.g., exposing raw
  integer identity across a `mod 2` quotient) fail kernel replay cleanly.
- **AdapTT functorial representation casts:** Representation changes between an
  erased mathematical view and a packed runtime representation use explicit
  `RepCast A B` records proving `cast_id` and `cast_comp` coherence so
  verified transforms erase to no-op wrappers after elaboration.
- **Trocq witness hierarchy without axioms:** Following Trocq's modular
  parametricity hierarchy, parametric relations carry a class index
  `R0 <= R1 <= R2a <= R2b <= R3 <= R4` (`R0`: bare relation, `R1`: left map,
  `R2a`/`R2b`: split/full relation bounds, `R3`: retraction, `R4`: full
  equivalence/split surjection). Polarity analysis walks covariant and
  contravariant goal positions (`flip_class` across arrows) to request the
  weakest sufficient witness class and emits closed-context CIC transfer terms.

<a id="relational-and-information-flow-contracts"></a>

## Relational contracts and constant-time information flow

HoldFast extends single-execution `requires`/`ensures` with **relational
security labels** (`Public <= Secret`), **`relational ensures`**, and
policy-gated **`declassify(expr, policy_id)`**:

- **Noninterference:** Expressions and commands typed under `CTIfcTyped` (including
  bounded `SRepeat` loops and `SLoad`) with a label environment bridged to
  `GradedDomains.SecurityBase` (`sec_to_graded_le`, `sec_to_graded_join`) satisfy
  `low_equiv` preservation (`typed_noninterference`).
- **Constant-time leakage trace:** Operational semantics instruments an explicit
  leakage trace `LeakTrace` recording `EvBranch bool` and `EvAddr nat`. Programs
  free of `Secret` branch conditions and `Secret` memory indices satisfy
  `ct_leakage_equiv` under every pair of low-equivalent secret inputs; secret
  branching produces a concrete counterexample (`secret_branch_breaks_ct`) and
  compile-time refusal.
- **Product-program elaboration:** Self-composition generates a deterministic
  single-program product goal checked directly by Rocq (`product_soundness` and
  `DeclassIfcTyped` / `declassify_delimited_noninterference` for authorized
  releases) and paired with a constant-time TAL obligation manifest for target emission.

<a id="dependent-session-types-and-choreographies"></a>

## Dependent linear session types and choreographies

Multi-compartment protocols (including `CopyRingService` commit/cancel state
machines under `R-12-097`) are authored either as dual local session types or as
a single **global choreography**:

- **Session constructors and duality:** Endpoints use `SSend(ty, prio, k)`,
  `SRecv(ty, prio, k)`, `SOffer(prio, left, right)`, `SSelect(prio, left, right)`,
  and `SEnd`, with total involution `dual_involutive` and payload predicates `PayloadPred`.
- **Priority-based deadlock freedom:** Every communication action carries a
  strictly increasing natural priority `prio`. Priority-ordered dual endpoints
  guarantee progress (`prio_ordered_no_deadlock`, and across multiple channels
  `multichannel_min_prio_progress` vs `priority_cycle_deadlocks`): either endpoints
  terminate or a synchronized communication step is enabled.
- **Endpoint projection (EPP):** Projecting a well-formed two-party global
  choreography (`project A g` and `project B g`) produces exact syntactic duals
  (`project_binary_dual`). Linear endpoint checking enforces protocol completion
  to `SEnd` across normal, error, and `R-12-097` cancellation exits.

## Proof obligations

| Obligation | Required artifact and refusal predicate |
| --- | --- |
| `QT-per` | Prove symmetry/transitivity of user `PER` quotients (`qmap_respects`) and reject any lifted operation lacking `Respectful` proof (`non_respectful_mod_refused`). |
| `QT-trocq` | Prove `R0`–`R4` weakening, polarity flipping (`flip_involutive_sym`), and minimal-class property transfer (`transfer_prop_r2a`, `transfer_prop_r2b`, `transfer_equiv_r4`) without univalence/funext; reject insufficient witness class. |
| `QT-cast` | Prove `RepCast` identity (`cast_id_left`) and associative composition coherence (`cast_comp_assoc`) for representation transport. |
| `RIFC-noninterference` | Prove `low_equiv` preservation across `CTIfcTyped` expressions/commands (`typed_noninterference`, bridged to `GradedDomains.SecurityBase`); reject implicit or explicit `Secret -> Public` leaks. |
| `RIFC-ct-trace` | Prove identical `LeakTrace` (`EvBranch`, `EvAddr`) across low-equivalent runs (`ct_leakage_equiv`, `product_soundness`); reject secret-dependent branches (`secret_branch_breaks_ct`) or table indices. |
| `RIFC-declassify` | Require explicit policy capability matching `declassify` site (`DeclassIfcTyped`, `declassify_delimited_noninterference`) and log an explicit assumption/policy manifest; reject unauthorized declassification. |
| `SC-duality` | Prove `dual_involutive` and endpoint-linear consumption to `SEnd` along every normal/cancel branch; reject double-send, use-after-close, or unclosed handles. |
| `SC-deadlock-free` | Prove strictly increasing channel priorities guarantee progress (`prio_ordered_no_deadlock`, `multichannel_min_prio_progress`); reject priority cycles (`priority_cycle_deadlocks`) or inversions across multiple channels. |
| `SC-epp` | Prove binary global choreography projection yields exact dual session types (`project_binary_dual`), including `CopyRingService` commit/cancel flows (`copy_ring_projection_dual`, `copy_ring_deadlock_free`). |

## Qualification and implementation artifacts

| Component | Artifact | Role |
| --- | --- | --- |
| Rocq quotient/Trocq mechanization | [quotient_transfer.v](../../tools/rocq/quotient_transfer.v) | Zero-axiom `QuotientTransfer` PER, `RepCast`, and `R0`–`R4` Trocq transfer proofs (`rocqchk`) |
| Quotient/Trocq prototype | [quotient_transfer.py](../../tools/toolchain/quotient_transfer.py) | Polarity analyzer, witness checker, and axiom-free Gallina emitter |
| Rocq relational/IFC mechanization | [relational_ifc.v](../../tools/rocq/relational_ifc.v) | Zero-axiom `RelationalIFC` noninterference, product-program, and CT `LeakTrace` proofs (`rocqchk`) |
| Relational/IFC prototype | [relational_ifc.py](../../tools/toolchain/relational_ifc.py) | Secret/public & CT verifier and product-program Gallina builder |
| Rocq session mechanization | [session_choreography.v](../../tools/rocq/session_choreography.v) | Zero-axiom `SessionChoreography` EPP duality, priority deadlock-freedom, and `CopyRingService` proofs (`rocqchk`) |
| Session/choreography prototype | [session_types.py](../../tools/toolchain/session_types.py) | Global choreography projector, linear endpoint checker, and priority cycle detector |
| Backlog items | [Q25ep](../../PLAN.md#q25ep) · [Q25eq](../../PLAN.md#q25eq) · [Q25er](../../PLAN.md#q25er) | Quotient/transfer, relational IFC, and session/choreography tracks |
