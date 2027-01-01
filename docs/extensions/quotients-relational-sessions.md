<!-- seo-title: Quotients, relational contracts and session types | HoldFast -->
<!-- description: Explore partial equivalence relations for quotients, axiom-free proof transfer, constant-time relational contracts, and session choreographies. -->

# Surface quotients, relational contracts, and session choreographies

> Design for axiom-free quotient/Trocq transfer, relational information-flow and
> constant-time contracts, and deadlock-free dependent session choreographies
> beyond the [first-release subset](../language/first-release.md#release-boundary).

## Scope and boundary

These prototypes use the [minimal CIC profile](../assurance/verification-strategy.md#research-and-semantic-boundaries)
to check three kinds of specification. Quotients and proof transfer relate
mathematical interfaces to concrete representations. Relational contracts compare
observations from two executions. Session choreographies describe communication
for both endpoints and support static checks for deadlock freedom.

<a id="surface-quotients-adaptt-and-trocq-transfer"></a>

## Surface quotients, AdapTT casts, and Trocq transfer

The [quotient checker](../../tools/toolchain/quotient_transfer.py) uses
ordinary record, definition and lemma syntax. The Menhir surface parser
reads the module. `lower_surface_quotient_module` and
`check_quotient_surface` turn the following declarations into obligations
for `QuotientElaborator`. The [tests](../../tools/tests/test_holdfast_quotient_transfer.py)
replay the resulting Gallina against the [Rocq model](../../tools/rocq/quotient_transfer.v)
using Rocq and `rocqchk` with no axioms.

**Quotients (`QT-per`).** A `record Quotient<Name>(<Rep> ...)` declares
a relation on `Rep`. Prove symmetry and transitivity with `Sym` and
`Trans` to obtain a partial equivalence relation. For each lifted operation
`f`, supply an `<Op>Respectful` proof of `Respectful f`. Missing proofs and
operations that distinguish related inputs fail the check.

**Representation casts (`QT-cast`).** A `record RepCast<Name>(Src, Dst)`
lowers to a `RepCast A B` record. Each cast preserves its declared
invariant (`invariant true` or `<Cast>Preserves`). Compose casts with
`cast_comp` only when the first target matches the next source.
The model checks identity and associativity (`cast_id_left`,
`cast_comp_assoc`). Erasure and runtime representation changes still
require lowering evidence.

**Trocq transfer (`QT-trocq`).** Write
`record TrocqTransfer<Name>(Src, Dst, <Class>, <Polarity>, <Eq>)`.
The witness classes form the chain `R0 <= R1 <= R2a <= R2b <= R3 <= R4`.
They range from a bare relation and a left map through split and full
relation bounds to a retraction and a full equivalence or split surjection.
`PolarityAnalyzer` uses `flip_class` across arrows to request the weakest
sufficient witness. It rejects a weaker class such as `R1` when `R2a`
is required. The emitted terms use `transfer_prop_r2a`,
`transfer_prop_r2b` or `transfer_equiv_r4`.

### Packed representations

For a private packed Boolean sequence, relate the public length-indexed model
to an explicitly sized byte or word representation. Specify the bit order,
storage bound, logical length and canonical unused bits. Prove the two inverse
laws on the admitted domains and the correspondence of each selected operation,
including length, indexed read, update and capacity refusal. Retain the public
equations and prove that writes preserve unrelated entries, the backing frame
and any still-live views. Exercise empty and full values, partial words and
noncanonical input. The [representation pass](unified-source-contract.md#optimization-stages-and-evidence)
proves layout, erasure, authority and resource preservation for the actual packed
code. An isomorphism at the mathematical view supplies the value relation.
[Cinch representation examples](https://cinch.systems/)

<a id="relational-and-information-flow-contracts"></a>

## Relational contracts and constant-time information flow

The proposed surface adds `Public <= Secret` labels, `relational ensures`
and policy-gated `declassify(expr, policy_id)` to single-execution contracts.
The prototype checks the modeled commands and observations below. The
[target integration item](../../PLAN.md#q25eq) owns the connection from
typed blocks to TAL on the admitted image.

- **Noninterference:** Expressions and commands typed under `CTIfcTyped` (including
  bounded `SRepeat` loops and `SLoad`) with a label environment bridged to
  `GradedDomains.SecurityBase` (`sec_to_graded_le`, `sec_to_graded_join`) satisfy
  `low_equiv` preservation (`typed_noninterference`).
- **Constant-time leakage trace:** Operational semantics instruments an explicit
  leakage trace `LeakTrace` recording `EvBranch bool` and `EvAddr nat`. Programs
  accepted by the constant-time typing rules have equal modeled traces from
  low-equivalent initial states (`ct_leakage_equiv`). The secret-branch control
  exhibits distinct branch observations when public data agrees
  (`secret_branch_breaks_ct`).
- **Product-program elaboration:** Self-composition generates a deterministic
  single-program product goal checked directly by Rocq (`product_soundness` and
  `DeclassIfcTyped` / `declassify_delimited_noninterference` for authorized
  releases). The [checker](../../tools/toolchain/relational_ifc.py) emits
  this proof only for constant-time contracts in the supported statement
  fragment. A successful flow check with `require_constant_time` disabled
  or a program containing stores leaves `product_gallina` empty.

### Typed lowering

Run `python tools/run.py holdfast-parser check-ifc --stateful --replay-rocq`
to compile and audit a loop with public and secret memory regions. The
public entry value fixes the trip count. Each iteration stores a masked
selection in the secret region, loads it into a secret slot, branches on
the public index to access the public region and increments the index.
The [test](../../tools/tests/test_holdfast_relational_ifc.py) checks the
access sequence and both banks after one iteration. With a starting index
of one it sees a write and read at address 4, a taken branch and a write
at address 5.

The [checker](../../tools/toolchain/relational_ifc.py) emits
`lowering_gallina` for constant-time programs without declassification.
This uses [stateful semantics](../../tools/rocq/relational_ifc.v#MStmt)
even for a read-only program. Region zero supplies an arbitrary public
read-only table. Named regions follow in sorted order. For `n` regions
including the table, offset `i` in region `r` has address `r + n * i`.
The [lowering proof](../../tools/rocq/relational_ifc_lowering.v) checks
that these natural-number addresses distinguish both regions and offsets.
Named loads use the region's label. A secret address cannot specify a
constant-time access. A secret address or secret value cannot update
public state even when only flow checking is requested.

The structured target uses separate public and secret slots. Its
postfix operations evaluate both operands of a masked selection before
choosing the result. The observations include those operations, the slot
banks and indices, branch outcomes, memory addresses and every loop test
including the exit. Rocq checks three properties of each generated block.

- `target_typed` derives the target's own operand, branch and memory rules.
- `one_run` checks the final state and projected source events. Clearing the
  secret inputs leaves every target observation and public result unchanged.
- `product` compares every pair of admitted outcomes for inputs that agree
  on public slots and memory.

The report identifies the checked units and the `structured-blocks`
endpoint. For another implementation, [realizes](../../tools/rocq/relational_ifc_lowering.v#realizes)
requires at least one outcome at each entry and a matching result and
complete observation trace for every outcome. A possible fault, a missing
loop exit or an empty outcome set fails this requirement. The model uses
total memory and assumes fixed observations for each primitive. Applying
the result to [final bytes](../assurance/compiler-route-contract.md#equivalent-artifact-endpoint)
requires checked word and capability representations, physical stack
separation, instruction latency and fault coverage under the
[target leakage model](../assurance/verification-strategy.md#compositional-leakage-obligations).

<a id="dependent-session-types-and-choreographies"></a>

## Dependent linear session types and choreographies

The session prototype models dual local endpoints and a single global
choreography for both endpoints. Its `CopyRingService` example covers the
commit/cancel protocol under `R-12-097`.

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
  (`project_binary_dual`). Linear endpoint checking requires consumption through
  `SEnd` on each represented branch, including those for normal, error and
  cancellation outcomes.
  The Rocq emitter admits exactly two branches per choice so the certificate
  covers the complete declared choice.

### Forwarding sessions

The [relay compiler](../../tools/toolchain/session_relay.py#compile_relay)
accepts a nonempty sequence of sends between distinct roles. The receiver
of each message sends the next one. Priorities increase strictly and fit
in one byte. Each role receives local instructions with the sender,
receiver, payload name and priority. A role may appear several times.
An [append](../language/application-profile.md#recovery-between-processes)
travels from the client through the coordinator to a worker and back.

There is room for one message in flight. The
[prefix theorem](../../tools/rocq/session_relay.v#prefixes) starts with
the projected programs and an empty channel. After any sequence of local
sends and matching receives, the remaining instructions can complete
exactly the rest of the global schedule and empty the channel. A path
of length `n` takes `2n` steps. The
[instance check](../../tools/tests/test_holdfast_session_relay.py#_proof)
compares every generated program with this projection. It rejects a
coordinator missing the last send. The theorem assumes reliable transport
and enabled application handlers. Recovery after loss or refusal uses a
fresh attempt. Choices remain in the binary fragment.

### Consuming state migration

The distributed upgrade trial uses a versioned migration that consumes the old
state. Atomic commit transfers ownership and publishes the new state. A
refusal before commit returns usable old state, including authority, queued
work, and the durable identities and outcomes still covered by the replay
window. A lost acknowledgement recovers the committed version by migration
identity. Fresh migration and replay of the same identity must cause at most
one ownership and durable state transition. Account for retained work and
stale peer or handle generations across mixed-version operation.

An additive field may reuse backing only with evidence for initialized new
storage, layout, alignment, capacity, authority and alias compatibility.
Exercise old and new peers through the declared compatibility window. Check
refusal before commit, restart after commit before acknowledgement, replay, and
retirement of the old generation. Each deployed version follows the
[replacement admission contract](unified-source-contract.md#replacement-admission).
[Cinch state evolution and temporal contracts](https://cinch.systems/learn/21-upgrades-and-contracts/)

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
| Quotient/Trocq surface lowering | [quotient_transfer.py](../../tools/toolchain/quotient_transfer.py) | Surface `.hf` AST lowering (`lower_surface_quotient_module`), polarity analyzer, cast composer, and axiom-free Gallina emitter |
| Representation-transfer trial | [proof_transfer_trial.v](../../tools/rocq/proof_transfer_trial.v) · [proof_transfer_trial.py](../../tools/toolchain/proof_transfer_trial.py) | Bounded CoqEAL/Trocq comparison over copy-service FIFO rings under minimal CIC (`rocqchk`) |
| Rocq relational/IFC mechanization | [relational_ifc.v](../../tools/rocq/relational_ifc.v) | Zero-axiom `RelationalIFC` noninterference, product-program, and CT `LeakTrace` proofs (`rocqchk`) |
| Relational/IFC prototype | [relational_ifc.py](../../tools/toolchain/relational_ifc.py) | Secret/public & CT verifier and product-program Gallina builder |
| Rocq session mechanization | [session_choreography.v](../../tools/rocq/session_choreography.v) | Zero-axiom `SessionChoreography` EPP duality, priority deadlock-freedom, and `CopyRingService` proofs (`rocqchk`) |
| Session/choreography prototype | [session_types.py](../../tools/toolchain/session_types.py) | Global choreography projector, linear endpoint checker, and priority cycle detector |
| Qualification tracks | [Q25ep](../assurance/completion-log.md#q25ep-qualify-surface-per-quotients-adaptt-casts-and-trocq-transfer) · [Q25eq](../../PLAN.md#q25eq) · [Q25er](../assurance/completion-log.md#q25er-qualify-priority-ordered-linear-session-choreographies) | Quotient transfer, relational IFC, and session choreographies |
