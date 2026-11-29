# Linear resource credits, guarded interaction trees, and bit-level layouts

> Design for amortized time/resource credits in `Delta`, cofixpoint-free guarded
> Interaction Trees for reactive services, and Dargent-style declarative layout
> lenses beyond the [first-release subset](../language/first-release.md#release-boundary).

## Scope and boundary

Three verification and representation facilities eliminate boilerplate across
algorithmic termination/cost proofs, infinite reactive OS services, and
packed CHERI hardware/wire serialization:

1. **Unified linear resource and amortized time credits in `Delta`** model
   abstract step/work credits alongside amortized potential functions inside
   the [resource context](graded-foundation.md#dimensions-and-lawful-domains),
   unifying `decreases` termination witnesses with `Work`/`PeakFrames` budgets.
2. **Interaction Trees and copattern guarded recursion** represent potentially
   non-terminating reactive event loops cleanly inside HoldFast's
   [cofixpoint-free CIC profile](../assurance/verification-strategy.md#research-and-semantic-boundaries)
   via fuel/step-indexed ITrees paired with syntactic copattern guardedness.
3. **Declarative bit-level layout and lens algebra** synthesize checked packed
   field getters/setters, padding zeroization, and CHERI 16-byte capability
   granule alignment directly into `.Model` refinement proofs.

<a id="unified-linear-resource-credits"></a>

## Unified linear resource and amortized time credits

Resource credits extend `Delta` with affine/linear integer tokens `$(n)`
governed by strict splitting and non-duplication laws:

- **Conservation and frame:** `credit_split` partitions credits across
  subcomputations cleanly without forging (`credit_conservation`); unused
  credits frame unchanged across calls (`credit_frame_rule`).
- **Termination unification:** Because every recursive call or loop iteration
  strictly consumes at least one credit, any finite initial budget gives an
  immediate termination witness (`finite_credit_implies_termination`,
  `loop_exec_bounded_by_credits`), uniting structural `decreases` clauses with
  reaction-graph step bounds.
- **Amortized potential (`AARA`):** `PotentialJudg` unifies linear credits with
  potential functions `Phi(state)` (`potential_judg_sound`), including the
  two-stack queue (`two_stack_enqueue_potential_judg`,
  `two_stack_dequeue_potential_judg`) so expensive periodic work draws directly
  from stored potential while preserving constant per-operation interfaces.

<a id="guarded-interaction-trees"></a>

## Interaction trees and copattern guarded recursion

HoldFast bans Rocq's `CoInductive` and `CoFixpoint` mechanisms from its kernel
profile due to modularity and guard-checker complexity. Reactive services
instead use **step-indexed Interaction Trees (`ITree E R`)** and **copattern
guardedness checking**:

- **Step-indexed encoding:** `ITree E R` offers `ITFuelOut`, `ITRet r`, `ITTau k`,
  and `ITVis e k` parameterized by event signature `E : Type -> Type`;
  `approx` and `guarded_iter_coherent` model coherent infinite reactive trees
  structurally over `nat` horizons without `CoFixpoint`.
- **Productivity without `CoFixpoint`:** `guarded_iter` requires every
  recursive unfolding to emit an observable `ITTau` or `ITVis` step before
  re-entering the loop (`guarded_iter_productive`), ensuring structurally
  decreasing recursion in minimal CIC.
- **Trace and handler laws:** Monadic laws (`bind_ret_l`, `bind_ret_r`,
  `bind_assoc`), handler interpretation (`interp_ret`, `interp_bind`), and weak
  equivalence up to finite `ITTau` steps (`eutt_n`, `eutt_n_tau_l`,
  `eutt_n_tau_r`) discharge reactive protocol theorems such as bounded
  request-response packet echo services (`echo_server_responds`).

<a id="declarative-bit-level-layouts"></a>

## Declarative bit-level layout and lens algebra

Packed wire headers and CHERI-capable structures declare field offsets and
bit widths declaratively rather than hand-writing shift/mask codecs:

- **Disjointness and bounds:** Every declared field `BitRange { bit_off, bit_width }`
  must have positive width, fit within total layout size, and be pairwise
  disjoint from all sibling fields (`ranges_disjoint`).
- **CHERI capability alignment:** Fields holding hardware capabilities enforce
  128-bit (16-byte) offset alignment (`bit_off mod 128 = 0`) and exact 128-bit
  width so tag-bearing capability stores never tear or alias ordinary scalar fields.
- **Synthesized lens laws:** Bitwise `get_bits` / `set_bits` operations paired
  with `zero_padding` generate closed-context Rocq lemmas for round-trip
  (`get_set_same`), overwrite idempotence (`set_set_same`), disjoint frame
  preservation (`get_set_other`), and padding confidentiality
  (`zero_padding_clears_pad_bit`).

## Proof obligations

| Obligation | Required artifact and refusal predicate |
| --- | --- |
| `RC-soundness` | Prove `credit_soundness`, `credit_frame_rule`, `credit_conservation`, and `finite_credit_implies_termination`; reject credit underflow or forged/duplicated tokens. |
| `RC-amortized` | Prove potential-transfer invariants (including two-stack queue `enqueue`/`dequeue` constant amortized credits); reject unbounded loops without decreasing potential. |
| `IT-monad-eutt` | Prove `ITree` monad and `interp` laws in minimal CIC strictly without `CoInductive`/`CoFixpoint`/`cofix`; reject any coinductive kernel construct. |
| `IT-productive` | Prove `guarded_iter` advances horizon fuel across every loop path; reject unguarded silent recursion (`RecCall` not behind `Tau`/`Vis`). |
| `LL-lens-laws` | Prove `get_set_same`, `set_set_same`, and pairwise `get_set_other` over declared bit ranges; reject overlapping or out-of-bounds fields. |
| `LL-padding-cheri` | Prove `zero_padding_preserves_field`, `zero_padding_clears_pad_bit`, and CHERI 128-bit granule alignment/disjointness; reject misaligned capability fields. |

## Qualification and implementation artifacts

| Component | Artifact | Role |
| --- | --- | --- |
| Rocq credit mechanization | [resource_credits.v](../../tools/rocq/resource_credits.v) | Zero-axiom `ResourceCredits` linear/amortized credit and two-stack queue proofs (`rocqchk`) |
| Credit checker prototype | [resource_credits.py](../../tools/toolchain/resource_credits.py) | Linear credit/potential verifier and Gallina budget emitter |
| Rocq ITree mechanization | [guarded_itrees.v](../../tools/rocq/guarded_itrees.v) | Cofixpoint-free step-indexed `GuardedITrees` monad, `guarded_iter`, and reactive echo proofs (`rocqchk`) |
| Guardedness/ITree prototype | [guarded_itrees.py](../../tools/toolchain/guarded_itrees.py) | Copattern guardedness checker, ITree simulator, and minimal-CIC emitter |
| Rocq layout lens mechanization | [layout_lenses.v](../../tools/rocq/layout_lenses.v) | Zero-axiom `LayoutLenses` bitfield get/set, frame, padding, and CHERI granule proofs (`rocqchk`) |
| Layout lens prototype | [layout_algebra.py](../../tools/toolchain/layout_algebra.py) | Bit-layout validator, runtime lens, and Gallina `.Model` lemma emitter |
| Backlog items | [Q25es](../../PLAN.md#q25es) · [Q25et](../../PLAN.md#q25et) · [Q25eu](../../PLAN.md#q25eu) | Linear credits, guarded ITrees, and bit-level layout tracks |
