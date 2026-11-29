# Modal unification and two-level staged polymorphism

> Design for unifying HoldFast's ownership, capture, handler, and grade modes
> and eliminating duplicated APIs through compile-time mode and effect-row
> polymorphism beyond the [first-release subset](../language/first-release.md#release-boundary).

## Scope and boundary

HoldFast keeps its [orthogonal semantic dimensions](graded-foundation.md#dimensions-and-lawful-domains)
distinct in semantics while reducing surface signature proliferation through two
complementary mechanisms:

1. **Modal and adjoint unification** folds parameter loan modes (`in`, `ref`,
   `out`, `owned`), region/locality placement (`'r`), closure capture sets
   (`captures C`), contention/portability properties, and handler capabilities
   into one structured product modal lattice plus adjoint `Lock`/`Unlock`
   modalities over [GradedCore](graded-foundation.md#scope-and-research-boundary).
2. **Two-level compile-time polymorphism (2LTT staging)** abstracts over modal
   coordinates (`mode m`) and closed effect rows (`effects E`) strictly at
   compile time, specializing all call sites to monomorphic zero-cost machine
   signatures with proof-carrying specialization receipts.

These extensions never weaken [core soundness](../language/core-design.md#decision-and-boundary):
modes never synthesize exclusive runtime permission without linear/fractional
witnesses in `Delta`, and mode/effect polymorphism introduces zero runtime
dictionaries or dynamic dispatch.

<a id="modal-and-adjoint-unification"></a>

## Modal and adjoint unification

A HoldFast modal coordinate is a five-axis product ordered componentwise by
weakening subtyping (`a <= b` means a value of mode `a` is valid where mode `b`
is expected):

| Axis | Subtyping order (`from <= to`) | Role in HoldFast |
| --- | --- | --- |
| `Locality` | `Global <= Local` | Globals enter region-scoped blocks; `Local` (`'r`) never escapes to `Global` without mode crossing |
| `Uniqueness` | `Unique <= Aliased` | Exclusive (`ref`/`owned`) relaxes to shared (`in`), never vice versa |
| `Linearity` | `Many <= Once` | Repeatable values coerce to affine/linear consumers, never `Once` to `Many` |
| `Contention` | `Contended <= Shared <= Uncontended` | Thread-safe contended access coerces down to single-task uncontended use |
| `Portability` | `Portable <= Nonportable` | Portable captures cross `spawn` boundaries cleanly; `Nonportable` stays task-local |

Each mode-bearing binding also carries an explicit reachability capture set
`C : CaptureSet` over capability/place identifiers. Lowering from HoldFast's
[synchronous modes](../language/core-design.md#decision-and-boundary) and
[handler capabilities](handlers-async.md#boundary-and-shared-resource-interface)
follows a deterministic projection:

- `owned T`: `Global`, `Unique`, `Once`, `Uncontended`, `Portable` (for pure values).
- `in<'r> T`: `Aliased`, `Many`, bounded by `'r` (`Local` when `'r` is stack/frame-scoped).
- `ref<'r> T`: `Unique`, `Once` (exclusive borrow linear within `'r`), `Uncontended`, `Nonportable`.
- `captures C`: records exact reachable free capabilities; migrating a closure to
  `Global` or `Portable` requires every element of `C` to satisfy subtyping or mode-cross.

### Mode crossing and adjoint boundaries

Mode crossing (`can_cross(shape, from_mode, to_mode)`) relaxes restricted
modal axes safely when value representation guarantees semantic irrelevance:

- `ShapeScalar` (machine integers, `bool`, zero-sized tokens) and
  `ShapeImmutableFlat` cross safely across `Locality`/`Linearity`/`Contention`/`Portability`
  from `Local`/`Once`/`Nonportable` toward `Global`/`Many`/`Portable`
  (`ShapeImmutableFlat` still enforces `uniq_le` so `Aliased` never forges `Unique`).
- `ShapeMutableRef` and `ShapeCapability` (CHERI authorities, linear handler
  resumptions, exclusive loans) are strictly refused from mode-crossing
  `Local -> Global` or `Aliased -> Unique`, preventing region or authority escape.

Adjoint `lock_mode` / `unlock_mode` (`Lock(C, m)` / `Unlock(m)`) form a verified
Galois connection (`lock_unlock_galois`, `unlock_lock_counit`, `lock_unlock_unit`)
connecting external host contexts (`Global`, unrestricted) to region-delimited
local blocks (`Local`, capture-tracked) and unify handler `perform` capabilities
with reachability typing.

<a id="two-level-staged-polymorphism"></a>

## Two-level compile-time mode and effect-row polymorphism

A **staged template** declares compile-time stage parameters `(mode m, effects E)`
constrained by explicit lattice bounds and effect upper bounds, using
strict two-level type theory (2LTT):

```text
template fn Get<mode m in [In, Ref], effects E <= {reads(self)}>
  (m Buffer self, usize idx) -> m Element effects E;
```

- **Stage discipline:** Stage variables (`SMVar`, `SEVar`) exist strictly in
  `StageExpr`/`StageTy`. After specialization (`specialize_ty`, `specialize_expr`),
  the emitted `ObjTy`/`ObjExpr` contain **zero** stage variables
  (`specialize_ty_stage_free`, `erased_object_stage_free`, contrasted with
  `stage_var_not_stage_free`).
- **Symbolic body soundness:** Template checking (`TemplateTyped`) rejects any body that uses an
  exclusive/mutating operation (`SEMutWrite`) unless every
  admitted mode instantiation allows mutation (`unconstrained_mode_cannot_mutate`),
  and rejects any effect not permitted by `max_eff`.
- **Pure specialization:** Instantiating `E = {}` produces an object function with
  verified zero runtime effects (`pure_instantiation_has_no_effects`) and binds a
  deterministic SHA-256 `SpecializationReceipt`.

## Proof obligations

| Obligation | Required artifact and refusal predicate |
| --- | --- |
| `MA-lattice` | Partial-order (`refl`, `antisym`, `trans`) and join/meet semilattice laws over the five mode axes, `lock_unlock_galois`, and `CaptureSet` inclusion; reject any non-monotonic coercion. |
| `MA-crossing` | Prove `ShapeScalar` / `ShapeImmutableFlat` safe `Local -> Global` crossing (`mode_cross_scalar_global`, `mode_cross_immutable_flat_local_to_global`), `Aliased -> Unique` refusal, and `ShapeMutableRef` / `ShapeCapability` crossing refusal across `Local -> Global`. |
| `MA-capture-escape` | Prove `modal_typed_closure_valid` and `local_capture_cannot_escape_global` so no `Local` capture identifier escapes into a `Global`-moded closure; reject escape at the binding/return span. |
| `SP-staging` | Prove `stage_var_not_stage_free`, `specialize_ty_stage_free`, and `erased_object_stage_free` so runtime code never depends on unresolved stage variables. |
| `SP-preservation` | Prove symbolic template well-typedness implies well-typedness of every constraint-satisfying monomorphic instance (`instantiate_preserves_typing`); reject unconstrained `Unique`/mutation access. |
| `SP-effect-row` | Prove effect-row monotonicity (`effect_row_sub_monotonic`) and exact pure-instantiation effect absence (`pure_instantiation_has_no_effects`); reject any hidden effect exceeding the declared upper bound. |

## Qualification and implementation artifacts

| Component | Artifact | Role |
| --- | --- | --- |
| Rocq modal mechanization | [modal_adjoint.v](../../tools/rocq/modal_adjoint.v) | Zero-axiom `ModalAdjoint` semilattice, capture set, crossing, and escape-freedom proofs (`rocqchk`) |
| Modal checker prototype | [modal_algebra.py](../../tools/toolchain/modal_algebra.py) | Five-axis `Mode`, `CaptureSet`, crossing rules, and surface mode lowering |
| Rocq 2LTT mechanization | [staged_polymorphism.v](../../tools/rocq/staged_polymorphism.v) | Zero-axiom `StagedPolymorphism` template typing, stage erasure, and safety theorems (`rocqchk`) |
| Staged specializer prototype | [staged_poly.py](../../tools/toolchain/staged_poly.py) | Symbolic template checker, monomorphic specializer, and SHA-256 specialization receipts |
| Backlog items | [Q25en](../../PLAN.md#q25en) · [Q25eo](../../PLAN.md#q25eo) | Frontier modal/staged qualification tracks |
