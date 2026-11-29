# Slotted e-graphs and independent minimal-CIC kernel diversity

> Design for binder-aware equality saturation via slotted e-graphs and genuine
> multi-implementation proof-checking diversity over HoldFast's minimal CIC
> fragment beyond the [first-release verification boundary](../assurance/verification-strategy.md).

## Scope and boundary

Two orthogonal trust- and automation-hardening mechanisms strengthen HoldFast's
[proof-producing architecture](../assurance/verification-strategy.md#proposed-architecture):

1. **Slotted e-graphs** upgrade bounded congruence closure (complementing
   [VersionedEGraph](../../tools/toolchain/proof_certificates.py)) to track
   bound variables natively as explicit **slots**, unifying α-equivalent terms,
   saturating under `fun x => ...` binders and `.Model.All` quantifiers, and
   reconstructing capture-avoiding Gallina proof certificates.
2. **An independent minimal-CIC second proof checker** addresses the shared-TCB
   weakness noted in the [verification strategy](../assurance/verification-strategy.md#research-and-semantic-boundaries):
   because `rocq c` and `rocqchk` share Rocq's OCaml implementation, every
   minimal-CIC module is independently rechecked by a compact, isolated second
   kernel with zero shared OCaml or Rocq code.

<a id="slotted-e-graphs-for-binders"></a>

## Slotted e-graphs for binder-aware equality saturation

First-order e-graphs duplicate work across α-renamings and cannot reason
directly beneath binders without fragile de Bruijn shifting leaks. HoldFast's
slotted e-graph represents each child reference as an `AppliedId(eclass_id, slot_map)`
with canonical slot normalization:

- **Canonical α-hash-consing:** Inserting `SLam(x, App(f, x))` and
  `SLam(y, App(f, y))` produces the exact same canonical shape and merges into a
  single e-class automatically without an explicit α-rewrite rule.
- **Scoped rollback and budgets:** Trail-backed `push_version` / `pop_version`
  scopes isolate branch-local equations cleanly while enforcing bounded node,
  merge, and saturation iteration caps (`MAX_SLOTTED_NODES`,
  `MAX_SLOTTED_MERGES`, `MAX_SLOTTED_ITERS`).
- **Certificate soundness:** `explain(lhs, rhs)` extracts a shortest sequence of
  `CRefl`, `CSymm`, `CTrans`, `CCongrApp`, `CCongrLam`, `CBeta`, and explicit
  rewrite steps (`CRule`), which reconstructs a standard axiom-free Gallina proof
  term checked by both Rocq 9.3.0 and the independent minimal-CIC checker.
  Capture bugs (`lam x. x == lam x. y`) are structurally impossible under
  verified slot permutations (`slotted_cert_sound`).

<a id="independent-minimal-cic-second-checker"></a>

## Independent minimal-CIC second proof checker

Because HoldFast restricts emitted Gallina to a clean, predicative minimal-CIC
fragment, a standalone second checker fits in a compact, auditable Python module
with zero external theorem-prover code sharing:

- **Enforced minimal-CIC boundary:** Refuses `SProp`, universe/sort
  polymorphism (`Polymorphic`, `Cumulative`, `NonCumulative`),
  `CoInductive`/`CoFixpoint`, `Module Type`, primitive `Register`/`Primitive`,
  `vm_cast_no_check`, `native_cast_no_check`, `native_compute`,
  `Admitted`/`admit`, `Type in Type`, `Unset Guard`/`Unset Positivity`, and
  unledgered `Axiom`/`Parameter` declarations before parsing.
- **Core trusted checking algorithms:**
  1. **Predicative universe checking:** `Prop : Type(0)`, `Type(i) : Type(i+1)`,
     `Prod(_, Prop) : Prop`, and `Prod(Type(i), Type(j)) : Type(max(i, j))` with
     strict prohibition of `Type(i) : Type(i)` cycles (`no_type_in_type`), plus
     inductive constructor universe predicativity (`ctor_arg_fits`,
     `large_inductive_rejected`).
  2. **Strict positivity & `Prop` elimination checking:** Every inductive
     constructor domain checks delta-normalized (`whnf`) strict positivity
     (`strictly_positive_arg`), rejecting negative occurrences even behind
     transparent definitions, and restricts `Prop -> Type` large elimination to
     empty or single-constructor prop-argument inductives (`prop_elim_allowed`).
  3. **Structural fixpoint guard checking:** Every recursive `Fix` call must
     apply a strict structural subterm of the inductive `rec_arg` parameter at
     argument position `rec_arg` (`fix_call_guarded`, `fix_wrong_arg_rejected`),
     rejecting diverging `Fix f (n : nat) := f n` and argument-swapping exploits.
  4. **Fuel-bounded conversion (`whnf` / `convertible`):** Decides αβδιζ- plus
     η-conversion along with constructor-indexed `Match` branches and dependent
     motive instantiation.

Dual-kernel verification requires identical acceptance verdicts and closed
assumption sets from **both** Rocq (`rocq c` + `rocqchk`) and the independent
minimal-CIC checker.

### Local Gallina packages

Supply a root `.v` unit and its reachable local units with repeated
`--dependency` arguments. Each filename stem names a unique unit. Leading
`Require` declarations resolve qualified references, and `Require Import`
also exposes the unit's top-level declarations unqualified. The checker
resolves the dependency graph before checking declarations in each unit.
Missing units, cycles, unreachable inputs and unledgered assumptions fail.

```console
python tools/run.py holdfast-parser check-minicic Consumer.v --dependency Support.v --dual
```

The package check accepts up to 64 units of 65,536 bytes each and reports the
SHA-256 of each exact input and a digest of the ordered closure. With `--dual`,
Rocq compiles the same bytes in a fresh directory with scrubbed search paths,
and `rocqchk` checks the closure with an empty assumption allowance. The
package input uses the minimal-CIC Gallina subset. The ordinary mathematical
package emitter's library imports, Gallina prelude and tactics require a
wider checker or a compatible proof-term producer.
[Locked mathematical packages](../tooling/elaboration-prototype.md#locked-mathematical-packages)

## Proof obligations

| Obligation | Required artifact and refusal predicate |
| --- | --- |
| `SE-alpha` | Canonicalize α-equivalent binder terms into distinct `slot` nodes (`slot_idx`); refuse conflating free variables (even `"$slot_0"`) with bound slots. |
| `SE-cert-sound` | Prove `check_cert_sound` and `slotted_cert_sound` over explicit de Bruijn terms (`SEquiv`) and replay reconstructed `SlottedCert` Gallina proofs in Rocq; refuse unproved rewrites and budget overruns. |
| `SE-capture-avoid` | Prove `eval_subst_sound` and `beta_eval_sound` and reject variable-capture rewrites such as `lam x. x = lam x. y`. |
| `MC-universes` | Prove `no_type_in_type`, `prod_sort_predicative`, and `large_inductive_rejected`; reject `Type : Type`, impredicative large inductives, `SProp`, and `Polymorphic`. |
| `MC-positivity` | Prove strict-positivity refusal of negative recursive inductives (`strict_positivity_rejects_negative_rec`, `strict_positivity_rejects_nested_negative`) even behind delta definitions, plus `prop_or_elim_to_type_rejected`. |
| `MC-guard` | Enforce `fix_call_guarded` (`fix_wrong_arg_rejected`) rejecting unguarded or wrong-argument recursive `Fix` definitions while accepting structurally decreasing functions (`myadd`). |
| `MC-dual-check` | Cross-verify identical minimal-CIC Gallina modules in both Rocq 9.3.0 (`rocqchk`) and `minicic_checker` with empty assumption sets. |

## Qualification and implementation artifacts

| Component | Artifact | Role |
| --- | --- | --- |
| Rocq slotted soundness proof | [slotted_egraph_soundness.v](../../tools/rocq/slotted_egraph_soundness.v) | Zero-axiom `SlottedEGraphSoundness` β/λ-congruence and certificate checker soundness (`rocqchk`) |
| Slotted e-graph prototype | [slotted_egraph.py](../../tools/toolchain/slotted_egraph.py) | Canonical-slot α-hash-consing, versioned saturation, shortest-path `explain`, and Gallina emitter |
| Rocq minimal-CIC spec | [minicic_spec.v](../../tools/rocq/minicic_spec.v) | Zero-axiom `MiniCicSpec` universe non-circularity and negative-inductive refusal specification (`rocqchk`) |
| Independent second kernel | [minicic_checker.py](../../tools/toolchain/minicic_checker.py) | Standalone minimal-CIC typechecker, Gallina parser, positivity/guard checker, and SHA-256 verdicts |
| Backlog items | [Q25ev](../../PLAN.md#q25ev) · [Q25ew](../../PLAN.md#q25ew) | Slotted e-graph and independent kernel diversity tracks |
