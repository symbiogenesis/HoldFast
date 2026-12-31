# SPDX-License-Identifier: Apache-2.0
"""Replay the [verified fragment](../rocq/minicic_core.v) over the [map bridge](MapCore.v)."""

from pathlib import Path
from time import perf_counter_ns

from toolchain import minicic_checker as checker
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.minicic_witness import _term, arithmetic_runs

_CORE = Path(__file__).resolve().parents[1] / "rocq" / "minicic_core.v"
_MAP = Path(__file__).with_name("MapCore.v")
_CORE_THEOREMS = (
    "normal_exact", "conversion_exact", "checker_exact", "optimization_exact",
    "checks_ext", "lookup_in", "hit_exact", "memo_exact", "reduction_reuse", "with_indices_exact",
    "conversion_reuse", "cached_checker_exact", "reuse_both_answers",
    "bounded_memo_exact", "bounded_trace_exact", "bounded_checker_exact",
    "Fusion.lift_add", "Fusion.skip_lifted", "Fusion.fuse_one", "Fusion.fusion_exact",
    "Fusion.outer_first", "Fusion.contract_exact",
    "Fusion.Resident.quote_injective", "Fusion.Resident.quote_shift", "Fusion.Resident.quote_replace",
    "Fusion.Resident.ordinary_exact", "Fusion.Resident.slot_bound", "Fusion.Resident.pick_exact",
    "Fusion.Resident.cache_preserved", "Fusion.Resident.instantiate_exact", "Fusion.Resident.optimize_exact",
    "Fusion.Resident.select_exact", "Fusion.Resident.dispatch_exact", "Fusion.Resident.dispatch_progress",
    "Fusion.Resident.blocks_exact", "Fusion.Resident.changing_depth", "Fusion.Resident.stale_depth",
    "Fusion.Resident.over_application",
    "model_sound", "accepted_valid", "consistency", "round_trip", "canonical",
    "encode_injective", "replay_exact", "replay_valid", "unpack_pack", "byte_round_trip",
    "replay_bytes_exact", "replay_bytes_valid", "refuse_truncated_word",
    "take_sound", "take_complete", "discharge_sound", "pending_sound", "discharge_complete",
    "batch_exact", "batch_order_independent", "batch_refusals",
    "Ordered.consume_worker", "Ordered.ranges_exact", "Ordered.fetch_exact",
    "Ordered.completion_order", "Ordered.first_failure", "Ordered.serial_publishes",
    "Ordered.consume_complete", "Ordered.publication_exact", "Ordered.certificate_publication",
    "Ordered.failure_and_missing",
    "compose_open_equalities", "apply_bound_congruence", "refuse_bad_chain",
    "refuse_convertible_replacement", "refuse_bad_stream",
    "Dependent.conv_refl", "Dependent.conv_sym", "Dependent.conv_trans", "Dependent.transport",
    "Dependent.symmetric", "Dependent.expose_conversion", "Dependent.product_inversion",
    "Dependent.product_not_sort", "Dependent.abstract_inversion", "Dependent.beta_preservation",
    "Dependent.weak_head_preservation", "Dependent.converted_beta",
    "Dependent.head_step_exact", "Dependent.whnf_exact", "Dependent.apply_step", "Dependent.apply_stuck",
    "Dependent.whnf_total", "Dependent.whnf_more_fuel", "Dependent.cached_whnf_exact",
    "Dependent.cached_whnf_preserves_type", "Dependent.refuse_stale_whnf", "Dependent.bounded_whnf_exact",
)
_ARITHMETIC_THEOREMS = (
    "checked_exact", "expand_intro", "expand_cases", "expand_elim", "scan_exact", "literal_exact",
    "reduce_exact", "charged", "reads_extend", "stable", "transcript",
    "Conversion.add_steps", "Conversion.le_steps", "Conversion.eq_steps", "Conversion.lt_steps",
    "Conversion.primitives", "Conversion.read_steps", "Conversion.shortcut", "Conversion.calls",
)
_MAP_THEOREMS = (
    "Calls.denote", "Calls.derive", "Calls.operation_exact", "Calls.correct", "Calls.replay",
    "numeral_exact", "code_exact", "truth_exact", "unit_exact", "product_exact", "pair_exact",
    "same_iff", "choose_exact", "and_exact", "not_exact", "add_exact", "leb_exact", "ltb_exact",
    "eqb_exact", "ne_exact", "read_repeat", "read_fill", "read_set", "read_roster",
    "reify_add", "reify_leb", "reify_ltb", "reify_eqb", "closed_arithmetic_exact",
    "off_shift_exact", "native_frame", "checked_join", "frame", "read_correct", "at_eight", "at_twelve",
    "at_thirteen", "at_seventeen", "at_six", "at_seven",
    "changed_hour_refused", "changed_result_refused", "roster_batch",
)

# Instantiate the independent statements before the assumption audit.
_STATEMENTS = """From Stdlib Require Import Lists.List Sorting.Permutation.
Require Import minicic_core minicic_arithmetic.
Import MiniCore ListNotations.
Module AuditArithmetic.
Import Arithmetic.
Definition audit_recognition : forall e op a b fuel r,
  reduce e op a b fuel = Some r <->
  Declared e op /\\ reserve <= fuel /\\
  exists x y, Operand e (Nat.div2 (fuel - reserve)) a x /\\
    Operand e (Nat.div2 (fuel - reserve)) b y /\\ (op = Add -> x+y <= 128) /\\
    r = result op x y := reduce_exact.
Definition audit_charge : forall e op a b fuel r, reduce e op a b fuel = Some r ->
  exists x y v w c d, Reads e a x v c /\\ Reads e b y w d /\\
    v + w <= 512 /\\ reserve + c + d <= fuel /\\ r = result op x y := charged.
Definition audit_prefix : forall e f op a b fuel more r, Extends e f -> fuel <= more ->
  reduce e op a b fuel = Some r -> reduce f op a b more = Some r := stable.
Definition audit_shortcut : forall e op a b fuel r, reduce e op a b fuel = Some r ->
  Conversion.Steps e (Fusion.Resident.Apply (Fusion.Resident.Apply
    (Fusion.Resident.Constant (symbol op)) a) b) r fuel := Conversion.shortcut.
Definition audit_events : forall rows, forallb agrees rows = true ->
  Forall Conversion.Converts rows := Conversion.calls.
End AuditArithmetic.
Definition audit_types :
  forall g p a, checks compare_types g p a = true <-> HasType g p a := checker_exact.
Definition audit_optimization :
  forall g p a, checks fast_compare g p a = checks compare_types g p a := optimization_exact.
Definition audit_reduction : forall c x, ValidCache normal c ->
  let '(y, next) := reduce_index c x in
  y = normal x /\\ ValidCache normal next /\\ incl c next /\\ lookup index_dec next x = Some y
  := reduction_reuse.
Definition audit_conversion : forall n c a b,
  ValidCache normal n -> ValidCache compare_pair c ->
  let '(v, next) := compare_memo n c (a, b) in
  (v = true <-> Conv a b) /\\ ValidCache compare_pair next /\\ incl c next /\\
    lookup pair_dec next (a, b) = Some v := conversion_reuse.
Definition audit_cached : forall n c,
  ValidCache normal n -> ValidCache compare_pair c ->
  forall g p a, checks (cached_compare n c) g p a = checks compare_types g p a
  := cached_checker_exact.
Definition audit_bounded :
  forall (K V : Type) (dec : forall x y : K, {x = y} + {x <> y})
    (run : K -> option V) cap c spent k,
    (length c <= cap /\\ forall x y, In (x, y) c -> run x = Some y) ->
    let '(answer, next, used) := bounded_memo dec run cap c spent k in
    answer = run k /\\ (length next <= cap /\\ forall x y, In (x, y) next -> run x = Some y) /\\
    (spent = true -> used = true) /\\ (answer = None -> next = c /\\ used = spent)
  := @bounded_memo_exact.
Definition audit_bounded_checker : forall cap n c spent,
  ValidCache normal n -> ValidCache compare_pair c -> length c <= cap ->
  forall g p a, checks (bounded_compare cap n c spent) g p a = checks compare_types g p a
  := bounded_checker_exact.
Definition audit_fusion : forall args d t,
  Fusion.fused d args t = Fusion.sequential d args t := Fusion.fusion_exact.
Definition audit_beta : forall args fuel body,
  Fusion.contract fuel args body =
  if Nat.leb (length args) fuel then Some (Fusion.fused 0 (rev args) body, fuel - length args) else None
  := Fusion.contract_exact.
Module AuditFusion.
Import Fusion.Resident.
Definition audit_injective : forall x y, quote x = quote y -> x = y := quote_injective.
Definition audit_slots : forall args c, valid args c ->
  forall k d v, c k = Some (d,v) -> k < length args := slot_bound.
Definition audit_cache : forall args d t c, valid args c ->
  let '(v,next) := instantiate args d t c in
  quote v = Fusion.sequential d (map quote args) (quote t) /\\ valid args next
  := instantiate_exact.
Definition audit_optimization : forall args fn body fuel, Prefix (length args) fn body ->
  optimize fuel args body = ordinary fuel args fn := optimize_exact.
Definition audit_selection : forall fuel fn args,
  let '(v,rest,n) := dispatch fuel fn args in
  serial n v rest = serial fuel fn args := dispatch_exact.
Definition audit_full : forall rounds fuel fn args, fuel <= rounds ->
  blocks rounds fuel fn args = serial fuel fn args := blocks_exact.
End AuditFusion.
Definition audit_consistency :
  forall p, checks fast_compare [] p Bot = false := consistency.
Definition audit_wire :
  forall a w, replay_bytes a w = true <-> exists p, w = pack (encode a p) /\\ HasType [] p a := replay_bytes_exact.
Definition audit_validity :
  forall a w, replay_bytes a w = true -> forall rho sigma, holds rho sigma a := replay_bytes_valid.
Definition audit_pending : forall finished pending rest,
  discharge finished pending = Some rest ->
  (Forall Verified pending <-> Forall Verified rest) := pending_sound.
Definition audit_batch : forall requested finished published,
  batch requested finished = Some published <-> published = requested /\\
    Permutation requested finished /\\ Forall (fun t => exists p,
      evidence t = pack (encode (goal t) p) /\\ HasType [] p (goal t)) requested := batch_exact.
Definition audit_schedules : forall requested xs ys, Permutation xs ys ->
  batch requested xs = batch requested ys := batch_order_independent.
Module AuditOrdered.
Import Ordered.
Definition audit_packets : forall gen ranges replies out,
  publish (settle gen ranges replies) = Some out <->
  out = concat ranges /\\ Forall2 (aligned gen) ranges replies := publication_exact.
Definition audit_completion : forall gen run jobs requested finished,
  Permutation requested finished ->
  settle gen (map jobs requested)
    (map (fetch gen (delivered gen run jobs finished)) requested) =
  serial run (concat (map jobs requested)) := completion_order.
Definition audit_failure : forall run prefix t tail cost why,
  Forall (ok run) prefix -> run t = Result cost (Some why) ->
  serial run (prefix ++ t :: tail) =
  fold_right (fun u next => Charged u (work (run u)) next) (Failed t cost why) prefix
  := first_failure.
Definition audit_certificate : forall gen jobs requested finished,
  Permutation requested finished ->
  let ranges := map jobs requested in
  let replies := map (fetch gen (delivered gen verify jobs finished)) requested in
  publish (settle gen ranges replies) = Some (concat ranges) <->
  Forall Verified (concat ranges) := certificate_publication.
End AuditOrdered.
Module AuditDependent.
Import MiniCore.Dependent.
Definition audit_products : forall a b c d, Converts (Pi a b) (Pi c d) ->
  (forall i, Conv (a i) (c i)) /\\ (forall i, Converts (b i) (d i)) := product_inversion.
Definition audit_disjoint : forall a b, ~ Converts (Pi a b) Sort := product_not_sort.
Definition audit_beta : forall g body a b i p,
  Typed g (Abstract body) (Pi a b) -> HasType g p (a i) -> Typed g (body i p) (b i)
  := beta_preservation.
Definition audit_preservation : forall g e t, Typed g e t ->
  forall next, WeakHead e next -> Typed g next t := weak_head_preservation.
Definition audit_head_step : forall e u, head_step e = Some u <-> WeakHead e u := head_step_exact.
Definition audit_whnf : forall n e v, whnf n e = Some v <-> NormalWithin n e v := whnf_exact.
Definition audit_bounded_whnf : forall env cap c spent qs,
  HeadCache env c -> length c <= cap ->
  let run := fun q => whnf (budget q) (source env q) in
  bounded_trace request_dec run cap c spent qs = map run qs := bounded_whnf_exact.
Definition audit_total : forall e, exists n v, whnf n e = Some v := whnf_total.
Definition audit_fuel : forall n e v, whnf n e = Some v ->
  forall m, n <= m -> whnf m e = Some v := whnf_more_fuel.
Definition audit_whnf_cache : forall env c q, HeadCache env c ->
  let '(answer, next) := cached_whnf env c q in
  answer = whnf (budget q) (source env q) /\\ HeadCache env next /\\ incl c next /\\
    match answer with Some v => lookup request_dec next q = Some v | None => next = c end
  := cached_whnf_exact.
Definition audit_whnf_type : forall env c q g t v,
  HeadCache env c -> Typed g (source env q) t ->
  fst (cached_whnf env c q) = Some v -> Typed g v t := cached_whnf_preserves_type.
End AuditDependent.
"""
_MAP_STATEMENTS = r"""Require Import MapKernel Provider Roster MapCore.
Import MapBridge.
Definition audit_calls : forall rows, forallb Arithmetic.agrees rows = true ->
  Forall Calls.Interprets rows := Calls.replay.
Definition audit_call : forall ev, Arithmetic.Valid ev ->
  let e := Arithmetic.before ev in
  Arithmetic.Declared e (Arithmetic.op ev) /\
  exists x y, Calls.Denotes e (Arithmetic.left ev) x /\ Calls.Denotes e (Arithmetic.right ev) y /\
    Arithmetic.answer ev = Calls.apply_map (Arithmetic.op ev) x y := Calls.correct.
Definition audit_roster_batch :
  batch roster_jobs (rev roster_jobs) = Some roster_jobs := roster_batch.
Definition audit_same :
  forall (A : Type) (x y : A), same A x y <-> x = y := same_iff.
Definition audit_choose :
  forall (A : Type) b (x y : A), choose A b x y = if truth b then x else y := choose_exact.
Definition audit_pair :
  forall (A B : Type) (p : mprod A B), mfst A B p = fst (pair_of A B p) /\
  msnd A B p = snd (pair_of A B p) /\ mpair A B (fst (pair_of A B p)) (snd (pair_of A B p)) = p
  := product_exact.
Definition audit_add :
  forall x y, code (madd x y) = Nat.add (code x) (code y) := add_exact.
Definition audit_leb :
  forall x y, truth (mleb x y) = Nat.leb (code x) (code y) := leb_exact.
Definition audit_ltb :
  forall x y, truth (mltb x y) = Nat.ltb (code x) (code y) := ltb_exact.
Definition audit_eqb :
  forall x y, truth (meqb x y) = Nat.eqb (code x) (code y) := eqb_exact.
Definition audit_reify_add :
  forall x y, numeral (Nat.add x y) = madd (numeral x) (numeral y) := reify_add.
Definition audit_reify_leb :
  forall x y, bit (Nat.leb x y) = mleb (numeral x) (numeral y) := reify_leb.
Definition audit_reify_ltb :
  forall x y, bit (Nat.ltb x y) = mltb (numeral x) (numeral y) := reify_ltb.
Definition audit_reify_eqb :
  forall x y, bit (Nat.eqb x y) = meqb (numeral x) (numeral y) := reify_eqb.
Definition audit_closed_arithmetic : forall k (e : closed k),
  reify k (eval_native e) = eval_compact e := closed_arithmetic_exact.
Definition audit_roster : forall m s a b h,
  Provider_Read mnat (Roster_AssignDay m s a b) h =
  if andb (Nat.leb (code s + 5) (code h)) (Nat.ltb (code h) (code s + 9)) then b
  else if andb (Nat.leb (code s) (code h)) (Nat.ltb (code h) (code s + 4)) then a
  else Provider_Read mnat m h := read_roster.
Definition audit_frame : forall m s a b h,
  code h < code (Provider_Map_Size mnat m) ->
  ~ (code s <= code h /\ code h < code s + 4) ->
  ~ (code s + 5 <= code h /\ code h < code s + 9) ->
  Provider_Read mnat (Roster_AssignDay m s a b) h = Provider_Read mnat m h := native_frame.
"""


def _certificates() -> dict[str, bytes]:
    """Write proof inputs independently of the verified printer. All trial words fit one byte."""
    # Arrows over two equalities with their shared middle index. Bind both
    # premises, then compose the two de Bruijn references in order.
    left = bytes([5, 0, 16, 0, 17])
    right = bytes([5, 0, 17, 0, 18])
    target = bytes([5, 0, 16, 0, 18])
    goal = bytes([6]) + left + bytes([6]) + right + target
    proof = bytes([8]) + left + bytes([8]) + right + bytes([13, 7, 17, 7, 16])
    certificates = {"join_evidence": goal + proof}
    for name, hour, value in (
        ("first_evidence", 8, 1), ("gap_evidence", 12, 0), ("second_evidence", 13, 2),
        ("end_evidence", 17, 0), ("before_evidence", 6, 5), ("start_evidence", 7, 4),
        ("changed_hour", 18, 0), ("changed_result", 12, 1),
    ):
        # Assume the observed result at this hour and return that evidence.
        atom = bytes([5, 0, 16 + hour, 1, 16 + value])
        certificates[name] = bytes([6]) + atom + atom + bytes([8]) + atom + bytes([7, 16])
    return certificates


def _quote(certificates: dict[str, bytes]) -> bytes:
    lines = ["From Stdlib Require Import Lists.List Strings.Byte.", "Import ListNotations."]
    for name, data in certificates.items():
        encoded = "; ".join(f"Byte.x{b:02x}" for b in data)
        lines.append(f"Definition {name} : list byte := [{encoded}].")
    return ("\n".join(lines) + "\n").encode("ascii")


def _fusion_runs(kernel: bytes) -> tuple[str, list[str], dict[str, int]]:
    """Replay selected calls of the executable beta reducer in the independent formal model."""
    env = checker.MiniCicEnv(reference=True)
    checker._GallinaKernelModuleParser(kernel.decode("utf-8"), env, unit="MapKernel").parse_module()
    local, prop = checker.Rel, checker.PropSort()
    nat, zero = checker.Ind("MapKernel.mnat"), checker.Ctor("MapKernel.mnat", 0)
    one = checker.App(checker.Ctor("MapKernel.mnat", 1), zero)
    branch = checker.MatchBranch(2, checker.App(local(4), local(5)))
    inspect = checker.Match("pair", local(2), local(3), (checker.MatchBranch(0, local(2)), branch))
    nested = checker.LetIn("v", local(1), local(0), checker.Fix("f", 1, local(2), inspect))
    bind = checker.Lam("x", prop, checker.Lam("y", local(0), checker.Prod("z", local(1), nested)))
    identity = checker.Lam("i", checker.TypeSort(1), local(0))
    head = checker.Lam("x", prop, checker.Lam("y", prop, local(1)))
    yes = checker.Ctor("MapKernel.mbool", 0)
    equality = checker.Const("MapKernel.same_refl")
    proof = checker.App(checker.App(equality, nat), zero)
    cases: list[tuple[str, checker.Term, list[checker.Term], int]] = [
        ("scope", bind, [local(3), checker.App(local(0), local(1))], 4),
        ("extra", head, [identity, local(3), local(7)], 2),
        ("partial", env.defs["MapKernel.choose"].body, [nat, yes], 6),
        ("limited", env.defs["MapKernel.choose"].body, [nat, yes, zero, one], 3),
        ("choice", env.defs["MapKernel.choose"].body, [nat, yes, zero, one], 6),
        ("projection", env.defs["MapKernel.mfst"].body, [nat, prop, local(0)], 4),
        ("transitive", env.defs["MapKernel.same_trans"].body, [nat, zero, zero, zero, proof, proof], 7),
    ]
    symbols: dict[str, int] = {}
    lines = ["Module FusionRuns.", "Import Fusion.Resident."]
    names = []
    for label, fn, args, fuel in cases:
        if not isinstance(fn, checker.Lam):
            raise TypeError(f"expected a lambda at {label}")
        fast, count = checker._fused_beta(checker.MiniCicEnv(), fn, args, fuel)
        if not 2 <= count <= min(fuel, len(args)):
            raise ValueError(f"invalid fusion length at {label}")
        ordinary: checker.Term = fn
        core: checker.Term = fn
        for arg in args[:count]:
            if not isinstance(ordinary, checker.Lam) or not isinstance(core, checker.Lam):
                raise TypeError(f"invalid lambda prefix at {label}")
            ordinary = checker.subst(0, arg, ordinary.body)
            core = core.body
        cache: dict[int, tuple[int, checker.Term]] = {}
        direct = checker._instantiate(core, tuple(args[:count]), cache)
        if direct != fast or fast != ordinary or not cache.keys() <= set(range(count)):
            raise ValueError(f"beta agreement failed at {label}")
        slots = ["None"] * count
        for slot, (depth, value) in cache.items():
            slots[slot] = f"Some ({depth}, {_term(value, symbols)})"
        actuals = "; ".join(_term(arg, symbols) for arg in args)
        lines.extend((
            f"Module Run_{label}.",
            f"Definition input := {_term(fn, symbols)}.",
            f"Definition args := [{actuals}].",
            f"Definition expected := {_term(fast, symbols)}.",
            f"Definition body := {_term(core, symbols)}.",
            "Example agreement :",
            f"  select args {fuel} input = (firstn {count} args, body, skipn {count} args) /\\",
            f"  dispatch {fuel} input args = (expected, skipn {count} args, {fuel - count}) /\\",
            f"  ordinary {fuel} (firstn {count} args) input = Some (expected, {fuel - count}) /\\",
            f"  map (snd (instantiate (rev (firstn {count} args)) 0 body empty)) (seq 0 {count}) =",
            f"    [{'; '.join(slots)}].",
            "Proof. repeat split; reflexivity. Qed.",
            f"End Run_{label}.",
        ))
        names.append(f"FusionRuns.Run_{label}.agreement")
    lines.append("End FusionRuns.")
    return "\n".join(lines) + "\n", names, symbols


def _ordered_runs() -> tuple[str, list[str]]:
    """Check exact worker rows against individual executions with one immutable prefix."""
    prefix = checker.MiniCicEnv()
    prop, ty = checker.PropSort(), checker.TypeSort(0)
    prefix.add_definition(checker.DefDecl("A", ty, prop))
    declarations = (
        checker.DefDecl("a", ty, checker.Const("A")),
        checker.DefDecl("b", ty, prop),
        checker.DefDecl("c", ty, checker.Prod("x", prop, ty)),
        checker.DefDecl("d", ty, checker.Const("A")),
        checker.DefDecl("e", prop, prop),
    )
    indices = {decl: i for i, decl in enumerate(declarations)}
    diagnostics: dict[tuple[str, str], int] = {}

    def row(work: checker.MiniCicWork, hits: int, arithmetic: int, error: Exception | None) -> str:
        counts = [hits, arithmetic, *vars(work).values()]
        cause = "None"
        if error is not None:
            key = (type(error).__name__, str(error))
            if isinstance(error, (checker.ExhaustedError, RecursionError)):
                tag = "Exhausted"
            elif isinstance(error, checker.UnsupportedError):
                tag = "Unsupported"
            else:
                tag = "Denied"
            cause = f"(Some ({tag} {diagnostics.setdefault(key, len(diagnostics))}))"
        return f"Result [{'; '.join(map(str, counts))}] {cause}"

    lines = ["Module OrderedRuns.", "Import Ordered.", "Definition job n := Task n Bot [].",
             "Definition answer (t : task) : result := match slot t with"]
    for i, decl in enumerate(declarations):
        env = prefix._copy_prefix()
        error = None
        try:
            env.add_definition(decl)
        except checker.MiniCicError as exc:
            error = exc
        lines.append(f"| {i} => {row(env.work, env.memo_hits, env.arithmetic_hits, error)}")
    lines.append("| _ => Result [] (Some (Exhausted 0)) end.")
    names = []
    for name, ranges, failure in (
        ("all_pass", ((0,), (1, 3)), None),
        ("first_error", ((0, 2, 1), (3, 4)), (2, 0)),
        ("last_error", ((0, 1), (3, 4)), (4, 1)),
    ):
        groups, packets = [], []
        for slots in ranges:
            groups.append("[" + "; ".join(f"job {i}" for i in slots) + "]")
            token, rows = checker._check_bundle(17, prefix, tuple(declarations[i] for i in slots))
            entries = [
                f"(job {indices[r.decl]}, {row(r.work, r.memo_hits, r.arithmetic_hits, r.error)})" for r in rows
            ]
            packets.append(f"({token}, [{'; '.join(entries)}])")
        published, trace = "Some (concat groups)", "Complete"
        jobs = [i for slots in ranges for i in slots]
        if failure is not None:
            slot, diagnostic = failure
            published = "None"
            trace = f"Failed (job {slot}) (work (answer (job {slot}))) (Denied {diagnostic})"
            jobs = jobs[:jobs.index(slot)]
        for i in reversed(jobs):
            trace = f"Charged (job {i}) (work (answer (job {i}))) ({trace})"
        lines.extend((
            f"Module Run_{name}.",
            f"Definition groups := [{'; '.join(groups)}].",
            f"Definition replies := [{'; '.join(packets)}].",
            "Example agreement :",
            "  replies = map (bundle 17 answer) groups /\\",
            "  settle 17 groups replies = serial answer (concat groups) /\\",
            f"  settle 17 groups replies = {trace} /\\",
            f"  publish (settle 17 groups replies) = {published}.",
            "Proof. repeat split; reflexivity. Qed.",
            f"End Run_{name}.",
        ))
        names.append(f"OrderedRuns.Run_{name}.agreement")
    lines.append("End OrderedRuns.")
    return "\n".join(lines) + "\n", names


def replay(
    directory: Path, *, maps: bool, accepted: list[checker.ArithmeticFold] | None = None,
    rejected: list[checker.ArithmeticFold] | None = None,
) -> dict[str, object]:
    """Audit the core alone or in the fresh directory of the previously compiled map units."""
    started = perf_counter_ns()
    certificates = _certificates() if maps else {}
    if maps != bool(accepted) or maps != bool(rejected):
        raise ValueError("map replay requires both arithmetic transcripts")
    units_to_check = [_CORE, _CORE.with_name("minicic_arithmetic.v")]
    sources = [(p.name, p.read_bytes()) for p in units_to_check]
    if maps:
        sources.extend([("MapCertificates.v", _quote(certificates)), (_MAP.name, _MAP.read_bytes())])
    for name, source in sources:
        text = source.decode("utf-8")
        if solver_ledger.ledger(text):
            raise ValueError(f"unexpected assumptions in {name}")
    compiler = [*proofenv.rocq_command(), "-q"]
    digests = rocq_cache.materialize_units(
        directory, sources, compiler=compiler,
        compile_fn=rocq_cache.compile_minicic_unit, use_default_cache=False,
    )
    names = [f"MiniCore.{name}" for name in _CORE_THEOREMS]
    names.extend(f"Arithmetic.{name}" for name in _ARITHMETIC_THEOREMS)
    kernel = ((directory if maps else _MAP.parent) / "MapKernel.v").read_bytes()
    runs, run_names, symbols = _fusion_runs(kernel)
    ordered, jobs = _ordered_runs()
    header = _STATEMENTS + runs + ordered
    names.extend(run_names)
    names.extend(jobs)
    if maps:
        header += _MAP_STATEMENTS
        names.extend(f"MapBridge.{name}" for name in _MAP_THEOREMS)
    transcript, calls, arithmetic = arithmetic_runs(kernel, accepted or [], rejected or [])
    header += transcript
    names.extend(calls)
    audit = header + "".join(f"Print Assumptions {name}.\n" for name in names)
    audit_path = directory / "AuditMiniCore.v"
    audit_path.write_bytes(audit.encode("utf-8"))
    report = rocq_cache.compile_minicic_unit(compiler, directory, audit_path.name)
    if report.returncode:
        raise ValueError(f"fragment statement audit failed: {report.stderr}")
    solver_ledger.audit(report.stdout, len(names), "MiniCore", ())
    units = [Path(name).stem for name, _ in sources] + [audit_path.stem]
    assumptions = rocq_cache.check_kernel(directory, units, use_cache=False, timeout=180)
    return {
        "units": digests, "audit_sha256": sha256_bytes(audit.encode("utf-8")),
        "arithmetic": arithmetic,
        "fusion": {
            "kernel_sha256": sha256_bytes(kernel), "checker_sha256": file_sha256(Path(checker.__file__)),
            "witness_sha256": sha256_bytes(runs.encode("utf-8")), "symbols": symbols, "checks": run_names,
        },
        "ordered_workers": {
            "witness_sha256": sha256_bytes(ordered.encode("utf-8")), "checks": jobs,
            "producer_sha256": file_sha256(Path(__file__)),
        },
        "theorems": names, "assumptions": assumptions,
        "certificates_hex": {name: data.hex() for name, data in certificates.items()},
        "replay_ns": perf_counter_ns() - started,
    }
