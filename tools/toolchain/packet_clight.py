# SPDX-License-Identifier: Apache-2.0
"""Check the [packet](../../examples/first_slice.hf) word equations in the external Clight semantics."""

import os
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Final, cast

from toolchain import (
    compiler_diff,
    corpus,
    env,
    first_slice,
    packet_bundle,
    packet_clight_dump,
    packet_source_core,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain.hashing import file_sha256, read_bounded, sha256_bytes
from toolchain.jsonutil import json_digest

type Record = dict[str, object]

# Only the Q39 development build reviewed for this proof. Compile from the
# sealed source subset, never from the supplied Makefile or object files.
_CCOMP: Final = "72f7895dafb721732fbc31c8cd48fd0ac9d900dadc4f704405a5bd5d133cce7a"
_CLOSURE: Final = "751eb671b43997e5cf1153105d8ed77dcb95156ff408b5ead659016184a62105"
_DUMP_LIMIT: Final = 1024 * 1024
_UNITS: Final = {
    "lib": "Axioms Coqlib Floats IEEE754_extra Integers Intv Maps Zbits",
    "common": "AST Builtins Builtins0 Errors Events Globalenvs Linking Memdata Memory Memtype Smallstep Values",
    "riscV": "Archi Builtins1",
    "security": "Split",
    "cfrontend": "Clight Cop Ctypes",
    "flocq/Calc": "Bracket Div Operations Round Sqrt",
    "flocq/Core": "Core Defs Digits FIX FLT FLX Float_prop Generic_fmt Raux Round_NE Round_pred Ulp Zaux",
    "flocq/IEEE754": "Binary BinarySingleNaN Bits",
    "flocq/Prop": "Relative Round_odd Sterbenz",
}
_ROOTS: Final = [
    "-R", "lib", "compcert.lib", "-R", "common", "compcert.common", "-R", "riscV", "compcert.riscV",
    "-R", "cfrontend", "compcert.cfrontend", "-R", "security", "compcert.security", "-R", "flocq", "Flocq",
]
_THEOREMS: Final = ("length_additions", "checksum_addition")
_USED: Final = (
    "Stdlib.Logic.Classical_Prop.classic",
    "Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep",
    "Stdlib.Reals.ClassicalDedekindReals.sig_forall_dec",
    "Stdlib.Reals.ClassicalDedekindReals.sig_not_dec",
    "compcert.riscV.Archi.ptr64",
)
_LOADED: Final = (
    *_USED,
    "Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq",
    "Stdlib.Logic.ProofIrrelevance.proof_irrelevance",
    "compcert.common.AST.COMP.comp_eqb_neq",
    "compcert.common.AST.COMP.comp_eqb_refl",
    "compcert.common.AST.COMP.comp_to_pos_inj",
    "compcert.common.Events.external_functions_properties",
    "compcert.common.Events.external_functions_sem",
    "compcert.common.Events.inline_assembly_properties",
    "compcert.common.Events.inline_assembly_sem",
    "compcert.lib.Axioms.proof_irr",
)

_PROOF = r"""(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import ZArith Lia Lists.List Strings.String.
Require Import packet_authored_core packet_source_correspondence PacketAuthoredBinding.
From compcert.lib Require Import Maps Integers.
From compcert.common Require Import Values.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Import PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding FirstSlice.HoldFast_HoldFast_FirstSlice.
Local Open Scope nat_scope.

Definition ulong := Tlong Unsigned noattr.
Definition word (n : nat) := Int64.repr (Z.of_nat n).

(* The dump prints temporary names, not CompCert identifiers. The map and
   the value produced by each typed builtin are explicit premises. *)
Definition printed_add (expression temp : string) (resolve : string -> positive) :=
  if String.eqb expression (String.append "4LLU + " temp) then
    Some (Ebinop Oadd (Econst_long (word 4) ulong) (Etempvar (resolve temp) ulong) ulong)
  else None.

Definition agrees (expression temp : string) (rhs : holdfast_int 4) (n : nat) :=
  holdfast_int_chk_add 4 (holdfast_nat_to_usize 4) rhs =
    holdfast_Result_Ok (holdfast_int 4) holdfast_ArithmeticError (holdfast_nat_to_usize (4 + n)) /\
  Int64.unsigned (word (4 + n)) = Z.of_nat (4 + n) /\
  forall resolve ge e cp le m,
    PTree.get (resolve temp) le = Some (Vlong (word n)) ->
    exists a, printed_add expression temp resolve = Some a /\
      eval_expr ge e cp le m a (Vlong (word (4 + n))).

Lemma eval_add expression temp rhs n :
  expression = String.append "4LLU + " temp ->
  n <= 4 -> PacketWords.fits 4 n ->
  rhs = holdfast_nat_to_usize n -> checked_offset 4 rhs ->
  agrees expression temp rhs n.
Proof.
  intros -> bound fits -> guard. unfold PacketWords.fits in fits.
  assert (range : (0 <= Z.of_nat (4 + n) <= Int64.max_unsigned)%Z).
  { change (0 <= Z.of_nat (4 + n) <= 18446744073709551615)%Z. lia. }
  split.
  - unfold checked_offset in guard. rewrite guard.
    destruct n as [|[|[|[|[|n]]]]]; try reflexivity; lia.
  - split; [apply Int64.unsigned_repr; exact range |].
    intros resolve ge e cp le m lookup.
    unfold printed_add. rewrite String.eqb_refl. eexists. split; [reflexivity |].
    eapply eval_Ebinop; [apply eval_Econst_long | apply eval_Etempvar; exact lookup |].
    assert (add : Int64.add (word 4) (word n) = word (4 + n)).
    { unfold word. rewrite Int64.add_unsigned, !Int64.unsigned_repr, Nat2Z.inj_add; [reflexivity | lia | lia]. }
    cbn. unfold sem_binarith, sem_cast. cbn.
    destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) add).
Qed.

Definition widened n := holdfast_int_from 0 4 (PacketSourceCorrespondence.byte_literal n).

Theorem length_additions inp :
  (length_payload_limit extracted_length <? pi_raw_len inp) = false ->
  agrees "{packet_expr}" "{packet_temp}" (widened (pi_raw_len inp)) (pi_raw_len inp) /\
  agrees "{destination_expr}" "{destination_temp}" (widened (pi_raw_len inp)) (pi_raw_len inp).
Proof.
  intro allowed.
  destruct (proj1 (binding_guard_nonoverflow inp) allowed) as [pkt dst].
  destruct (proj2 binding_guard_word_equations) as [pkt_word dst_word].
  apply Nat.ltb_ge in allowed. change (pi_raw_len inp <= 4) in allowed.
  assert (repr : widened (pi_raw_len inp) = holdfast_nat_to_usize (pi_raw_len inp)).
  { destruct (pi_raw_len inp) as [|[|[|[|[|n]]]]]; try reflexivity; lia. }
  split.
  - apply eval_add; [reflexivity | exact allowed | exact pkt | exact repr | apply pkt_word].
  - apply eval_add; [reflexivity | exact allowed | exact dst | exact repr | apply dst_word].
Qed.

Theorem checksum_addition inp i :
  evaluate_length extracted_length inp = true ->
  (i <? pi_raw_len inp) = true ->
  agrees "{index_expr}" "{index_temp}" (holdfast_nat_to_usize i) i /\
  4 + i < pi_pkt_len inp.
Proof.
  intros valid selected.
  destruct (proj2 (binding_guard_nonoverflow inp) i valid selected) as [fits inside].
  apply authored_length_guards_payload_extents in valid as [limit _].
  change (pi_raw_len inp <= 4) in limit. apply Nat.ltb_lt in selected.
  split; [| exact inside].
  apply eval_add; [reflexivity | lia | exact fits | reflexivity |].
  pose proof (proj1 binding_guard_word_equations) as words.
  rewrite Forall_forall in words. apply words. apply in_seq.
  change (0 <= i < 0 + (4 - 0)). lia.
Qed.
"""


def _bind_sites(core: Record, lowering: Record, emitted: list[Record], dump: bytes) -> tuple[list[Record], str]:
    """Join ordered, separately checked source, C and printed Clight sites."""
    package = cast("Record", core["source_package"])
    for key in ("source_sha256", "syntax_sha256", "gallina_sha256", "lowered_c_sha256"):
        if lowering[key] != package["elaboration_sha256" if key == "gallina_sha256" else key]:
            raise ValueError(f"packet Clight {key} differs from the checked source package")
    sites = cast("list[Record]", core["guarded_usize_add_sites"])
    guards = cast("list[Record]", lowering["partial_word_guards"])
    roles = ("index", "packet", "destination")
    consumers = ("holdfast_span_read", "pkt.Length", "dst.Length")
    proof = _PROOF
    joined: list[Record] = []
    for index, (role, site, guard, target) in enumerate(zip(roles, sites, guards, emitted, strict=True)):
        keys = ("declaration", "span", "operand_spans", "width", "c_expression", "guard_theorems")
        if (any(site[key] != guard[key] for key in keys)
                or site["site_index"] != index or target["site_index"] != index
                or target["declaration"] != site["declaration"] or target["consumer"] != consumers[index]
                or site["c_expression"] != f"(4UL + {target['operand']})"):
            raise ValueError(f"packet Clight {role} addition differs from the checked guard")
        start, end = cast("list[int]", target["span"])
        temp = cast("str", target["temporary"])
        if (not 0 <= start < end <= len(dump) or not re.fullmatch(r"\$__vos_typed_[0-9]+_[0-9]+_result", temp)
                or dump[start:end] != f"4LLU + {temp}".encode("ascii")):
            raise ValueError(f"packet Clight {role} expression differs from its retained span")
        proof = proof.replace("{" + role + "_expr}", dump[start:end].decode("ascii"))
        proof = proof.replace("{" + role + "_temp}", temp)
        joined.append({"guard": site, "clight": target, "theorem": "checksum_addition" if index == 0 else "length_additions"})
    return joined, proof


def _stage_sources(compiler: Path, work: Path) -> dict[str, str]:
    sources = {}
    for folder, names in _UNITS.items():
        (work / folder).mkdir(parents=True, exist_ok=True)
        for name in names.split():
            rel = f"{folder}/{name}.v"
            source = (compiler / rel).read_bytes()
            sources[rel] = sha256_bytes(source)
            (work / rel).write_bytes(source)
    if json_digest(sources) != _CLOSURE:
        raise ValueError("Q39 Clight source closure differs from the reviewed compiler")
    return sources


def _run(work: Path, command: list[str], *, refusal: bool = False) -> str:
    solver_ledger.check_prover_flags(command)
    environment = rocq_cache.scrubbed_checker_env(extra_path=Path(proofenv.rocq_command()[0]).parent)
    for name in ("MAKEFLAGS", "MAKEFILES", "MFLAGS", "GNUMAKEFLAGS"):
        environment.pop(name, None)
    result = subprocess.run(command, cwd=work, env=environment, text=True, encoding="utf-8",
                            capture_output=True, timeout=1200, check=False)
    if refusal:
        if (result.returncode <= 0 or "Unable to unify" not in result.stderr
                or "5LLU + $__vos_typed_" not in result.stderr):
            raise ValueError("changed packet length literal did not fail at the Clight expression equality")
    elif result.returncode:
        raise ValueError(f"packet Clight {command[0]} failed:\n{(result.stdout + result.stderr)[-1800:]}")
    return result.stdout + "\n" + result.stderr if "-silent" in command else result.stdout


def _replay(work: Path, compiler: Path, units: list[tuple[str, bytes]], proof: str) -> Record:
    sources = _stage_sources(compiler, work)
    rocq = proofenv.rocq_command()
    checker = proofenv.rocqchk_command()
    version = _run(work, [rocq[0], "-v"])
    if solver_ledger.check_prover_version(version) != (9, 3, 0):
        raise ValueError("packet Clight requires the locked Rocq release")
    for filename, data in [*units, ("PacketClight.v", proof.encode())]:
        text = data.decode("utf-8")
        solver_ledger.check_kernel_profile(text)
        if solver_ledger.ledger(text):
            raise ValueError(f"packet Clight input {filename} declares solver assumptions")
    unit_digests = rocq_cache.materialize_units(work, units)
    _run(work, [rocq[0], "makefile", *_ROOTS, *sorted(sources), "-o", "Makefile"])
    _run(work, ["make", "-j", str(min(6, os.process_cpu_count() or 1)), "cfrontend/Clight.vo"])
    (work / "PacketClight.v").write_bytes(proof.encode())
    _run(work, [*rocq, "-q", *_ROOTS, "PacketClight.v"])
    changed = proof.replace('agrees "4LLU + $', 'agrees "5LLU + $', 1)
    (work / "Changed.v").write_bytes(changed.encode())
    _run(work, [*rocq, "-q", *_ROOTS, "Changed.v"], refusal=True)
    assumptions = {}
    statements = {}
    for theorem in _THEOREMS:
        script = f"Require Import PacketClight.\nSet Printing All.\nPrint Assumptions {theorem}.\nCheck @{theorem}.\n"
        (work / "Audit.v").write_bytes(script.encode())
        audit = _run(work, [*rocq, "-q", *_ROOTS, "Audit.v"])
        reading, sep, statement = audit.partition(f"\n{theorem}\n")
        if not sep or not statement.strip().startswith(":"):
            raise ValueError(f"missing Clight statement for {theorem}")
        assumptions[theorem] = solver_ledger.audit_linked([(reading, 1)], _USED)
        statements[theorem] = sha256_bytes(statement.encode())
    context = _run(work, [*checker, "-silent", "-o", *_ROOTS, "PacketClight"])
    return {
        "rocq_version": version.strip(), "rocq_sha256": file_sha256(Path(rocq[0])),
        "rocqchk_sha256": file_sha256(Path(checker[0])),
        "compiler_sources_sha256": sources, "unit_sha256": {**unit_digests, "PacketClight.v": sha256_bytes(proof.encode())},
        "statement_sha256": statements, "theorem_assumptions": assumptions,
        "context_axioms": solver_ledger.audit_rocqchk_context(context, allowed_axioms=_LOADED),
        "changed_packet_offset_refused": True,
    }


def _proof_inputs(root: Path) -> tuple[Record, list[tuple[str, bytes]]]:
    """Reconstruct the same units as the [source audit](packet_source_core.py#qualify_packet_source_core)."""
    source = parser.read_source(root / first_slice.EXAMPLE)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = first_slice._elaborate_packet(source, parsed)
    operations: list[Record] = []
    lowered, _ = first_slice.lower_to_c(source, parsed, checked=checked, observations=operations)
    core = packet_source_core._extract_core_from_artifacts(source, parsed, checked, lowered, operations)
    erasure, _, _ = packet_source_core._module_erasure_units(root, core, checked)
    return core, [
        *erasure,
        *((name, (root / "tools/rocq" / name).read_bytes()) for name in packet_source_core.PACKET_PROOF_UNITS),
        ("PacketAuthoredBinding.v", packet_source_core._render_binding_rocq(core).encode()),
    ]


def _retained_dump(directory: Path, target: Record) -> bytes:
    path = packet_bundle.subject(directory, "first_slice/first_slice.light.c")
    with path.open("rb") as stream:
        dump = read_bounded(stream, _DUMP_LIMIT)
    if len(dump) > _DUMP_LIMIT or sha256_bytes(dump) != target["clight_sha256"]:
        raise ValueError("packet Clight dump changed or exceeds its size bound")
    return dump


def _recompile(work: Path, compiler: Path, core: Record, target: Record, dump: bytes) -> None:
    """Feed only regenerated source to the pinned compiler, including for a transported receipt."""
    source = work / "first_slice.c"
    source.write_bytes(bytes.fromhex(cast("str", core["lowered_c_hex"])))
    result = compiler_diff.compile_c([str(compiler), env.typed_ccomp_flag(), "-dclight"], source, work / "first_slice")
    if result.stream is None:
        raise ValueError(f"packet Clight recompilation failed: {result.output}")
    programs = cast("list[Record]", target["programs"])
    original = next(program for program in programs if program["name"] == "first_slice")
    if (result.preprocessed.source_sha256 != original["source_sha256"]
            or result.preprocessed.sha256 != original["preprocessed_sha256"]
            or result.stream_sha256 != target["asm_sha256"] or _retained_dump(work, target) != dump):
        raise ValueError("packet recompilation differs from the retained C, Clight or assembly")


def qualify(root: Path, receipt: Path, ccomp: Path) -> Record:
    """Consume a verified development receipt and replay the expression proofs in a separate kernel context."""
    compiler = ccomp.resolve(strict=True)
    if file_sha256(compiler) != _CCOMP:
        raise ValueError("packet Clight requires the reviewed Q39 compiler")
    portable = receipt.is_dir()
    binding = first_slice.verify_bindings(root, receipt, ccomp_path=compiler if portable else None)
    report_path = Path(cast("str", binding["receipt"]))
    digest = cast("str", binding["receipt_sha256"])
    _, report = packet_bundle.read_report(report_path, first_slice.RECEIPT_BYTES, digest)
    target = cast("Record", report["compcert_sail"])
    if target.get("available") is not True or target.get("ccomp_sha256") != _CCOMP:
        raise ValueError("packet Clight needs a receipt from the reviewed Q39 compiler")
    revision = cast("str", report["producer_revision"])
    closure = corpus.committed_source_closure(root, revision)
    if any(closure.get(path) != sha for path, sha in cast("dict[str, str]", binding["inputs"]).items()):
        raise ValueError("packet Clight receipt has inputs outside the committed source closure")
    directory = report_path.parent / "artifacts" if portable else Path(cast("str", report["directory"]))
    dump = _retained_dump(directory, target)
    emitted = packet_clight_dump.addition_sites(dump)
    core, units = _proof_inputs(root)
    joined, proof = _bind_sites(core, cast("Record", report["lowering_provenance"]), emitted, dump)
    for name, data in units:
        if name in packet_source_core.PACKET_PROOF_UNITS and closure.get(f"tools/rocq/{name}") != sha256_bytes(data):
            raise ValueError(f"packet Clight proof {name} differs from the committed source")
    with tempfile.TemporaryDirectory(dir=first_slice._work_root(root), prefix="clight-") as tmp:
        _recompile(Path(tmp), compiler, core, target, dump)
        replay = _replay(Path(tmp), compiler.parent, units, proof)
    if (file_sha256(compiler) != _CCOMP or file_sha256(report_path) != digest
            or file_sha256(directory / "first_slice/first_slice.light.c") != target["clight_sha256"]
            or first_slice._revision(root) != revision or corpus.committed_source_closure(root, revision) != closure):
        raise ValueError("packet Clight inputs changed during replay")
    return {
        "schema": 1, "scope": "holdfast-packet-clight-additions", "producer_revision": revision,
        "source_closure_sha256": json_digest(closure),
        "receipt_sha256": digest, "source_package": core["source_package"], "ccomp_sha256": _CCOMP,
        "clight_sha256": target["clight_sha256"], "assembly_sha256": target["asm_sha256"],
        "compiler_replayed": True, "sites": joined, "rocq": replay,
        "premises": [
            "The printed expressions represent the corresponding typed Clight nodes and temporary identifiers.",
            "Each typed builtin supplies the represented source operand on the selected path.",
        ],
        "proof_replayed": True, "production_admission": False, "full_machine_refinement_closed": False,
        "missing_deployed_evidence": binding["missing_deployed_evidence"],
    }
