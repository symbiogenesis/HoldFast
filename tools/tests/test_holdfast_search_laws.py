# SPDX-License-Identifier: Apache-2.0
"""Kernel replay for the bounded lower bound search and its failure cases."""

from tests.harness import TOOLS, Case, ensure
from toolchain import lower_bound, parser, rocq_cache

_THEOREMS = (
    "split_range", "extend_point", "frame", "monotone", "midpoint_safe",
    "advance_preserves", "retreat_preserves", "search_correct", "lower_bound",
    "authored_cut", "first_equal", "miss", "overflow_control", "off_by_one_control", "stalled_control",
)


def _binding(algorithm: lower_bound.Algorithm, variant: str) -> str:
    """Translate only operations recovered from the complete surface projection."""
    mid = {"lo + (hi - lo) / 2usize": "lo + (hi - lo) / 2", "(lo + hi) / 2usize": "(lo + hi) / 2"}
    step = {"mid": "m", "mid + 1usize": "m + 1", "mid - 1usize": "m - 1"}
    tag = {"i64": "signed", "usize": "unsigned"}[algorithm.element] + "_" + variant.replace("-", "_")
    op = f"op_{tag}"
    definition = (f"Definition {op} := Build_algorithm (fun lo hi => {mid[algorithm.midpoint]}) "
                  f"(fun m => {step[algorithm.advance]}) (fun m => {step[algorithm.retreat]}).")
    # The authored case uses all three projections. Each control checks the
    # bad step at the particular input that distinguishes it from the proof.
    if variant == "authored":
        statement = rf"""forall a n key, 0 <= n < limit ->
  (forall i j, 0 <= i -> i <= j < n -> a i <= a j) ->
  exists r, search {op} 64 a n key 0 n = Some r /\ 0 <= r <= n /\
    All 0 r (fun i => a i < key) /\ All r n (fun i => key <= a i)"""
        proof = "exact authored_cut."
    elif variant == "overflow":
        ensure(algorithm.midpoint == "(lo + hi) / 2usize", "lost the overflowing addition")
        statement = rf"""let lo := limit - 2 in let hi := limit - 1 in
  limit <= lo + hi /\ midpoint {op} lo hi = (lo + hi) / 2"""
        proof = "split; [exact (proj1 (proj2 (proj2 overflow_control))) | reflexivity]."
    elif variant == "off-by-one":
        statement = rf"""let m := midpoint {op} 0 2 in
  ~ invariant (fun i => i) 2 1 0 (retreat {op} m)"""
        proof = "exact (proj2 (proj2 (proj2 (proj2 off_by_one_control))))."
    else:
        ensure(variant == "stall", f"unrecognized control {variant}")
        statement = f"forall fuel, search {op} fuel (fun _ => 0) 1 1 0 1 = None"
        proof = "exact (proj2 (proj2 stalled_control))."
    return f"{definition}\nTheorem {tag} : {statement}.\nProof. {proof} Qed.\nPrint Assumptions {tag}."


def _search_laws() -> None:
    source = (TOOLS / "rocq" / "lower_bound.v").read_text(encoding="utf-8")
    authored = (TOOLS.parent / lower_bound.EXAMPLE).read_bytes()
    inputs = {"authored": authored, **{name: authored.replace(*change)
                                      for name, change in lower_bound.MUTATIONS.items()}}
    audit = [f"Print Assumptions LowerBound.{name}." for name in _THEOREMS]
    audit.append("Import LowerBound.")
    with parser.cached_build(TOOLS.parent) as compiled:
        for variant, data in inputs.items():
            projected = lower_bound.project(compiled, data)
            ensure([a.element for a in projected] == ["i64", "usize"], "lost a search specialization")
            audit.extend(_binding(a, variant) for a in projected)
    rocq_cache.replay_gallina("SearchLaws", source, "\n".join(audit), expected_reports=len(_THEOREMS) + 8)


def cases() -> list[Case]:
    return [Case("bounded search range laws and failure controls", _search_laws, lane="toolchain")]
