# SPDX-License-Identifier: Apache-2.0
"""Tests for symbolic grade constraint inference and Rocq certificate replay."""

import hashlib
import json
import tempfile
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from tests.test_holdfast_graded import _source_command
from toolchain import graded_inference as gi
from toolchain import graded_source


def _test_exact_and_linear_propagation() -> None:
    x = gi.GradeMeta("x", gi.InferenceDomain.NAT_EXACT, (1, 0, 1, 5))
    y = gi.GradeMeta("y", gi.InferenceDomain.NAT_EXACT, (1, 6, 1, 10))
    res = gi.solve_constraints(
        [
            gi.GradeConstraint(gi.GradeVar(x), "eq", gi.GradeLit(2), (1, 0), "x bound"),
            gi.GradeConstraint(
                gi.GradeAdd(gi.GradeVar(x), gi.GradeVar(y)),
                "eq",
                gi.GradeLit(5),
                (2, 0),
                "sum equals 5",
            ),
        ],
        gi.InferenceDomain.NAT_EXACT,
        metas=(x, y),
    )
    ensure(res.ok and res.assignments == {"x": 2, "y": 3}, f"unexpected exact solution: {res}")
    ensure(res.certificate is not None and gi.parse_rocq_assumptions_count(res.certificate.gallina) == 0,
           "exact certificate must declare zero axioms")

    # NatExact requires equality even for a constraint tagged `le`.
    le_mismatch = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeLit(1), "le", gi.GradeLit(2), (3, 0), "attempt weakening")],
        gi.InferenceDomain.NAT_EXACT,
    )
    ensure(not le_mismatch.ok and le_mismatch.status == "inconsistent" and le_mismatch.certificate is None,
           f"NatExact weakened 1 <= 2: {le_mismatch}")

    # Linear must also enforce exact equality and refuse weakening or dropping.
    lin_x = gi.GradeMeta("lx", gi.InferenceDomain.LINEAR, (4, 0))
    lin_ok = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeVar(lin_x), "le", gi.GradeLit(1), (4, 0), "linear use")],
        gi.InferenceDomain.LINEAR,
        metas=(lin_x,),
    )
    ensure(lin_ok.ok and lin_ok.assignments == {"lx": 1}, f"Linear failed exact 1: {lin_ok}")

    lin_bad = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeLit(0), "le", gi.GradeLit(1), (5, 0), "linear drop")],
        gi.InferenceDomain.LINEAR,
    )
    ensure(not lin_bad.ok and lin_bad.status == "inconsistent", f"Linear allowed weakening 0 <= 1: {lin_bad}")


def _test_bounded_presence_and_affine() -> None:
    b1 = gi.GradeMeta("b1", gi.InferenceDomain.NAT_BOUND, (1, 0))
    b2 = gi.GradeMeta("b2", gi.InferenceDomain.NAT_BOUND, (2, 0))
    bounded = gi.solve_constraints(
        [
            gi.GradeConstraint(gi.GradeLit(2), "le", gi.GradeVar(b1), (1, 0), "lower bound"),
            gi.GradeConstraint(gi.GradeVar(b1), "le", gi.GradeLit(5), (1, 5), "upper bound"),
            gi.GradeConstraint(gi.GradeVar(b2), "le", gi.GradeLit(3), (2, 0), "only upper bound"),
        ],
        gi.InferenceDomain.NAT_BOUND,
        metas=(b1, b2),
    )
    ensure(bounded.ok and bounded.assignments == {"b1": 2, "b2": 0}, f"wrong minimal NatBound: {bounded}")
    cancelled = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeAdd(gi.GradeVar(b1), gi.GradeLit(1)), "le",
                            gi.GradeAdd(gi.GradeVar(b1), gi.GradeVar(b2)), (1, 0), "shared variable")],
        gi.InferenceDomain.NAT_BOUND,
        metas=(b1, b2),
    )
    ensure(cancelled.ok and cancelled.assignments == {"b1": 0, "b2": 1} and cancelled.certificate is not None,
           f"lost a cancelled variable during certificate checking: {cancelled}")

    p1 = gi.GradeMeta("p1", gi.InferenceDomain.PRESENCE, (1, 0))
    p2 = gi.GradeMeta("p2", gi.InferenceDomain.PRESENCE, (2, 0))
    pres = gi.solve_constraints(
        [
            gi.GradeConstraint(
                gi.GradeAdd(gi.GradeVar(p1), gi.GradeVar(p2)),
                "eq",
                gi.GradeLit(0),
                (1, 0),
                "absent sum",
            ),
            gi.GradeConstraint(
                gi.GradeAdd(gi.GradeLit(1), gi.GradeLit(1)),
                "eq",
                gi.GradeLit(1),
                (2, 0),
                "idempotent presence add",
            ),
        ],
        gi.InferenceDomain.PRESENCE,
        metas=(p1, p2),
    )
    ensure(pres.ok and pres.assignments == {"p1": 0, "p2": 0}, f"wrong Presence result: {pres}")

    a1 = gi.GradeMeta("a1", gi.InferenceDomain.AFFINE, (1, 0))
    aff_ok = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeLit(0), "le", gi.GradeVar(a1), (1, 0), "affine drop")],
        gi.InferenceDomain.AFFINE,
        metas=(a1,),
    )
    ensure(aff_ok.ok and aff_ok.assignments == {"a1": 0}, f"wrong Affine minimal result: {aff_ok}")

    aff_over = gi.solve_constraints(
        [
            gi.GradeConstraint(
                gi.GradeAdd(gi.GradeLit(1), gi.GradeLit(1)),
                "le",
                gi.GradeLit(1),
                (2, 0),
                "affine double use",
            ),
        ],
        gi.InferenceDomain.AFFINE,
    )
    ensure(not aff_over.ok and aff_over.status == "inconsistent", f"Affine allowed 1 + 1 <= 1: {aff_over}")


def _test_symbolic_polynomials_and_joins() -> None:
    # Check distributivity without assigning concrete grades to q, r or s.
    poly_eq = gi.solve_constraints(
        [
            gi.GradeConstraint(
                gi.GradeMul(gi.GradeAdd(gi.GradeVar("q"), gi.GradeVar("r")), gi.GradeVar("s")),
                "eq",
                gi.GradeAdd(
                    gi.GradeMul(gi.GradeVar("q"), gi.GradeVar("s")),
                    gi.GradeMul(gi.GradeVar("r"), gi.GradeVar("s")),
                ),
                (1, 0),
                "distributivity",
            ),
        ],
        gi.InferenceDomain.NAT_EXACT,
    )
    ensure(poly_eq.ok and poly_eq.certificate is not None, f"polynomial distributivity failed: {poly_eq}")

    # Monotonic inequality q <= q + r in NatBound
    poly_le = gi.solve_constraints(
        [
            gi.GradeConstraint(
                gi.GradeVar("q"),
                "le",
                gi.GradeAdd(gi.GradeVar("q"), gi.GradeVar("r")),
                (2, 0),
                "monotone add",
            ),
        ],
        gi.InferenceDomain.NAT_BOUND,
    )
    ensure(poly_le.ok and poly_le.certificate is not None, f"polynomial inequality failed: {poly_le}")

    # Branch join in NatBound vs NatExact
    j = gi.GradeMeta("j", gi.InferenceDomain.NAT_BOUND, (3, 0))
    join_bound = gi.solve_constraints(
        [
            gi.GradeConstraint(
                gi.GradeJoin(gi.GradeLit(2), gi.GradeLit(5)),
                "le",
                gi.GradeVar(j),
                (3, 0),
                "branch join",
            ),
        ],
        gi.InferenceDomain.NAT_BOUND,
        metas=(j,),
    )
    ensure(join_bound.ok and join_bound.assignments == {"j": 5}, f"join in NatBound failed: {join_bound}")

    join_exact_bad = gi.solve_constraints(
        [
            gi.GradeConstraint(
                gi.GradeJoin(gi.GradeLit(2), gi.GradeLit(5)),
                "eq",
                gi.GradeLit(5),
                (3, 0),
                "exact join mismatch",
            ),
        ],
        gi.InferenceDomain.NAT_EXACT,
    )
    ensure(not join_exact_bad.ok and join_exact_bad.status == "inconsistent",
           f"NatExact accepted unequal branch join: {join_exact_bad}")


def _test_natural_bound_worklist() -> None:
    domain = gi.InferenceDomain.NAT_BOUND
    variables = tuple(gi.GradeVar(f"bound{index}") for index in range(12))
    edges = tuple(
        gi.GradeConstraint(variables[index], "le", variables[index + 1], (index, 0), "forward demand")
        for index in reversed(range(len(variables) - 1))
    )
    lower = gi.GradeConstraint(gi.GradeLit(5), "le", variables[0], (12, 0), "required demand")
    upper = gi.GradeConstraint(variables[-1], "le", gi.GradeLit(6), (13, 0), "available allowance")
    constraints = (*edges, lower, upper)
    solved = gi.solve_constraints(constraints, domain)
    ensure(solved.ok and solved.assignments == {var.var_id: 5 for var in variables},
           f"chain did not produce the least bound: {solved}")
    ensure(solved.certificate is not None and solved.certificate.constraints == constraints,
           "bound certificate must retain every input constraint")

    start, left, right, end = variables[:4]
    diamond = tuple(
        gi.GradeConstraint(lhs, "le", rhs)
        for lhs, rhs in ((start, left), (start, right), (left, end), (right, end), (end, left))
    )
    stronger = gi.GradeConstraint(gi.GradeLit(7), "le", right)
    joined = gi.solve_constraints((*diamond, lower, stronger), domain)
    ensure(joined.ok and joined.assignments == {start.var_id: 5, left.var_id: 7, right.var_id: 7, end.var_id: 7},
           f"diamond and anchored cycle did not share the strongest reachable bound: {joined}")

    tight = gi.GradeConstraint(variables[-1], "le", gi.GradeLit(4), (14, 0), "reduced allowance")
    conflict = gi.solve_constraints((*edges, lower, tight), domain)
    ensure(conflict.status == "inconsistent" and conflict.certificate is None,
           f"contradictory bounds must refuse: {conflict}")
    reason = conflict.residuals[0]
    ensure(reason.constraint == tight and reason.origin_span == tight.origin_span,
           f"conflict must point to the failed allowance: {reason}")
    ensure(reason.related_constraints == (lower, *reversed(edges)),
           f"conflict lost its demand or propagation spans: {reason}")

    demand = gi.GradeAdd(variables[0], variables[1])
    sum_lower = gi.GradeConstraint(gi.GradeLit(1), "le", demand, (15, 0), "shared demand")
    ambiguous = gi.solve_constraints((sum_lower,), domain)
    ensure(ambiguous.status == "residual" and not ambiguous.assignments and ambiguous.certificate is None,
           f"incomparable minimum assignments must stay unresolved: {ambiguous}")
    ensure(ambiguous.residuals[0].kind == "ambiguous"
           and ambiguous.residuals[0].origin_span == sum_lower.origin_span,
           f"ambiguity must retain its source origin: {ambiguous.residuals}")

    sum_upper = gi.GradeConstraint(demand, "le", gi.GradeLit(9), (16, 0), "combined allowance")
    combined = gi.solve_constraints((lower, edges[-1], sum_upper), domain)
    ensure(combined.status == "inconsistent" and combined.certificate is None,
           f"individually valid bounds must still satisfy the original sum: {combined}")
    ensure(combined.residuals[0].constraint == sum_upper
           and combined.residuals[0].related_constraints == (lower, edges[-1]),
           f"combined-bound refusal lost its sources: {combined.residuals}")

    unanchored = gi.solve_constraints(edges, domain)
    ensure(unanchored.status == "residual" and unanchored.residuals[0].kind == "underconstrained",
           f"unanchored bounds must stay unresolved: {unanchored}")


def _test_natural_bound_offsets() -> None:
    a, b, c = (gi.GradeVar(name) for name in ("a", "b", "c"))
    advance = gi.GradeConstraint(gi.GradeAdd(a, gi.GradeLit(3)), "le", b, (1, 2))
    discount = gi.GradeConstraint(b, "le", gi.GradeAdd(c, gi.GradeLit(1)), (2, 2))
    return_edge = gi.GradeConstraint(c, "le", a, (3, 2))
    ceiling = gi.GradeConstraint(c, "le", gi.GradeLit(1), (4, 2))
    domain = gi.InferenceDomain.NAT_BOUND

    result = gi.solve_constraints((discount, advance), domain)
    ensure(result.ok and result.assignments == {"a": 0, "b": 3, "c": 2},
           f"offsets must propagate the least natural bounds: {result}")

    over = gi.solve_constraints((discount, ceiling, advance), domain)
    ensure(over.status == "inconsistent" and over.certificate is None,
           f"offsets must respect the ceiling: {over}")
    ensure(over.residuals[0].origin_span == ceiling.origin_span
           and over.residuals[0].related_constraints == (advance, discount),
           f"offset conflict must retain its source path: {over}")

    cycle = gi.solve_constraints((discount, return_edge, advance), domain)
    ensure(cycle.status == "inconsistent" and cycle.certificate is None,
           f"a positive offset cycle has no solution: {cycle}")
    ensure(cycle.residuals[0].origin_span == return_edge.origin_span
           and cycle.residuals[0].related_constraints == (advance, discount),
           f"positive cycle must show the opposing demands: {cycle}")
    neutral = replace(return_edge, rhs=gi.GradeAdd(a, gi.GradeLit(2)))
    result = gi.solve_constraints((discount, neutral, advance), domain)
    ensure(result.ok and result.assignments == {"a": 0, "b": 3, "c": 2},
           f"a zero-offset cycle must converge: {result}")

    exhausted = gi.solve_constraints((discount, advance), domain, max_steps=3)
    ensure(exhausted.status == "budget_exhausted" and exhausted.steps_used == 3
           and exhausted.certificate is None and exhausted.residuals[0].origin_span == discount.origin_span,
           f"offset propagation must obey the solver budget: {exhausted}")


def _test_certificate_claim_binding() -> None:
    constraint = gi.GradeConstraint(gi.GradeLit(1), "le", gi.GradeVar("a"), (5, 0), "call demand")
    certificate = gi.solve_constraints((constraint,), gi.InferenceDomain.NAT_BOUND).certificate
    if certificate is None:
        raise AssertionError("expected bounded grade certificate")
    changed_constraint = replace(constraint, rhs=gi.GradeVar("b"))
    for stale in (
        replace(certificate, theorem_names=()),
        replace(certificate, assignments={"a": 0}),
        replace(certificate, assignments={"b": 1}, constraints=(changed_constraint,)),
        replace(certificate, domain=gi.InferenceDomain.NAT_EXACT),
        replace(certificate, source_sha256="0" * 64),
    ):
        with raises(ValueError):
            gi.verify_certificate(stale)


def _test_residuals_and_negative_controls() -> None:
    # Ambiguous multi-variable sum: x + y = 3 in NatExact
    x = gi.GradeMeta("x", gi.InferenceDomain.NAT_EXACT, (1, 0))
    y = gi.GradeMeta("y", gi.InferenceDomain.NAT_EXACT, (1, 5))
    ambiguous = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeAdd(gi.GradeVar(x), gi.GradeVar(y)), "eq", gi.GradeLit(3))],
        gi.InferenceDomain.NAT_EXACT,
        metas=(x, y),
    )
    ensure(not ambiguous.ok and ambiguous.status == "residual" and ambiguous.certificate is None,
           f"ambiguous constraint should leave residual: {ambiguous}")
    ensure(ambiguous.residuals[0].kind == "ambiguous", f"wrong residual kind: {ambiguous.residuals}")

    # Non-linear constraint: x * y = 6
    nonlinear = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeMul(gi.GradeVar(x), gi.GradeVar(y)), "eq", gi.GradeLit(6))],
        gi.InferenceDomain.NAT_EXACT,
        metas=(x, y),
    )
    ensure(not nonlinear.ok and nonlinear.residuals[0].kind == "non_linear",
           f"non-linear constraint should leave residual: {nonlinear}")

    # Underconstrained meta
    z = gi.GradeMeta("z", gi.InferenceDomain.NAT_EXACT, (2, 0))
    under = gi.solve_constraints([], gi.InferenceDomain.NAT_EXACT, metas=(z,))
    ensure(not under.ok and under.residuals[0].kind == "underconstrained",
           f"unconstrained meta should leave residual: {under}")

    mixed = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeVar(x), "eq", gi.GradeVar(x))],
        gi.InferenceDomain.NAT_EXACT,
        metas=(x, z),
    )
    ensure(mixed.residuals == under.residuals, f"only the absent meta should leave a residual: {mixed}")

    # Budget exhaustion
    exhausted = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeVar(x), "eq", gi.GradeLit(1))],
        gi.InferenceDomain.NAT_EXACT,
        metas=(x,),
        max_steps=1,
    )
    # The chain needs more than one step to propagate the value of a.
    chain_a = gi.GradeMeta("a", gi.InferenceDomain.NAT_EXACT)
    chain_b = gi.GradeMeta("b", gi.InferenceDomain.NAT_EXACT)
    chain_c = gi.GradeMeta("c", gi.InferenceDomain.NAT_EXACT)
    budget_hit = gi.solve_constraints(
        [
            gi.GradeConstraint(gi.GradeVar(chain_a), "eq", gi.GradeLit(1)),
            gi.GradeConstraint(gi.GradeVar(chain_b), "eq", gi.GradeVar(chain_a)),
            gi.GradeConstraint(gi.GradeVar(chain_c), "eq", gi.GradeVar(chain_b)),
        ],
        gi.InferenceDomain.NAT_EXACT,
        metas=(chain_a, chain_b, chain_c),
        max_steps=1,
    )
    ensure(not budget_hit.ok and budget_hit.status == "budget_exhausted"
           and budget_hit.residuals[0].kind == "budget_exhausted"
           and budget_hit.certificate is None,
           f"expected budget_exhausted residual: {budget_hit}")
    _ = exhausted


def _test_rocq_certificate_replay_and_tamper_refusal() -> None:
    x = gi.GradeMeta("x", gi.InferenceDomain.NAT_EXACT, (1, 0))
    y = gi.GradeMeta("y", gi.InferenceDomain.NAT_EXACT, (1, 5))
    exact_res = gi.solve_constraints(
        [
            gi.GradeConstraint(gi.GradeVar(x), "eq", gi.GradeLit(2)),
            gi.GradeConstraint(gi.GradeAdd(gi.GradeVar(x), gi.GradeVar(y)), "eq", gi.GradeLit(5)),
            gi.GradeConstraint(
                gi.GradeMul(gi.GradeAdd(gi.GradeVar("q"), gi.GradeVar("r")), gi.GradeVar("s")),
                "eq",
                gi.GradeAdd(
                    gi.GradeMul(gi.GradeVar("q"), gi.GradeVar("s")),
                    gi.GradeMul(gi.GradeVar("r"), gi.GradeVar("s")),
                ),
            ),
        ],
        gi.InferenceDomain.NAT_EXACT,
        metas=(x, y),
        verify_rocq=True,
    )
    ensure(exact_res.ok and exact_res.certificate is not None, "exact Rocq replay failed")

    # Bounded + Presence + Affine + Linear Rocq replays with zero axioms
    b = gi.GradeMeta("b", gi.InferenceDomain.NAT_BOUND)
    forwarded = gi.GradeMeta("forwarded", gi.InferenceDomain.NAT_BOUND)
    bounded_res = gi.solve_constraints(
        [
            gi.GradeConstraint(gi.GradeLit(2), "le", gi.GradeVar(b)),
            gi.GradeConstraint(gi.GradeAdd(gi.GradeVar(b), gi.GradeLit(1)), "le", gi.GradeVar(forwarded)),
            gi.GradeConstraint(gi.GradeVar(forwarded), "le", gi.GradeLit(4)),
            gi.GradeConstraint(gi.GradeVar("q"), "le", gi.GradeAdd(gi.GradeVar("q"), gi.GradeVar("r"))),
        ],
        gi.InferenceDomain.NAT_BOUND,
        metas=(b, forwarded),
        verify_rocq=True,
    )
    ensure(bounded_res.ok and bounded_res.assignments == {"b": 2, "forwarded": 3}, "NatBound Rocq replay failed")

    p = gi.GradeMeta("p", gi.InferenceDomain.PRESENCE)
    pres_res = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeVar(p), "le", gi.GradeLit(1))],
        gi.InferenceDomain.PRESENCE,
        metas=(p,),
        verify_rocq=True,
    )
    ensure(pres_res.ok, "Presence Rocq replay failed")

    aff = gi.GradeMeta("aff", gi.InferenceDomain.AFFINE)
    aff_res = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeLit(0), "le", gi.GradeVar(aff))],
        gi.InferenceDomain.AFFINE,
        metas=(aff,),
        verify_rocq=True,
    )
    ensure(aff_res.ok, "Affine Rocq replay failed")

    lin = gi.GradeMeta("lin", gi.InferenceDomain.LINEAR)
    lin_res = gi.solve_constraints(
        [gi.GradeConstraint(gi.GradeVar(lin), "eq", gi.GradeLit(1))],
        gi.InferenceDomain.LINEAR,
        metas=(lin,),
        verify_rocq=True,
    )
    ensure(lin_res.ok, "Linear Rocq replay failed")

    cert = exact_res.certificate
    if cert is None:
        raise AssertionError("expected exact certificate")
    tampered_gallina = cert.gallina.replace("=> 2", "=> 99", 1)
    ensure(tampered_gallina != cert.gallina, "tamper did not alter certificate")
    with raises(ValueError):
        gi.verify_certificate(replace(cert, gallina=tampered_gallina))

    bad_witness = gi._emit_certificate(cert.domain, cert.constraints, {**cert.assignments, "x": 99})
    with raises(ValueError) as rejection:
        gi.verify_certificate(bad_witness)
    ensure("Rocq rejected grade inference certificate" in str(rejection.exception),
           f"false witness did not reach Rocq: {rejection.exception}")

    axiom_gallina = cert.gallina.replace(
        "Theorem constraint_0 :",
        "Axiom holdfast_solver_fake : False.\nTheorem constraint_0 :",
        1,
    ).replace(
        "cbn. vm_compute. reflexivity.",
        "exact (False_rect _ holdfast_solver_fake).",
        1,
    )
    with raises(ValueError) as rejection:
        gi.replay_semiring_proof(
            axiom_gallina, "InferenceCertificate.v", len(cert.theorem_names), cert.module_name,
            "Rocq rejected axiom test", theorem_names=cert.theorem_names,
        )
    ensure("unledgered assumption" in str(rejection.exception),
           f"axiom did not reach the replay audit: {rejection.exception}")


def _source_replacements() -> None:
    source = """module GradeOffset;
// Δ @ _ in a comment
definition Nat InferOffset(Nat x @ _, Nat marker @ NatBound(0)) =>
    let y @ _ = x in y + y + x;
""".replace("\n", "\r\n").encode()
    with tempfile.TemporaryDirectory(prefix="holdfast-grade-replacements-") as temporary:
        path = Path(temporary) / "GradeOffset.hf"
        path.write_bytes(source)
        options = ("--domain", "NatBound")
        with patch.object(graded_source, "_replay_check", wraps=graded_source._replay_check) as replay:
            status, output, error = _source_command(path, "InferOffset", *options, "--infer-grades")
        ensure(status == 0, error)
        report = json.loads(output)
        ensure(path.read_bytes() == source and report["source_sha256"] == hashlib.sha256(source).hexdigest(),
               "grade suggestions changed their input")
        ensure([call.args[2].infer_grades for call in replay.call_args_list] == [True, False],
               "explicit grades were not replayed with inference off")
        inferred = report["inferred_grades"]
        edits = inferred["replacements"]
        ensure([(edit["name"], edit["replacement"]) for edit in edits]
               == [("x", "NatBound(3)"), ("y", "NatBound(2)")], f"wrong inferred grade edits: {edits}")
        candidate = source
        for edit in reversed(edits):
            start, end = edit["span"]
            ensure(source[start:end] == b"_" and source[start - 4:start] == f"{edit['name']} @ ".encode()
                   and edit["replacement"] == f"NatBound({inferred['solution'][edit['hole']]})",
                   f"lost the original grade hole or solution: {edit}")
            candidate = candidate[:start] + edit["replacement"].encode() + candidate[end:]
        path.write_bytes(candidate)
        status, output, error = _source_command(path, "InferOffset", *options)
        ensure(status == 0, error)
        explicit = json.loads(output)
        ensure("inferred_grades" not in explicit and explicit["binders"][0]["computation"] == 3,
               "the explicit edit still requires inference or changed demand")

        path.write_bytes(source.replace(b"x @ _", b"x"))
        status, output, error = _source_command(path, "InferOffset", *options, "--infer-grades")
        ensure(status == 0 and json.loads(output)["inferred_grades"]["replacements"] == [],
               f"offered a partial edit for an omitted grade: {error}")

        path.write_bytes(source)
        project = graded_source._project

        def altered_projection(
            root: Path, data: bytes, declaration: str, domain: graded_source.GradeDomain, *, infer_grades: bool,
        ) -> graded_source._CoreLowerer:
            if not infer_grades:
                if stale:
                    path.write_bytes(source + b" ")
                else:
                    # This weaker allowance still checks, but changes the published type.
                    data = data.replace(b"NatBound(3)", b"NatBound(4)")
            return project(root, data, declaration, domain, infer_grades=infer_grades)

        with patch.object(graded_source, "_project", side_effect=altered_projection):
            stale = False
            status, output, error = _source_command(path, "InferOffset", *options, "--infer-grades")
            ensure(status == 0 and json.loads(output)["inferred_grades"]["replacements"] == [],
                   f"offered a grade replacement after its type changed: {error}")
            stale = True
            status, output, error = _source_command(path, "InferOffset", *options, "--infer-grades")
        ensure(status == 1 and not output and "source changed" in error, f"published stale suggestions: {error}")


def cases() -> list[Case]:
    return [
        Case("exact and linear constraint propagation without weakening", _test_exact_and_linear_propagation),
        Case("bounded, presence, and affine minimal constraint solving", _test_bounded_presence_and_affine),
        Case("symbolic polynomial normal forms and branch joins", _test_symbolic_polynomials_and_joins),
        Case("natural bound worklist, source reasons, and ambiguous sum refusal", _test_natural_bound_worklist),
        Case("natural grade offsets, positive cycles, and solver budget", _test_natural_bound_offsets),
        Case("grade certificate claims and theorem inventory binding", _test_certificate_claim_binding),
        Case("explicit residual goals for ambiguous, non-linear, underconstrained, and budgeted cases",
             _test_residuals_and_negative_controls),
        Case("Rocq certificate kernel replay and tampered certificate refusal",
             _test_rocq_certificate_replay_and_tamper_refusal, lane="toolchain"),
        Case("checked source replacements for explicit grade placeholders", _source_replacements, lane="toolchain"),
    ]
