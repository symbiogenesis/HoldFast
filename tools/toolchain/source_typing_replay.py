# SPDX-License-Identifier: Apache-2.0
"""Check [indexed match evidence](../../docs/tooling/elaboration-prototype.md#checking-indexed-branches)
from elaborated definitions against the explicit source rules.
"""

from pathlib import Path
from typing import cast

from toolchain import (
    elaborate,
    gallina_module_name,
    math_inspection,
    parser,
    source_theory,
)
from toolchain.elaborate_types import _NAT, _SORT, _constant, _Term, _term
from toolchain.hashing import sha256_bytes

type Object = dict[str, object]
type Context = dict[int, _Term]


def _vec(term: _Term) -> tuple[_Term, _Term]:
    head, args = elaborate._Elaborator.spine(term)
    if head != _constant("Vec") or len(args) != 2:
        raise ValueError("expected a vector transport with an explicit element and natural index")
    return args[0], args[1]


def _predecessor(fn: _Term) -> bool:
    if fn.kind != "lam" or fn.args[0] != _NAT or fn.args[1].kind != "nat_match":
        return False
    motive, scrutinee, base, branch = fn.args[1].args
    return (
        motive == _term("lam", _NAT, _NAT, value=fn.value)
        and scrutinee == _term("var", value=fn.value)
        and base == _term("nat", value=0)
        and branch == _term("lam", _NAT, _term("var", value=branch.value), value=branch.value)
    )


class _Scope:
    """Project only natural binders and the lexical equality assumptions actually used."""

    def __init__(self, context: Context, checker: elaborate._Elaborator) -> None:
        self.context = context
        self.checker = checker
        self.naturals = tuple(i for i, domain in context.items() if domain == _NAT)
        self.roots: dict[int, str] = {}
        self.locals: dict[int | str, str] = {}
        self.polymorphic: dict[str, str] = {}
        self.recovered: tuple[str, str] | None = None

    def index(self, term: _Term, binders: tuple[int, ...] = ()) -> str:
        if term.kind == "nat" and isinstance(term.value, int):
            return f"(K {term.value})"
        if term.kind == "var":
            names = binders + self.naturals
            if term.value in names:
                return f"(LocalVar {names.index(term.value)})"
            raise ValueError("index outside enclosing natural binders")
        head, args = elaborate._Elaborator.spine(term)
        if head == _constant("Succ") and len(args) == 1:
            return f"(succ {self.index(args[0], binders)})"
        if head == _constant("+") and len(args) == 2:
            return f"(Add {self.index(args[0], binders)} {self.index(args[1], binders)})"
        raise ValueError("unsupported open natural index in branch evidence")

    def evidence(self, term: _Term) -> str:
        head, args = elaborate._Elaborator.spine(term)
        if term.kind == "var" and term.value in self.context:
            key = term.value
            predicate, fields = elaborate._Elaborator.spine(self.context[key])
            if predicate == _constant("Eq") and len(fields) == 3 and fields[0] == _NAT:
                self.roots[key] = f"({self.index(fields[1])}, {self.index(fields[2])})"
                return f"(Branch.Use {list(self.roots).index(key)})"
        if head == _constant("Symm") and len(args) == 4 and args[0] == _NAT:
            return f"(Branch.Flip {self.evidence(args[-1])})"
        if (head == _constant("Congr") and len(args) == 6 and args[:2] == [_NAT, _NAT]
                and _predecessor(args[4])):
            return f"(Branch.Peel {self.evidence(args[-1])})"
        raise ValueError("unrecognized or out-of-scope branch equality")

    def declarations(self) -> str:
        return f"Definition context : Branch.equations := [{'; '.join(self.roots.values())}]."

    def signature(self, term: _Term, element: _Term, binders: tuple[int, ...] = ()) -> str:
        if term.kind == "pi":
            domain, result = term.args
            if domain == _NAT:
                body = self.signature(result, element, (cast("int", term.value), *binders))
                return f"(Pi {body})"
            return f"(Arrow {self.signature(domain, element, binders)} {self.signature(result, element, binders)})"
        item, extent = _vec(term)
        if item != element:
            raise ValueError("mixed vector element types in branch call")
        return f"(Vec {self.index(extent, binders)})"

    def hop(self, term: _Term, element: _Term) -> str:
        left, family, _, right, proof = term.args
        if family.kind != "lam" or family.args[0] != _NAT:
            raise ValueError("expected a natural transport family")
        template = self.signature(family.args[1], element, (cast("int", family.value),))
        return f"Branch.Cast {self.evidence(proof)} {self.index(left)} {self.index(right)} {template}"

    def expression(self, term: _Term, element: _Term, *, top: bool = False) -> str:
        """Reconstruct the application spine, including casts inside arguments."""
        if term.kind == "nat_index_transport":
            result = self.signature(self.checker.infer(term), element)
            value = self.expression(term.args[2], element)
            return f"(BranchCalls.Convert {value} [{self.hop(term, element)}] {result})"
        head, args = self.checker.spine(term)
        if head == _constant("VNil") and args == [element, _term("unit")]:
            return "(BranchCalls.Plain (Mixed.Build (K 0)))"
        arity = 0
        rigid = element
        if head.kind == "var" and head.value in self.context:
            ty = self.context[head.value]
        elif head.kind == "const" and head.value in self.checker.definitions:
            name = cast("str", head.value)
            binding = self.checker.constants[name]
            ty, arity = binding.type, binding.generics
            if ty.kind == "pi" and ty.args[0] == _SORT:
                if not arity or not args or args[0] != element:
                    raise ValueError("wrong element argument for polymorphic vector provider")
                # Check the signature before specialization. Every occurrence
                # must use the rigid parameter, even at a concrete call site.
                rigid = _term("var", value=ty.value)
                self.polymorphic[name] = self.checker.render(element)
                ty, arity, args = ty.args[1], arity - 1, args[1:]
        else:
            raise ValueError("unsupported value in indexed branch call")
        self.locals[head.value] = self.signature(ty, rigid)
        result = fn = f"(BranchCalls.Plain (Mixed.Var {list(self.locals).index(head.value)}))"
        for arg in args:
            if ty.kind != "pi":
                raise ValueError("indexed branch call exceeds its arity")
            if ty.args[0] == _NAT:
                result = f"(BranchCalls.Specialize {result} {self.index(arg)})"
            else:
                item = self.expression(arg, element)
                if top and arity == 1 and len(args) == 2:
                    self.recovered = fn, item
                result = f"(BranchCalls.Apply {result} {item})"
            ty = ty.args[1]
        return result

    def transport(self, term: _Term, value: _Term, start: _Term, end: _Term) -> tuple[str, int]:
        element, source = _vec(start)
        result_element, target = _vec(end)
        if element != result_element:
            raise ValueError("transport changed the vector element")
        hops: list[str] = []
        while term != value:
            if term.kind != "nat_index_transport":
                raise ValueError("transport no longer carries the original term")
            hops.append(self.hop(term, element))
            term = term.args[2]
        if not hops:
            raise ValueError("missing branch transport")
        d = len(self.naturals)
        expression = self.expression(value, element, top=True)
        scope = f"context TypingReview.hidden {d} locals"
        source_lines = [
            self.declarations(),
            f"Definition input := {self.index(source)}.",
            f"Definition output := {self.index(target)}.",
            f"Definition steps := [{'; '.join(reversed(hops))}].",
            f"Definition locals : list ty := [{'; '.join(self.locals.values())}].",
            f"Definition argument := {expression}.",
            "Definition result := BranchCalls.Convert argument steps (Vec output).",
            f"Lemma inferred : BranchCalls.infer {scope} argument = Some (Vec input).",
            "Proof. reflexivity. Qed.",
            f"Lemma checked : Branch.check context TypingReview.hidden {d} (Vec input) steps (Vec output) = true.",
            "Proof. reflexivity. Qed.",
            f"Lemma checked_call : BranchCalls.check {scope} result (Vec output) = true.",
            "Proof. reflexivity. Qed.",
            f"Definition execution := TypingReview.branch_calls {scope} result (Vec output) checked_call.",
            f"Definition provider := TypingReview.branch_provider {scope} result (Vec output) checked_call.",
            f"Definition extent := TypingReview.branch_extent context TypingReview.hidden {d} input steps output checked.",
            f"Definition verdict := TypingReview.branch_contents context TypingReview.hidden {d} input steps output checked.",
        ]
        if self.recovered is not None:
            fn, item = self.recovered
            source_lines.extend((
                f"Lemma inferred_index : BranchCalls.recover {scope} {fn} {item} = Some argument.",
                "Proof. reflexivity. Qed.",
                f"Definition recovery := TypingReview.branch_recovered {scope} {fn} {item} argument",
                "  inferred_index steps (Vec output) checked_call.",
                f"Definition agreement := TypingReview.annotation_agreement {scope} {fn} {item} argument",
                "  inferred_index steps (Vec output) checked_call.",
            ))
        return "\n".join(source_lines), len(hops)

    def impossible(self, left: _Term, right: _Term, proof: _Term) -> str:
        args = f"{len(self.naturals)} {self.evidence(proof)} {self.index(left)} {self.index(right)}"
        return "\n".join((
            self.declarations(),
            f"Lemma checked : Branch.excludes context {args} = true.",
            "Proof. reflexivity. Qed.",
            f"Definition verdict := TypingReview.branch_impossible context TypingReview.hidden {args} checked.",
        ))


def _collect(source: bytes, syntax: object) -> tuple[list[Object], str, list[str], str]:
    observations: list[elaborate.IndexTransport] = []
    checked, checker = elaborate._checked_elaboration(source, syntax, index_transports=observations)
    checker.reset_budget()
    sites: dict[_Term, elaborate.IndexTransport] = {}
    for site in observations:
        result = checker.complete(site.result)
        if sites.setdefault(result, site) != site:
            raise ValueError("ambiguous contextual type or source span for emitted transport")
    entries: list[Object] = []
    body = ["From Stdlib Require Import List.",
            "Require Import source_typing_index source_typing source_typing_mixed.",
            "Require Import source_typing_transport source_typing_calls source_typing_review.",
            "Import ListNotations StableIndex SourceTyping."]
    refs: list[str] = []
    exports: list[str] = []
    casts = impossible = 0

    def visit(name: str, term: _Term, context: Context) -> None:
        nonlocal casts, impossible
        checker.tick()
        if term.kind in {"lam", "pi", "let"}:
            for child in term.args[:-1]:
                visit(name, child, context)
            visit(name, term.args[-1], {**context, cast("int", term.value): term.args[0]})
            return
        head, args = checker.spine(term)
        if term.kind == "nat_index_transport" or (head == _constant("holdfast_nat_eq_contra") and len(args) == 5):
            scope = _Scope(context, checker)
            unit = f"Branch{len(entries)}"
            entry: Object = {"export": name, "subject": f"{unit}.verdict"}
            if term.kind == "nat_index_transport":
                site = sites.get(term)
                if site is None:
                    raise ValueError("missing contextual type for emitted transport")
                value = checker.complete(site.value.term)
                text, length = scope.transport(term, value, checker.complete(site.value.type), checker.complete(site.expected))
                start, end = site.span
                entry.update(role="transport", span=[start, end], source=source[start:end].decode(),
                             length=length, extent=f"{unit}.extent", execution=f"{unit}.execution",
                             provider=f"{unit}.provider", bindings=list(scope.locals), type_arguments=scope.polymorphic)
                casts += length
                refs.extend((f"{unit}.inferred", f"{unit}.extent", f"{unit}.execution", f"{unit}.provider"))
                if scope.recovered is not None:
                    refs.extend((f"{unit}.recovery", f"{unit}.agreement"))
                    entry.update(recovery=f"{unit}.recovery", agreement=f"{unit}.agreement")
                children = (value,)
            else:
                text = scope.impossible(args[1], args[2], args[3])
                entry.update(role="impossible")
                impossible += 1
                children = ()
            refs.append(f"{unit}.verdict")
            entry.update(naturals=list(scope.naturals), evidence=list(scope.roots), reification=text)
            entries.append(entry)
            body.extend((f"Module {unit}.", text, f"End {unit}."))
        else:
            children = term.args
        for child in children:
            visit(name, child, context)

    for name, term in checker.definitions.items():
        count = len(entries)
        visit(name, term, {})
        if len(entries) > count:
            signature = checker.render(checker.constants[name].type)
            declaration = f"Definition {name} : {signature} :=\n  {checker.render(term)}."
            if declaration not in checked.gallina:
                raise ValueError("branch definition differs from emitted Gallina")
            exports.append(f"Emitted.{gallina_module_name(checked.module)}.{name}")
    if not entries:
        raise ValueError("no indexed branch evidence in definitions")
    if (casts != checked.gallina.count("(@Corelib.Init.Logic.eq_rect Corelib.Init.Datatypes.nat ")
            or impossible != checked.gallina.count("(@holdfast_nat_eq_contra ")):
        raise ValueError("incomplete indexed branch inventory")
    return entries, checked.gallina, [*exports, *refs], "\n".join(body) + "\n"


def replay(root: Path, compiled: parser.Build, source: bytes, check: Path | None = None) -> Object:
    producer = math_inspection.producer_identity(root, compiled)["version"]
    entries, gallina, refs, body = _collect(source, parser.parse_source(compiled, source, surface=True))
    report: Object = {
        "schema": "holdfast-index-transports/1", "producer": producer, "source_sha256": sha256_bytes(source),
        "branches": entries, "assumptions": [], "accepted": True,
    }
    extra = [("Emitted.v", gallina.encode()), ("Branches.v", body.encode())]
    source_theory.replay_units(root, "typing", extra, refs, report, check)
    if producer != math_inspection.producer_identity(root, compiled)["version"]:
        raise ValueError("indexed branch inputs changed during replay")
    return report
