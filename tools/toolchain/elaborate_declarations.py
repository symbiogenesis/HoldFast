# SPDX-License-Identifier: Apache-2.0
"""Module-level declaration checking, record/union lowering, and Gallina rendering for HoldFast."""

from dataclasses import dataclass
from typing import TYPE_CHECKING, cast

from toolchain import loans
from toolchain.ast import HoldFastError
from toolchain.borrow_origins import observe as observe_return_origins
from toolchain.elaborate_descriptor_lints import DescriptorContractLints
from toolchain.elaborate_flow_lints import ghost_parameters, report
from toolchain.elaborate_holes import clause_observer, observe_clause
from toolchain.elaborate_pairs import pair_proof
from toolchain.elaborate_resource_lints import (
    lint_effect_entries,
    lint_local_modes,
    lint_private_refs,
    lint_read_only_frames,
    lint_unused_effects,
)
from toolchain.elaborate_types import (
    _BOOL,
    _CHAR,
    _GALLINA,
    _NAT,
    _PROP,
    _SORT,
    _U8,
    _UNIT,
    _USIZE,
    _WORD_SPAN_ELEMENTS,
    Node,
    RuntimeSignature,
    _app,
    _apps,
    _Binding,
    _constant,
    _EffectRule,
    _EffectSetInfo,
    _ImplInstance,
    _InterfaceInfo,
    _InterfaceLawSpec,
    _InterfaceMethodSpec,
    _IntSpec,
    _RecordField,
    _RecordInfo,
    _RecordInvariant,
    _RecordMethod,
    _RecordProperty,
    _Term,
    _term,
    _UnionCtor,
    _UnionInfo,
    definition_expression,
    runtime_site,
)
from toolchain.surface_syntax import pattern_grade

if TYPE_CHECKING:
    from collections.abc import Sequence

    from toolchain.elaborate import _Elaborator
    from toolchain.elaborate_types import _EffectInvocation


_RESTORED_SPAN_FIELDS = (
    ("Base", _USIZE),
    ("Length", _USIZE),
    ("Tag", _BOOL),
    ("PermRead", _BOOL),
    ("PermWrite", _BOOL),
)
_RESTORED_SLOTS_FIELDS = (
    ("Base", _USIZE),
    ("Tag", _BOOL),
    ("PermRead", _BOOL),
    ("PermWrite", _BOOL),
    ("Capacity", _NAT),
)
_ACCESS_PROPERTIES = frozenset({"CanRead", "CanWrite"})
_RESTORED_SPAN_PROPERTIES = _ACCESS_PROPERTIES.union(field for field, _ in _RESTORED_SPAN_FIELDS)
_RESTORED_SLOTS_PROPERTIES = _ACCESS_PROPERTIES.union(field for field, _ in _RESTORED_SLOTS_FIELDS)


@dataclass(frozen=True)
class _ParsedEffects:
    reads: set[str]
    writes: set[str]
    calls: set[_Term]
    forbid_reads: set[str]
    forbid_writes: set[str]
    forbid_rules: tuple[_EffectRule, ...]
    has_positive: bool


@dataclass(frozen=True)
class _NatInduction:
    """One structural induction per coordinate of a lexicographic measure."""

    measures: tuple[_Term, ...]
    bounds: tuple[_Term, ...]

    def below(self, index: int, bound: _Term, *, strict: bool = True) -> _Term:
        test = _apps(_constant("<" if strict else "<="), self.measures[index], bound)
        return _apps(_constant("Eq"), _BOOL, test, _term("bool", value=1))

    def _bounded(self, elab: _Elaborator, index: int, bound: _Term, result: _Term) -> _Term:
        # A smaller outer coordinate permits an arbitrary reset of the suffix.
        goal = elab.pi(self.below(index, bound), result)
        for i in reversed(range(index)):
            goal = elab.pi(self.below(i, self.bounds[i], strict=False), goal)
        return goal

    def _descent(self, elab: _Elaborator) -> _Term:
        if len(self.bounds) == 1:
            return self.below(0, self.bounds[0])
        # Encode the choice of decreasing coordinate in Prop. For two measures
        # the alternatives are (x < a -> P) and (x <= a -> y < b -> P).
        prop = elab.fresh(_PROP)
        goal = prop
        for i in reversed(range(len(self.bounds))):
            goal = elab.pi(self._bounded(elab, i, self.bounds[i], prop), goal)
        return elab.wrap("pi", [prop], goal)

    def decrease_proof(
        self, elab: _Elaborator, premise: _Term, environment: dict[str, _Binding], site: Node,
    ) -> _Term:
        if len(self.bounds) == 1:
            return elab._prove_proposition(premise, environment, elab.induction_facts, site)
        # The call telescope has already substituted the actual arguments,
        # including any dependent indices, into each alternative.
        prop = elab.fresh(_PROP)
        rest = elab.substitute(premise.args[1], cast("int", premise.value), prop)
        choices: list[_Term] = []
        for _ in self.bounds:
            choices.append(elab.fresh(rest.args[0]))
            rest = rest.args[1]
        for index, choice in enumerate(choices):
            saved = elab.snapshot_metas()
            goal = elab.types[cast("int", choice.value)]
            proofs: list[_Term] = []
            try:
                for _ in range(index + 1):
                    proofs.append(elab._prove_proposition(goal.args[0], environment, elab.induction_facts, site))
                    goal = goal.args[1]
            except HoldFastError as error:
                elab.restore_metas(saved)
                if error.kind != "type" or index + 1 == len(choices):
                    raise
            else:
                return elab.wrap("lam", [prop, *choices], _apps(choice, *proofs))
        raise AssertionError("empty induction measure")

    def hypothesis(self, elab: _Elaborator, variables: list[_Term], result: _Term) -> _Term:
        # A call can pass a later parameter in an earlier position. Give the
        # telescope fresh binders so instantiation cannot capture that argument.
        hypothesis = elab.pi(self._descent(elab), result)
        for variable in reversed(variables):
            old = cast("int", variable.value)
            new = elab.fresh(elab.types[old])
            if old in elab.parameter_names:
                elab.parameter_names[cast("int", new.value)] = elab.parameter_names[old]
            hypothesis = elab.wrap("pi", [new], elab.substitute(hypothesis, old, new))
        return hypothesis

    def step(self, elab: _Elaborator, node: Node, result: _Term, environment: dict[str, _Binding]) -> _Term:
        premises = [self.below(i, bound, strict=False) for i, bound in enumerate(self.bounds)]
        facts = tuple(_Binding(elab.fresh(premise), premise) for premise in premises)
        checked = elab.block(node, environment, result, facts=facts)
        return elab.wrap("lam", [fact.term for fact in facts], checked.term)

    def proof(
        self, elab: _Elaborator, variables: list[_Term], result: _Term, recursive: _Term, body: _Term,
    ) -> _Term:
        return elab.wrap("lam", variables, self._level(elab, variables, result, recursive, body, []))

    def _level(
        self, elab: _Elaborator, variables: list[_Term], result: _Term, recursive: _Term, body: _Term,
        outer: list[_Term],
    ) -> _Term:
        index = len(outer)
        bound, measure = self.bounds[index], self.measures[index]
        fuel = elab.fresh(_NAT)
        family = elab.wrap("pi", variables, self._bounded(elab, index, fuel, result))
        signature = elab.wrap("pi", [fuel], family)
        loop = elab.fresh(signature)
        prefix = [elab.fresh(self.below(i, self.bounds[i], strict=False)) for i in range(index)]
        impossible = elab.fresh(self.below(index, _term("nat", value=0)))
        base = elab.wrap("lam", [*variables, *prefix, impossible],
                         _apps(_constant("holdfast_false_true_elim"), result, impossible))
        # At S k the strict bound reduces to measure <= k. Reintroduce every
        # earlier bound in the inner loop, so a call can change any parameter.
        loops = [*outer, _app(loop, bound)]
        if index + 1 < len(self.bounds):
            step = self._level(elab, variables, result, recursive, body, loops)
        else:
            hypothesis = loops[0]
            if outer:
                choose = elab.fresh(self._descent(elab))
                dispatch = _apps(choose, result, *(_apps(candidate, *variables) for candidate in loops))
                hypothesis = elab.wrap("lam", [*variables, choose], dispatch)
            step = elab.substitute(body, cast("int", recursive.value), hypothesis)
        match = _term(
            "nat_match", elab.wrap("lam", [fuel], family), fuel, base,
            elab.wrap("lam", [bound, *variables], step),
        )
        induction = _term(
            "fix", signature, elab.wrap("lam", [fuel], match),
            _term("nat", value=fuel.value), _term("nat", value=0), value=loop.value,
        )
        start = _apps(induction, _app(_constant("Succ"), measure), *variables, *prefix,
                      _app(_constant("holdfast_nat_leb_refl"), measure))
        return elab.wrap("lam", prefix, start)


class _DeclarationsMixin:
    def _pattern_field_use(
        self: _Elaborator, parameter: Node,
    ) -> tuple[str | None, str | None, tuple[str, ...], bytes | None] | None:
        qualifiers = self._extract_type_region_qualifiers(self.node(parameter["type"]))
        grade = pattern_grade(parameter)
        if (qualifiers.modifier is None and qualifiers.region is None and not qualifiers.type_regions
                and grade is None):
            return None
        return qualifiers.modifier, qualifiers.region, qualifiers.type_regions, grade

    def _proof_body(self: _Elaborator, declaration: Node) -> Node:
        body = self.node(declaration["body"])
        empty = body["kind"] == "block" and body["statements"] == []
        if not empty and body["kind"] != "proof_by":
            return body
        ensures = [c for c in self.nodes(declaration["contracts"]) if c.get("role") == "ensures"]
        if len(ensures) != 1:
            form = "proof {}" if empty else "proof by"
            raise self.fail("type", f"{form} requires exactly one ensures clause", body)
        assertion = {
            "kind": "assert",
            "span": ensures[0]["span"] if empty else body["span"],
            "value": ensures[0]["value"],
            "by": None if empty else body["value"],
        }
        return {"kind": "block", "span": body["span"], "statements": [assertion]}

    def _record_input_propositions(self: _Elaborator, parameters: list[_Term]) -> list[_Term]:
        propositions: list[_Term] = []
        for parameter in parameters:
            var_id = cast("int", parameter.value)
            if self.parameter_names.get(var_id) in self.out_param_names:
                continue
            head, args = self.spine(self.whnf(self.types[var_id]))
            if head.kind != "const" or not isinstance(head.value, str):
                continue
            record = self.records_by_type.get(head.value)
            if record is None:
                continue
            for invariant in record.invariants:
                predicate = self._instantiate_record_type(record, args, invariant.term)
                predicate = self.substitute(predicate, cast("int", invariant.self_var.value), parameter)
                if self.whnf(invariant.type) == _BOOL:
                    predicate = _apps(_constant("Eq"), _BOOL, predicate, _term("bool", value=1))
                propositions.append(predicate)
        return propositions

    def _bind_record_input_proofs(
        self: _Elaborator, propositions: list[_Term], environment: dict[str, _Binding],
    ) -> list[_Term]:
        witnesses: list[_Term] = []
        for index, prop in enumerate(propositions):
            witness = self.fresh(prop)
            environment[f"__holdfast_record_entry_{index}"] = _Binding(witness, prop)
            witnesses.append(witness)
        return witnesses

    def complete(self: _Elaborator, term: _Term, memo: dict[int, tuple[_Term, _Term]] | None = None) -> _Term:
        """Resolve inference variables before a term crosses its elaborator's boundary."""
        if term.kind == "raw":
            return term
        if memo is None:
            memo = {}
        tid = id(term)
        if tid in memo:
            return memo[tid][1]
        original = term
        self.tick()
        term = self.resolve(term)
        if term.kind == "raw":
            memo[tid] = (original, term)
            return term
        if term.kind == "meta":
            raise self.fail("inference", "unresolved inference variable; add a type or generic argument")
        if term.args:
            children = tuple(self.complete(child, memo) for child in term.args)
            if any(child is not previous for child, previous in zip(children, term.args, strict=True)):
                # Imported lambdas retain their binder identities. Inference in the
                # caller must see the resolved domain, never a provider-local meta.
                if term.kind in {"lam", "pi", "let"}:
                    binder = cast("int", term.value)
                    if self.types.get(binder) is term.args[0]:
                        self.types[binder] = children[0]
                term = _Term(term.kind, term.value, children)
        memo[tid] = (original, term)
        return term

    def _solver_statement(
        self: _Elaborator,
        binders: list[_Term],
        goal: _Term,
        fact_bools: list[_Term],
    ) -> tuple[_Term, bool]:
        """Generalize a solver result over declaration binders.
        For elaboration locals such as loop states, include every visible fact as a premise
        so the statement matches the discharged condition. Return it and whether it generalized.
        """
        bound = {cast("int", v.value) for v in binders}
        extra_ids = set(self.free(goal)) - bound
        premises: list[_Term] = []
        if extra_ids:
            seen: set[_Term] = set()
            for fact in fact_bools:
                if fact in seen:
                    continue
                seen.add(fact)
                premises.append(_apps(_constant("Eq"), _BOOL, fact, _term("bool", value=1)))
                extra_ids |= set(self.free(fact)) - bound
            pending = list(extra_ids)
            while pending:
                index = pending.pop()
                for dependency in set(self.free(self.types[index])) - bound - extra_ids:
                    extra_ids.add(dependency)
                    pending.append(dependency)
        statement = goal
        for premise in reversed(premises):
            statement = self.pi(premise, statement)
        extra_vars = [_term("var", value=index) for index in sorted(extra_ids)]
        statement = self.wrap("pi", [*binders, *extra_vars], statement)
        return statement, bool(extra_ids)

    def _emit_solver_trusted(
        self: _Elaborator,
        emitted: str,
        statement: _Term,
        node: Node,
        reason: str,
        generic_count: int,
    ) -> _Term:
        """Emit a counted axiom with the original obligation.
        Print Assumptions names it. Its marker supplies the ledger's location and reason.
        """
        self.complete(statement)
        axiom = f"holdfast_solver_{emitted}"
        location = self.protocol.error("trust", reason, node)
        self.output.append(
            f"(* holdfast-solver-trust: {emitted} at {location.line}:{location.column}; {reason} *)\n"
            f"Axiom {axiom} : {self.render(statement)}."
        )
        self.constants[axiom] = _Binding(_constant(axiom), statement, generic_count)
        return _constant(axiom)

    def _replace_images(self: _Elaborator, term: _Term, images: list[tuple[_Term, _Term]]) -> _Term:
        """Replace symbolic post-states by the named kernel images of the same effect."""
        if not images:
            return term
        memo: dict[int, _Term] = {}

        def walk(current: _Term) -> _Term:
            key = id(current)
            if key in memo:
                return memo[key]
            resolved = self.resolve(current)
            replaced: _Term | None = None
            for old, new in images:
                if resolved == old:
                    replaced = new
                    break
            if replaced is None:
                children = tuple(walk(child) for child in resolved.args)
                replaced = resolved if children == resolved.args else _Term(resolved.kind, resolved.value, children)
            memo[key] = replaced
            return replaced

        return walk(term)

    def _emit_obligation(
        self: _Elaborator,
        emitted: str,
        binders: list[_Term],
        prop: _Term,
        proof: _Term | None,
        node: Node,
        reason: str,
        generic_count: int,
        fact_bools: list[_Term],
        images: list[tuple[_Term, _Term]] | None = None,
    ) -> None:
        """Emit a contract obligation with a kernel proof or as a solver-trusted assumption."""
        bound = {cast("int", v.value) for v in binders}
        if proof is not None and self.free(prop) <= bound and self.free(proof) <= bound:
            signature = self.wrap("pi", binders, prop)
            definition = self.wrap("lam", binders, self._replace_images(proof, images or []))
            signature = self.complete(signature)
            definition = self.complete(definition)
            self.output.append(f"Definition {emitted} : {self.render(signature)} :=\n  {self.render(definition)}.")
        else:
            facts = [self._replace_images(fact, images or []) for fact in fact_bools]
            signature, generalized = self._solver_statement(binders, prop, facts)
            if generalized:
                reason = f"{reason}; generalized over elaboration-local state with its facts"
            definition = self._emit_solver_trusted(emitted, signature, node, reason, generic_count)
            # The axiom carries the statement; the export's type is inferred from it.
            self.output.append(f"Definition {emitted} :=\n  {self.render(definition)}.")
        self.constants[emitted] = _Binding(_constant(emitted), signature, generic_count)
        self.definitions[emitted] = definition

    def _evict_builtin_if_shadowed(self: _Elaborator, name: str) -> None:
        if name in self.builtin_unions:
            self.builtin_unions.discard(name)
            uinfo = self.unions.pop(name, None)
            self.globals.pop(name, None)
            if uinfo is not None:
                for uc in uinfo.constructors:
                    if uc.name in self.builtin_union_ctors:
                        self.builtin_union_ctors.discard(uc.name)
                        self.union_ctors.pop(uc.name, None)
                        self.globals.pop(uc.name, None)
        elif name in self.builtin_union_ctors:
            self.builtin_union_ctors.discard(name)
            self.union_ctors.pop(name, None)
            self.globals.pop(name, None)

    def _public_visibility(self: _Elaborator, modifiers: list[object], node: Node) -> bool:
        vis = [m for m in modifiers if m in {"public", "private", "internal"}]
        if len(vis) > 1:
            raise self.fail("unsupported", "conflicting visibility modifiers", node)
        return "public" in vis

    def _record_visibility(self: _Elaborator, name: str, modifiers: list[object], node: Node) -> bool:
        if name in self.module_aliases:
            raise self.fail("name", f"declaration '{name}' conflicts with an import alias", node)
        is_pub = self._public_visibility(modifiers, node)
        if is_pub:
            self.public_symbols.add(name)
        elif self.package_instance is not None and node["kind"] == "function" and "internal" in modifiers:
            self.internal_symbols.add(name)
        else:
            self.private_symbols.add(name)
        return is_pub

    def _record_declaration(self: _Elaborator, node: Node, first_meta: int) -> None:
        modifiers = node["modifiers"]
        allowed_modifiers = {"public", "private", "internal"}
        if (not isinstance(modifiers, list)
                or any(not isinstance(value, str) or value not in allowed_modifiers for value in modifiers)
                or len(modifiers) != len(set(modifiers))):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers", node)
        record_contracts: list[Node] = []
        default_clause: Node | None = None
        for c_node in self.nodes(node["contracts"]):
            if c_node["kind"] == "effects":
                if default_clause is not None:
                    raise self.fail("type", "a record may declare only one default effect bound", c_node)
                default_clause = c_node
                continue
            self.node(c_node, "contract")
            if c_node["role"] != "invariant":
                raise self.fail("unsupported", f"record contract '{c_node['role']}' is not supported", c_node)
            record_contracts.append(c_node)
        name = self.name(node["name"])
        self._evict_builtin_if_shadowed(name)
        if (name in self.globals or name in self.records or name in self.unions
                or name in self.union_ctors or name in self.interfaces or name in self.effect_sets
                or name in {"Type", "_", "this"} or "." in name):
            raise self.fail("name", f"duplicate or reserved declaration '{name}'", node)
        self._record_visibility(name, modifiers, node)
        raw_generics = self.nodes(node["generics"])
        generics, decl_regions = self._extract_regions(raw_generics)
        self.active_regions = set(decl_regions)
        parameters = self.nodes(node["parameters"])
        for param_node in parameters:
            self.node(param_node, "parameter")
            if param_node["name"] is None:
                raise self.fail("protocol", "record field requires an explicit name", param_node)
            fname = self.name(param_node["name"])
            if fname in {"Type", "_", "this"} or "." in fname:
                raise self.fail("name", f"invalid or reserved record field name '{fname}'", param_node)
            if param_node.get("const", False):
                raise self.fail("unsupported", "record fields cannot be marked const", param_node)
            pt = self.node(param_node["type"])
            if pt["kind"] == "modified_type" and pt.get("modifier") not in {"in", "ref", "shared_ref", "owned"}:
                raise self.fail("unsupported", f"record fields cannot have loan modifier '{pt.get('modifier')}'", param_node)
        variables, environment = self.telescope(generics, parameters, {}, unit=False)
        generic_vars = variables[:len(generics)]
        field_vars = variables[len(generics):]
        field_names = [self.name(p["name"]) for p in parameters]
        is_dependent = False
        for idx, fv in enumerate(field_vars):
            ftype = self.types[cast("int", fv.value)]
            if any(cast("int", earlier.value) in self.free(ftype) for earlier in field_vars[:idx]):
                is_dependent = True
                break
        tail_sig_types: tuple[_Term, ...] = ()
        if not field_vars:
            rep_type = _UNIT
        elif len(field_vars) == 1:
            rep_type = _term("prod", self.types[cast("int", field_vars[0].value)], _UNIT)
        elif is_dependent:
            curr_type = self.types[cast("int", field_vars[-1].value)]
            tail_sigs_rev: list[_Term] = [curr_type]
            for fv in reversed(field_vars[:-1]):
                fv_id = cast("int", fv.value)
                fv_type = self.types[fv_id]
                curr_type = _term("sigT", fv_type, _term("lam", fv_type, curr_type, value=fv_id))
                tail_sigs_rev.append(curr_type)
            tail_sigs_rev.reverse()
            tail_sig_types = tuple(tail_sigs_rev)
            rep_type = tail_sig_types[0]
        else:
            rep_type = self.types[cast("int", field_vars[-1].value)]
            for fv in reversed(field_vars[:-1]):
                rep_type = _term("prod", self.types[cast("int", fv.value)], rep_type)
        rep_sort = _term("sort", value=max(self.sort(rep_type), 0))
        type_sig = self.wrap("pi", generic_vars, rep_sort)
        type_def = self.wrap("lam", generic_vars, rep_type)
        self.site = node
        self.complete(type_sig)
        self.complete(type_def)
        for index in range(first_meta, len(self.metas)):
            self.complete(_term("meta", value=index))
            self.complete(self.metas[index].type)
        type_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}"
        self.output.append(f"Definition {type_emitted} : {self.render(type_sig)} :=\n  {self.render(type_def)}.")
        type_binding = _Binding(_constant(type_emitted), type_sig, len(generics))
        self.globals[name] = type_binding
        self.constants[type_emitted] = type_binding
        decl_reg_tuple = tuple(sorted(decl_regions))
        self.type_region_params[type_emitted] = decl_reg_tuple
        self.type_region_variances[type_emitted] = self._compute_record_region_variances(decl_reg_tuple, parameters)
        self.record_field_borrows[type_emitted] = tuple(
            (
                self.name(p["name"]),
                self._extract_type_region_qualifiers(self.node(p["type"])).modifier,
                self._extract_type_region_qualifiers(self.node(p["type"])).region,
            )
            for p in parameters
        )

        record_type_app = _apps(_constant(type_emitted), *generic_vars)
        if not field_vars:
            unit_var = self.fresh(_UNIT)
            self.nullary_parameters.add(cast("int", unit_var.value))
            ctor_vars = [*generic_vars, unit_var]
            ctor_body = _term("unit")
        elif len(field_vars) == 1:
            ctor_vars = [*generic_vars, field_vars[0]]
            f0_type = self.types[cast("int", field_vars[0].value)]
            ctor_body = _term("pair", f0_type, _UNIT, field_vars[0], _term("unit"))
        elif is_dependent:
            ctor_vars = [*generic_vars, *field_vars]
            ctor_body = field_vars[-1]
            for idx in range(len(field_vars) - 2, -1, -1):
                fv = field_vars[idx]
                sig_ty = tail_sig_types[idx]
                ctor_body = _term("existT", sig_ty.args[0], sig_ty.args[1], fv, ctor_body)
        else:
            ctor_vars = [*generic_vars, *field_vars]
            ctor_body = field_vars[-1]
            acc_type = self.types[cast("int", field_vars[-1].value)]
            for fv in reversed(field_vars[:-1]):
                fv_type = self.types[cast("int", fv.value)]
                ctor_body = _term("pair", fv_type, acc_type, fv, ctor_body)
                acc_type = _term("prod", fv_type, acc_type)
        ctor_sig = self.wrap("pi", ctor_vars, record_type_app)
        ctor_def = self.wrap("lam", ctor_vars, ctor_body)
        self.complete(ctor_sig)
        self.complete(ctor_def)
        ctor_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}_ctor"
        self.output.append(f"Definition {ctor_emitted} : {self.render(ctor_sig)} :=\n  {self.render(ctor_def)}.")
        ctor_binding = _Binding(_constant(ctor_emitted), ctor_sig, len(generics))
        self.constants[ctor_emitted] = ctor_binding

        record_fields: list[_RecordField] = []
        for idx, (fname, fvar) in enumerate(zip(field_names, field_vars, strict=True)):
            ftype = self.types[cast("int", fvar.value)]
            self_var = self.fresh(record_type_app)
            proj_vars = [*generic_vars, self_var]
            proj_ret_type = ftype
            if len(field_vars) == 1:
                proj_body = _apps(_constant("Fst"), ftype, _UNIT, self_var)
            elif is_dependent:
                curr_term = self_var
                curr_sig = rep_type
                for step in range(idx):
                    step_val = _term("projT1", curr_sig.args[0], curr_sig.args[1], curr_term)
                    curr_term = _term("projT2", curr_sig.args[0], curr_sig.args[1], curr_term)
                    curr_sig = self.substitute(curr_sig.args[1].args[1], cast("int", curr_sig.args[1].value), step_val)
                    earlier_rf = record_fields[step]
                    proj_call = _apps(_constant(earlier_rf.proj_const), *generic_vars, self_var)
                    proj_ret_type = self.substitute(proj_ret_type, cast("int", earlier_rf.var.value), proj_call)
                if idx < len(field_vars) - 1:
                    curr_term = _term("projT1", curr_sig.args[0], curr_sig.args[1], curr_term)
                proj_body = curr_term
            else:
                curr_term = self_var
                curr_type = rep_type
                for _ in range(idx):
                    curr_term = _apps(_constant("Snd"), curr_type.args[0], curr_type.args[1], curr_term)
                    curr_type = curr_type.args[1]
                if idx < len(field_vars) - 1:
                    curr_term = _apps(_constant("Fst"), curr_type.args[0], curr_type.args[1], curr_term)
                proj_body = curr_term
            proj_sig = self.wrap("pi", proj_vars, proj_ret_type)
            proj_def = self.wrap("lam", proj_vars, proj_body)
            self.complete(proj_sig)
            self.complete(proj_def)
            proj_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}_{fname}"
            self.output.append(f"Definition {proj_emitted} : {self.render(proj_sig)} :=\n  {self.render(proj_def)}.")
            proj_binding = _Binding(_constant(proj_emitted), proj_sig, len(generics))
            self.constants[proj_emitted] = proj_binding
            record_fields.append(
                _RecordField(
                    fname,
                    fvar,
                    ftype,
                    proj_emitted,
                    readonly_span=cast("int", fvar.value) in self.readonly_span_vars,
                    pattern_use=self._pattern_field_use(parameters[idx]),
                )
            )

        record_info = _RecordInfo(
            name=name,
            type_const=type_emitted,
            ctor_const=ctor_emitted,
            ctor_binding=ctor_binding,
            generic_vars=tuple(generic_vars),
            fields=tuple(record_fields),
            properties={},
            is_dependent=is_dependent,
            tail_sig_types=tail_sig_types,
        )
        self.records[name] = record_info
        if self.package_instance is not None:
            self.nominal_owners[type_emitted] = self.package_instance
        self.records_by_type[type_emitted] = record_info
        self.records_by_ctor[ctor_emitted] = record_info
        for idx, rf in enumerate(record_fields):
            self.record_projections[rf.proj_const] = (record_info, idx)

        generic_env: dict[str, _Binding] = {}
        for gnode in generics:
            gname = self.name(gnode["name"])
            generic_env[gname] = environment[gname]
        self._finish_record_body(
            node, name, allowed_modifiers, generics, generic_vars, generic_env,
            record_type_app, record_fields, record_contracts, record_info, default_clause,
        )

    def _distinct_declaration(self: _Elaborator, node: Node, first_meta: int) -> None:
        """Elaborate a nominal zero-cost `distinct` wrapper whose Rocq carrier is transparent."""
        modifiers = node["modifiers"]
        allowed_modifiers = {"public", "private", "internal"}
        if (not isinstance(modifiers, list)
                or any(not isinstance(value, str) or value not in allowed_modifiers for value in modifiers)
                or len(modifiers) != len(set(modifiers))):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers", node)
        record_contracts = self.nodes(node["contracts"])
        for c_node in record_contracts:
            self.node(c_node, "contract")
            if c_node["role"] != "invariant":
                raise self.fail("unsupported", f"distinct contract '{c_node['role']}' is not supported", c_node)
        name = self.name(node["name"])
        self._evict_builtin_if_shadowed(name)
        if (name in self.globals or name in self.records or name in self.unions
                or name in self.union_ctors or name in self.interfaces or name in self.effect_sets
                or name in {"Type", "_", "this"} or "." in name):
            raise self.fail("name", f"duplicate or reserved declaration '{name}'", node)
        self._record_visibility(name, modifiers, node)
        raw_generics = self.nodes(node["generics"])
        generics, decl_regions = self._extract_regions(raw_generics)
        self.active_regions = set(decl_regions)
        underlying_node = self.node(node["type"])
        if underlying_node["kind"] == "modified_type" and underlying_node.get("modifier") not in {"in", "ref", "shared_ref", "owned"}:
            raise self.fail(
                "unsupported",
                f"distinct underlying type cannot have loan modifier '{underlying_node.get('modifier')}'",
                node,
            )
        param_node: Node = {
            "kind": "parameter",
            "span": underlying_node["span"],
            "name": {"text": "Value", "span": underlying_node["span"]},
            "type": underlying_node,
            "grade": None,
        }
        variables, environment = self.telescope(generics, [param_node], {}, unit=False)
        generic_vars = variables[:len(generics)]
        fvar = variables[len(generics)]
        underlying_ty = self.types[cast("int", fvar.value)]
        rep_sort = _term("sort", value=max(self.sort(underlying_ty), 0))
        type_sig = self.wrap("pi", generic_vars, rep_sort)
        type_def = self.wrap("lam", generic_vars, underlying_ty)
        self.site = node
        self.complete(type_sig)
        self.complete(type_def)
        for index in range(first_meta, len(self.metas)):
            self.complete(_term("meta", value=index))
            self.complete(self.metas[index].type)
        type_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}"
        self.output.append(f"Definition {type_emitted} : {self.render(type_sig)} :=\n  {self.render(type_def)}.")
        type_binding = _Binding(_constant(type_emitted), type_sig, len(generics))
        self.globals[name] = type_binding
        self.constants[type_emitted] = type_binding
        decl_reg_tuple = tuple(sorted(decl_regions))
        self.type_region_params[type_emitted] = decl_reg_tuple
        self.type_region_variances[type_emitted] = self._compute_record_region_variances(decl_reg_tuple, [param_node])
        qual = self._extract_type_region_qualifiers(underlying_node)
        self.record_field_borrows[type_emitted] = (("Value", qual.modifier, qual.region),)

        record_type_app = _apps(_constant(type_emitted), *generic_vars)
        ctor_vars = [*generic_vars, fvar]
        ctor_sig = self.wrap("pi", ctor_vars, record_type_app)
        ctor_def = self.wrap("lam", ctor_vars, fvar)
        self.complete(ctor_sig)
        self.complete(ctor_def)
        ctor_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}_ctor"
        self.output.append(f"Definition {ctor_emitted} : {self.render(ctor_sig)} :=\n  {self.render(ctor_def)}.")
        ctor_binding = _Binding(_constant(ctor_emitted), ctor_sig, len(generics))
        self.constants[ctor_emitted] = ctor_binding

        proj_self = self.fresh(record_type_app)
        proj_vars = [*generic_vars, proj_self]
        proj_sig = self.wrap("pi", proj_vars, underlying_ty)
        proj_def = self.wrap("lam", proj_vars, proj_self)
        self.complete(proj_sig)
        self.complete(proj_def)
        proj_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}_Value"
        self.output.append(f"Definition {proj_emitted} : {self.render(proj_sig)} :=\n  {self.render(proj_def)}.")
        self.constants[proj_emitted] = _Binding(_constant(proj_emitted), proj_sig, len(generics))

        record_fields = [
            _RecordField(
                "Value",
                fvar,
                underlying_ty,
                proj_emitted,
                readonly_span=cast("int", fvar.value) in self.readonly_span_vars,
            )
        ]
        record_info = _RecordInfo(
            name=name,
            type_const=type_emitted,
            ctor_const=ctor_emitted,
            ctor_binding=ctor_binding,
            generic_vars=tuple(generic_vars),
            fields=tuple(record_fields),
            properties={},
            is_dependent=False,
            is_distinct=True,
        )
        self.records[name] = record_info
        if self.package_instance is not None:
            self.nominal_owners[type_emitted] = self.package_instance
        self.records_by_type[type_emitted] = record_info
        self.records_by_ctor[ctor_emitted] = record_info
        self.record_projections[proj_emitted] = (record_info, 0)

        generic_env: dict[str, _Binding] = {}
        for gnode in generics:
            gname = self.name(gnode["name"])
            generic_env[gname] = environment[gname]
        self._finish_record_body(
            node, name, allowed_modifiers, generics, generic_vars, generic_env,
            record_type_app, record_fields, record_contracts, record_info,
        )

    def _finish_record_body(
        self: _Elaborator,
        node: Node,
        name: str,
        allowed_modifiers: set[str],
        generics: list[Node],
        generic_vars: list[_Term],
        generic_env: dict[str, _Binding],
        record_type_app: _Term,
        record_fields: list[_RecordField],
        record_contracts: list[Node],
        record_info: _RecordInfo,
        default_clause: Node | None = None,
    ) -> None:
        default_effects = None
        if default_clause is not None:
            values = self.nodes(default_clause["values"])
            value = values[0] if len(values) == 1 else None
            receiver_access = (
                value is not None and value["kind"] == "call"
                and self._dotted_member_path(self.node(value["callee"])) in {"reads", "writes"}
                and len(self.nodes(value["arguments"])) == 1
            )
            if value is None or (not receiver_access and self._dotted_member_path(value) is None):
                raise self.fail("type", "expected none, a named effect set, reads(this), or writes(this) as record default",
                                default_clause)
            receiver = _Binding(self.fresh(record_type_app), record_type_app)
            default_effects = default_clause, self._parse_effects_clause(default_clause, {"this": receiver}, {"this"})
        member_declarations = self.nodes(node["declarations"])
        field_names = {record_field.name for record_field in record_fields}
        for member_node in member_declarations:
            if member_node["kind"] != "view":
                continue
            modifiers = cast("list[str]", member_node["modifiers"])
            if any(modifier not in allowed_modifiers for modifier in modifiers) or len(modifiers) > 1:
                raise self.fail("unsupported", "receiver views accept one visibility modifier", member_node)
            view_name = self.name(member_node["name"])
            if view_name in field_names or view_name in record_info.receiver_views or view_name in {"this", "_"}:
                raise self.fail("name", f"duplicate or reserved receiver view '{view_name}'", member_node)
            names: list[str] = []
            for part in self.nodes(member_node["parts"]):
                path = loans._view_field(part["value"])
                if path is None or len(path) != 1 or part["grows"]:
                    raise self.fail("unsupported", "receiver views require fixed record fields", part)
                (field_name,) = path
                if field_name not in field_names:
                    raise self.fail("name", f"unknown receiver view field '{field_name}'", part)
                if field_name in names:
                    raise self.fail("type", f"repeated receiver view field '{field_name}'", part)
                names.append(field_name)
            record_info.receiver_views[view_name] = tuple(names)
        for member_node in member_declarations:
            self.site = member_node
            if member_node["kind"] not in {"property", "definition", "function", "view"}:
                raise self.fail(
                    "unsupported",
                    f"record member '{member_node['kind']}' requires the full frontend",
                    member_node,
                )
            if member_node["kind"] != "property":
                continue
            prop_first_meta = len(self.metas)
            p_modifiers = member_node["modifiers"]
            if (not isinstance(p_modifiers, list)
                    or any(not isinstance(value, str) or value not in allowed_modifiers for value in p_modifiers)
                    or len(p_modifiers) != len(set(p_modifiers))):
                raise self.fail("unsupported", "unsupported or repeated declaration modifiers", member_node)
            self.no_roles(member_node, "contracts")
            prop_name = self.name(member_node["name"])
            if (prop_name in {"Type", "_", "this"} or "." in prop_name
                    or any(rf.name == prop_name for rf in record_fields)
                    or prop_name in record_info.receiver_views
                    or prop_name in record_info.properties):
                raise self.fail("name", f"duplicate or reserved property '{prop_name}' on record '{name}'", member_node)
            self_var = self.fresh(record_type_app)
            prop_env = dict(generic_env)
            prop_env["this"] = _Binding(self_var, record_type_app)
            for idx, rf in enumerate(record_fields):
                if rf.name not in generic_env:
                    rf_type = self._instantiate_record_field_type(record_info, list(generic_vars), idx, self_var)
                    prop_env[rf.name] = _Binding(_apps(_constant(rf.proj_const), *generic_vars, self_var), rf_type)
            prop_type = self.type(self.node(member_node["type"]), prop_env)
            prop_body = self.check(self.node(member_node["value"]), prop_type, prop_env)
            prop_vars = [*generic_vars, self_var]
            prop_sig = self.wrap("pi", prop_vars, prop_type)
            prop_def = self.wrap("lam", prop_vars, prop_body)
            self.site = member_node
            self.complete(prop_sig)
            self.complete(prop_def)
            for index in range(prop_first_meta, len(self.metas)):
                self.complete(_term("meta", value=index))
                self.complete(self.metas[index].type)
            prop_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}_{prop_name}"
            self._classify_phase(prop_emitted, self.node(member_node["value"]), executable=False)
            self.output.append(f"Definition {prop_emitted} : {self.render(prop_sig)} :=\n  {self.render(prop_def)}.")
            prop_binding = _Binding(_constant(prop_emitted), prop_sig, len(generics))
            self.constants[prop_emitted] = prop_binding
            self.definitions[prop_emitted] = prop_def
            record_info.properties[prop_name] = _RecordProperty(
                prop_name, self_var, prop_type, prop_emitted,
                private_to=None if self._public_visibility(p_modifiers, member_node) else self.module_name,
            )

        invariants_list: list[_RecordInvariant] = []
        seen_inv_names: set[str] = set()
        for inv_idx, c_node in enumerate(record_contracts):
            self.site = c_node
            inv_first_meta = len(self.metas)
            raw_cname = c_node.get("name")
            if raw_cname is not None:
                cname = self.name(raw_cname)
                if cname in seen_inv_names:
                    raise self.fail("name", f"duplicate invariant clause name '{cname}' on record '{name}'", c_node)
                seen_inv_names.add(cname)
            else:
                cname = f"__anon_invariant_{inv_idx}"
            self_var = self.fresh(record_type_app)
            inv_env = dict(generic_env)
            inv_env["this"] = _Binding(self_var, record_type_app)
            for idx, rf in enumerate(record_fields):
                if rf.name not in generic_env:
                    rf_type = self._instantiate_record_field_type(record_info, list(generic_vars), idx, self_var)
                    inv_env[rf.name] = _Binding(_apps(_constant(rf.proj_const), *generic_vars, self_var), rf_type)
            for pname, rp in record_info.properties.items():
                if pname not in generic_env:
                    rp_type = self.substitute(rp.type, cast("int", rp.self_var.value), self_var)
                    inv_env[pname] = _Binding(_apps(_constant(rp.prop_const), *generic_vars, self_var), rp_type)
            val_node = self.node(c_node["value"])
            saved_inv_metas = self.snapshot_metas()
            try:
                inv_b = self.expression(val_node, inv_env)
                inv_w = self.whnf(inv_b.type)
                if inv_w == _BOOL or self._is_prop_type(inv_w):
                    inv_term, inv_type = inv_b.term, inv_w
                else:
                    self.restore_metas(saved_inv_metas)
                    inv_term = self.proposition(val_node, inv_env)
                    inv_type = _PROP
            except HoldFastError:
                self.restore_metas(saved_inv_metas)
                inv_term = self.proposition(val_node, inv_env)
                inv_type = _PROP
            self.site = c_node
            self.complete(inv_term)
            self.complete(inv_type)
            for index in range(inv_first_meta, len(self.metas)):
                self.complete(_term("meta", value=index))
                self.complete(self.metas[index].type)
            invariants_list.append(_RecordInvariant(cname, self_var, inv_term, inv_type, c_node))
        record_info.invariants = tuple(invariants_list)
        self._lint_contracts(
            "invariant", [(entry.node, entry.term) for entry in invariants_list],
            record_binders=tuple(entry.self_var for entry in invariants_list),
        )

        for member_node in member_declarations:
            if member_node["kind"] in {"definition", "function"}:
                self._elaborate_record_method_declaration(
                    record_info,
                    name,
                    generics,
                    generic_vars,
                    generic_env,
                    record_type_app,
                    record_fields,
                    member_node,
                    allowed_modifiers,
                    default_effects,
                )

    def _check_receiver_view_body(
        self: _Elaborator, node: Node, fields: tuple[str, ...], view_name: str,
    ) -> None:
        # Only a selected field can introduce a runtime use of the receiver.
        if node.get("kind") == "name" and self.name(node["name"]) == "this":
            raise self.fail("type", f"receiver view '{view_name}' cannot access the whole receiver", node)
        if node.get("kind") == "member":
            base = self._unwrap_group(self.node(node["value"]))
            if base["kind"] == "name" and self.name(base["name"]) == "this":
                member = self.name(node["name"])
                if member not in fields:
                    raise self.fail("type", f"field '{member}' is outside receiver view '{view_name}'", node)
                return
        for value in node.values():
            children = value if isinstance(value, list) else (value,)
            for child in children:
                if isinstance(child, dict) and "kind" in child:
                    self._check_receiver_view_body(cast("Node", child), fields, view_name)

    def _elaborate_record_method_declaration(
        self: _Elaborator,
        record_info: _RecordInfo,
        name: str,
        generics: list[Node],
        generic_vars: list[_Term],
        generic_env: dict[str, _Binding],
        record_type_app: _Term,
        record_fields: list[_RecordField],
        member_node: Node,
        allowed_modifiers: set[str],
        default_effects: tuple[Node, _ParsedEffects] | None,
    ) -> None:
        self.site = member_node
        m_first_meta = len(self.metas)
        m_kind = cast("str", member_node["kind"])
        m_modifiers = member_node["modifiers"]
        m_allowed = allowed_modifiers | {"const"}
        if (
            not isinstance(m_modifiers, list)
            or any(not isinstance(value, str) or value not in m_allowed for value in m_modifiers)
            or len(m_modifiers) != len(set(m_modifiers))
        ):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers", member_node)
        self.no_roles(member_node, "cancel")
        m_generics = self.nodes(member_node["generics"])
        method_name = self.name(member_node["name"])
        if (
            method_name in {"Type", "_", "this"}
            or "." in method_name
            or any(rf.name == method_name for rf in record_fields)
            or method_name in record_info.properties
            or method_name in record_info.methods
            or method_name in record_info.receiver_views
        ):
            raise self.fail(
                "name", f"duplicate or reserved member '{method_name}' on record '{name}'", member_node
            )
        requires_clauses: list[Node] = []
        ensures_clauses: list[Node] = []
        effects_clauses: list[Node] = []
        for contract in self.nodes(member_node["contracts"]):
            if contract["kind"] == "effects":
                effects_clauses.append(contract)
                continue
            self.node(contract, "contract")
            role = contract["role"]
            if role == "requires":
                requires_clauses.append(contract)
            elif role == "ensures":
                ensures_clauses.append(contract)
            else:
                raise self.fail(
                    "unsupported",
                    f"contract '{role}' on record method requires the full frontend",
                    contract,
                )
        if len(effects_clauses) > 1:
            raise self.fail("type", "at most one effects clause is permitted", effects_clauses[1])
        public_method = self._public_visibility(m_modifiers, member_node)
        infer_effects = m_kind == "function" and not public_method and not effects_clauses
        inherited = default_effects if m_kind == "function" and not effects_clauses else None
        m_params = self.nodes(member_node["parameters"])
        try:
            receiver = loans._receiver_parameter(m_params[0]) if m_params else None
        except loans.AnalysisRefusalError as error:
            raise self.fail("unsupported", str(error), m_params[0]) from error
        view_name = receiver[1] if receiver is not None else None
        receiver_fields: tuple[str, ...] = ()
        mutable_receiver = False
        if view_name is not None and receiver is not None:
            receiver_param = m_params[0]
            receiver_type = self.node(receiver_param["type"])
            self.no_roles(receiver_param, "grade")
            if (
                receiver_param.get("const", False)
                or receiver_type["kind"] != "modified_type"
                or receiver_type.get("lifetime") is not None
                or self.node(receiver_type["type"]).get("arguments")
                or m_kind != "function"
                or (receiver[0] == "exclusive" and not receiver[2])
            ):
                raise self.fail("unsupported", "receiver views require an executable in or ref receiver", receiver_param)
            receiver_fields = record_info.receiver_views.get(view_name, ())
            if not receiver_fields:
                raise self.fail("name", f"unknown receiver view '{view_name}'", receiver_param)
            mutable_receiver = receiver[2]
            if mutable_receiver and (record_info.is_dependent or record_info.invariants):
                raise self.fail("unsupported", "exclusive receiver views require independent record fields without invariants", receiver_param)
            if not loans._is_scalar_value_type(member_node["result"]):
                raise self.fail("unsupported", "receiver view methods require a scalar result", self.node(member_node["result"]))
            m_params = m_params[1:]
            for param in m_params:
                if loans._type_modifiers(param["type"]) & {"ref", "out", "shared_mut"}:
                    raise self.fail("unsupported", "receiver view methods do not return updates through other arguments", param)
        m_param_names: set[str] = set()
        m_param_labels: list[str | None] = []
        for p_node in m_params:
            self.node(p_node, "parameter")
            if p_node["name"] is not None:
                pname = self.name(p_node["name"])
                if pname == "this":
                    raise self.fail("name", "duplicate or invalid local binding 'this'", p_node)
                m_param_names.add(pname)
                m_param_labels.append(pname)
            else:
                m_param_labels.append(None)
        for g_node in m_generics:
            self.node(g_node, "generic_parameter")
            gname = self.name(g_node["name"])
            if gname == "this":
                raise self.fail("name", "duplicate or invalid local binding 'this'", g_node)
            m_param_names.add(gname)
        self_var = self.fresh(record_type_app)
        self.parameter_names[cast("int", self_var.value)] = "this"
        base_env = dict(generic_env)
        base_env["this"] = _Binding(self_var, record_type_app)
        if view_name is None:
            for idx, rf in enumerate(record_fields):
                if rf.name not in generic_env and rf.name not in m_param_names:
                    rf_type = self._instantiate_record_field_type(record_info, list(generic_vars), idx, self_var)
                    base_env[rf.name] = _Binding(_apps(_constant(rf.proj_const), *generic_vars, self_var), rf_type)
            for pname, rp in record_info.properties.items():
                if pname not in generic_env and pname not in m_param_names:
                    rp_type = self.substitute(rp.type, cast("int", rp.self_var.value), self_var)
                    base_env[pname] = _Binding(_apps(_constant(rp.prop_const), *generic_vars, self_var), rp_type)
        self.mutable_locals = set()
        self.shared_ref_locals.clear()
        self.local_borrows.clear()
        self.indexed_local_borrows.clear()
        self.indexed_borrow_peers.clear()
        self.indexed_borrow_serial = 0
        self.readonly_in_params.clear()
        if mutable_receiver:
            self.mutable_locals.add("this")
        elif view_name is not None:
            self.readonly_in_params.add("this")
        self.final_return_facts = []
        m_vars, method_env = self.telescope(m_generics, m_params, base_env, unit=True)
        m_gen_vars = m_vars[:len(m_generics)]
        param_vars = m_vars[len(m_generics):]
        m_ref_param_names = self.mutable_locals | self.shared_ref_locals
        if effects_clauses:
            effect_clause: Node | None = effects_clauses[0]
            m_effects = self._parse_effects_clause(effects_clauses[0], method_env, m_ref_param_names)
        elif inherited is not None:
            effect_clause, m_effects = inherited
            if m_effects.writes and not mutable_receiver:
                raise self.fail("type", "record default writes(this) needs a ref receiver view or a method effect override",
                                member_node)
        else:
            effect_clause = None
            m_effects = _ParsedEffects(set(), set(), set(), set(), set(), (), False)
        m_effect_reads, m_effect_writes, m_effect_calls = (
            m_effects.reads,
            m_effects.writes,
            m_effects.calls,
        )
        self.entry_env = dict(method_env)
        self.final_ref_bindings = dict(method_env)
        req_bool_terms: list[_Term] = []
        call_requirements: list[_Term] = []
        req_vars = self._bind_record_input_proofs(
            self._record_input_propositions([self_var, *param_vars]), method_env
        )
        for req_idx, req_contract in enumerate(requires_clauses):
            req_val_node = self.node(req_contract["value"])
            saved_req_metas = self.snapshot_metas()
            req_val: _Binding | None = None
            if req_val_node["kind"] != "quantifier":
                try:
                    req_val = self.expression(req_val_node, method_env)
                except HoldFastError:
                    self.restore_metas(saved_req_metas)
                    req_val = None
            if req_val is not None and self.whnf(req_val.type) == _BOOL:
                req_bool_terms.append(req_val.term)
                call_requirements.append(req_val.term)
                eq_prop = _apps(_constant("Eq"), _BOOL, req_val.term, _term("bool", value=1))
                req_var = self.fresh(eq_prop)
                req_vars.append(req_var)
                method_env[f"__holdfast_req_{req_idx}"] = _Binding(req_var, eq_prop)
            else:
                self.restore_metas(saved_req_metas)
                req_prop = self.proposition(req_val_node, method_env)
                call_requirements.append(req_prop)
                req_var = self.fresh(req_prop)
                req_vars.append(req_var)
                method_env[f"__holdfast_req_{req_idx}"] = _Binding(req_var, req_prop)
                if req_prop.kind == "app":
                    head_p, args_p = self.spine(req_prop)
                    if (
                        head_p.kind == "const"
                        and head_p.value == "Eq"
                        and len(args_p) == 3
                        and self.whnf(args_p[0]) == _BOOL
                    ):
                        rhs_w = self.whnf(args_p[2])
                        if rhs_w.kind == "bool" and rhs_w.value == 1:
                            req_bool_terms.append(args_p[1])
        self._lint_contracts(
            "requires", list(zip(requires_clauses, call_requirements, strict=True)),
            type_inputs=(self_var, *param_vars),
        )
        result_ty = self.type(self.node(member_node["result"]), method_env)
        raw_body = member_node["value"] if m_kind == "definition" else member_node["body"]
        if raw_body is None:
            raise self.fail("unsupported", "abstract callable signatures have no emitted implementation", member_node)
        body_node = self.node(raw_body)
        if m_kind == "definition":
            body_node = definition_expression(body_node)
        if view_name is not None:
            self._check_receiver_view_body(body_node, receiver_fields, view_name)
        prev_ret = self.current_return_type
        self.current_return_type = result_ty
        entry_body_facts = [*req_bool_terms, *self._fact_bool_terms((), method_env)]
        saved_body_facts = list(self.active_facts)
        self.active_facts.extend(entry_body_facts)
        prev_effect_calls = self.active_effect_calls
        prev_forbidden_rules = self.active_forbidden_rules
        prev_executable = self.in_executable_function
        self.in_executable_function = m_kind == "function"
        method_invocations: set[_EffectInvocation] = set()
        self.body_effect_invocations = method_invocations
        if effect_clause is not None:
            self.active_effect_calls = set(m_effect_calls)
            self.active_forbidden_rules = m_effects.forbid_rules
        if infer_effects:
            m_effect_calls = set()
            self.inferred_effect_calls = m_effect_calls
            self.inferred_effect_parameters = {
                cast("int", var.value) for var in param_vars if cast("int", var.value) in self.parameter_names
            }
            self.inferred_effect_parameters.add(cast("int", self_var.value))
        try:
            self.runtime_writes.clear()
            self.runtime_reads.clear()
            self.unread_loan_sites.clear()
            self.unread_loan_applications.clear()
            self.result_bindings.clear()
            body_term = self.check(body_node, result_ty, method_env)
            if effect_clause is not None:
                actual_reads, actual_writes = self._verify_closed_effects(
                    effect_clause,
                    m_params,
                    m_ref_param_names,
                    m_effect_reads,
                    m_effect_writes,
                    body_node,
                    body_term,
                    self_var=self_var,
                    forbid_reads=m_effects.forbid_reads,
                    forbid_writes=m_effects.forbid_writes,
                )
                if infer_effects:
                    m_effect_reads, m_effect_writes = actual_reads, actual_writes
            elif m_kind == "function":
                m_effect_reads, m_effect_writes = self._memory_footprint(
                    m_params, m_ref_param_names, body_node, body_term, self_var=self_var)
            self._check_callable_loans(member_node, enclosing_type=name)
        finally:
            self.inferred_effect_calls = None
            self.inferred_effect_parameters = None
            self.active_effect_calls = prev_effect_calls
            self.active_forbidden_rules = prev_forbidden_rules
            self.in_executable_function = prev_executable
            self.body_effect_invocations = None
            self.active_facts = saved_body_facts
            self.current_return_type = prev_ret
        all_vars = [*generic_vars, *m_gen_vars, self_var, *param_vars]
        m_sig = self.wrap("pi", all_vars, result_ty)
        m_def = self.wrap("lam", all_vars, body_term)
        self.site = member_node
        self.complete(m_sig)
        self.complete(m_def)
        for index in range(m_first_meta, len(self.metas)):
            self.complete(_term("meta", value=index))
            self.complete(self.metas[index].type)
        m_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}_{method_name}"
        self._classify_phase(m_emitted, body_node, executable=m_kind == "function")
        if m_effect_reads or m_effect_writes:
            self.nonstatic_callables.add(m_emitted)
        if m_kind == "function":
            self.checked_resource_consumers.add(m_emitted)
        self.output.append(f"Definition {m_emitted} : {self.render(m_sig)} :=\n  {self.render(m_def)}.")
        m_binding = _Binding(_constant(m_emitted), m_sig, len(generics) + len(m_generics))
        self.constants[m_emitted] = m_binding
        self.definitions[m_emitted] = m_def
        if m_kind == "function":
            self.sealed_bodies.add(m_emitted)
        receiver_post_const = None
        if mutable_receiver:
            receiver_post_const = f"{m_emitted}_post_this"
            post_sig = self.wrap("pi", all_vars, record_type_app)
            post_def = self.wrap("lam", all_vars, self.final_ref_bindings["this"].term)
            self.complete(post_def)
            self.output.append(f"Definition {receiver_post_const} : {self.render(post_sig)} :=\n  {self.render(post_def)}.")
            self.constants[receiver_post_const] = _Binding(_constant(receiver_post_const), post_sig, len(generics) + len(m_generics))
            self.definitions[receiver_post_const] = post_def
            self.sealed_bodies.add(receiver_post_const)
        self.callable_source_names[m_emitted] = f"{name}.{method_name}"
        self._save_effect_invocations(m_emitted, method_invocations, param_vars, set() if infer_effects else m_effects.calls)
        if effect_clause is not None or infer_effects:
            self.callable_has_effects.add(m_emitted)
            named_calls, callback_positions = self._split_effect_calls(m_effect_calls, m_params, method_env)
            self.callable_effect_calls[m_emitted] = named_calls
            self.callable_callback_effects[m_emitted] = callback_positions
            self.callable_effect_reads[m_emitted] = {
                i for i, p in enumerate(m_params) if p["name"] and self.name(p["name"]) in m_effect_reads
            }
            self.callable_effect_writes[m_emitted] = {
                i for i, p in enumerate(m_params) if p["name"] and self.name(p["name"]) in m_effect_writes
            }
        elif m_kind == "function":
            self.untracked_effect_functions.add(m_emitted)
        param_ids = tuple(cast("int", v.value) for v in all_vars)
        preconditions = tuple((param_ids, req_t) for req_t in call_requirements)
        if preconditions:
            self.callable_preconditions[m_emitted] = list(preconditions)
        if ensures_clauses:
            post_env = dict(method_env)
            if mutable_receiver:
                post_env["this"] = self.final_ref_bindings["this"]
            call_term = _apps(_constant(m_emitted), *all_vars)
            post_env["result"] = _Binding(call_term, result_ty)
            post_vars = [*all_vars, *req_vars]
            saved_post_facts = list(self.active_facts)
            self.active_facts.extend(
                [
                    *req_bool_terms,
                    *self.final_return_facts,
                    *self._fact_bool_terms((), self.entry_env),
                    *self._fact_bool_terms((), post_env),
                ]
            )
            self.post_env = dict(post_env)
            try:
                method_ensures: list[tuple[Node, _Term]] = []
                earlier: list[_Term] = []
                for ens_idx, ens_contract in enumerate(ensures_clauses):
                    self.reset_budget()
                    ens_val_node = self.node(ens_contract["value"])
                    with self._clause_facts(earlier):
                        ens_prop = self.asserted_proposition(ens_val_node, post_env)
                    method_ensures.append((ens_contract, ens_prop))
                    ens_proof: _Term | None
                    try:
                        ens_proof = self._prove_proposition(ens_prop, post_env, (), ens_contract)
                    except HoldFastError:
                        if not (
                            self._prove_extracted_equality_with_domain_solver(ens_prop, post_env)
                            or self._prove_bool_expr_with_domain_solver(ens_val_node, post_env)
                        ):
                            raise
                        ens_proof = None
                    self._emit_obligation(
                        f"{m_emitted}_ensures_{ens_idx}",
                        post_vars,
                        ens_prop,
                        ens_proof,
                        ens_contract,
                        "method postcondition discharged by the untrusted solver",
                        len(generics) + len(m_generics),
                        [*self.active_facts, *self._fact_bool_terms((), post_env)],
                    )
                    earlier.extend(self._fact_bool_terms((_Binding(_term("unit"), ens_prop),), {}))
                if not m_ref_param_names:
                    self._lint_contracts(
                        "ensures", method_ensures, type_inputs=(self_var, *param_vars),
                        entry_facts=tuple(zip(requires_clauses, call_requirements, strict=True)),
                    )
            finally:
                self.post_env = {}
                self.active_facts = saved_post_facts
        method = _RecordMethod(
            name=method_name,
            method_const=m_emitted,
            returns_receiver_loan=loans._returns_borrow_from(member_node["result"], "this"),
            reads_receiver="this" in m_effect_reads,
            writes_receiver="this" in m_effect_writes,
            binding=m_binding,
            method_generics=len(m_generics),
            param_labels=tuple(m_param_labels),
            nullary=not bool(m_params),
            private_to=None if public_method else self.module_name,
            receiver_fields=receiver_fields,
            receiver_post_const=receiver_post_const,
            record_default_span=runtime_site(inherited[0])[1:] if inherited is not None else None,
        )
        record_info.methods[method_name] = method
        self.methods_by_const[m_emitted] = method

    def _contains_indexed_family(self: _Elaborator, term: _Term, name: str) -> bool:
        self.tick()
        return term == _constant(name) or any(self._contains_indexed_family(arg, name) for arg in term.args)

    def _union_declaration(self: _Elaborator, node: Node, first_meta: int) -> None:
        modifiers = node["modifiers"]
        allowed_modifiers = {"public", "private", "internal"}
        if (not isinstance(modifiers, list)
                or any(not isinstance(value, str) or value not in allowed_modifiers for value in modifiers)
                or len(modifiers) != len(set(modifiers))):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers", node)
        self.no_roles(node, "contracts")
        name = self.name(node["name"])
        self._evict_builtin_if_shadowed(name)
        if (name in self.globals or name in self.records or name in self.unions
                or name in self.union_ctors or name in self.interfaces or name in self.effect_sets
                or name in {"Type", "_", "this"} or "." in name):
            raise self.fail("name", f"duplicate or reserved declaration '{name}'", node)
        is_pub = self._record_visibility(name, modifiers, node)
        raw_generics = self.nodes(node["generics"])
        generics, decl_regions = self._extract_regions(raw_generics)
        self.active_regions = set(decl_regions)
        constructors = self.nodes(node["constructors"])
        if not constructors:
            raise self.fail("unsupported", "empty union declarations require the full frontend", node)
        generic_vars, generic_env = self.telescope(generics, [], {}, unit=False)
        type_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}"
        index_var = None
        ctor_generics = generic_vars
        if any(ctor["result"] is not None for ctor in constructors):
            if (not generics or generics[-1]["mode"] != "ghost"
                    or any(generic["mode"] != "type" for generic in generics[:-1])
                    or self.whnf(self.types[cast("int", generic_vars[-1].value)]) != _NAT
                    or decl_regions):
                raise self.fail("unsupported", "indexed unions require one trailing ghost Nat index", node)
            index_var = generic_vars[-1]
            ctor_generics = generic_vars[:-1]
            generic_env = dict(generic_env)
            del generic_env[self.name(generics[-1]["name"])]
            provisional = _Binding(_constant(type_emitted), self.wrap("pi", generic_vars, _SORT), len(generics))
            self.globals[name] = provisional
            self.constants[type_emitted] = provisional
        seen_ctors: set[str] = set()
        ctor_specs: list[
            tuple[Node, str, list[str], list[_Term], _Term, bool, tuple[_Term, ...], _Term | None]
        ] = []
        for ctor_node in constructors:
            self.node(ctor_node, "constructor")
            self.no_roles(ctor_node, "contracts")
            cname = self.name(ctor_node["name"])
            if not cname or not "A" <= cname[0] <= "Z":
                raise self.fail("name", "constructor declaration requires an uppercase initial", ctor_node)
            self._evict_builtin_if_shadowed(cname)
            if (cname in self.globals or cname in self.records or cname in self.unions
                    or cname in self.union_ctors or cname in self.interfaces or cname in self.effect_sets
                    or cname == name or cname in seen_ctors
                    or cname in {"Type", "_", "this"} or "." in cname):
                raise self.fail("name", f"duplicate or reserved union constructor '{cname}'", ctor_node)
            seen_ctors.add(cname)
            if is_pub:
                self.public_symbols.add(cname)
            else:
                self.private_symbols.add(cname)
            cparams = self.nodes(ctor_node["parameters"])
            for param_node in cparams:
                self.node(param_node, "parameter")
                if param_node["name"] is None:
                    raise self.fail("protocol", "union constructor field requires an explicit name", param_node)
                fname = self.name(param_node["name"])
                if fname in {"Type", "_", "this"} or "." in fname:
                    raise self.fail("name", f"invalid or reserved union constructor field name '{fname}'", param_node)
                if param_node.get("const", False):
                    raise self.fail("unsupported", "union constructor fields cannot be marked const", param_node)
                pt = self.node(param_node["type"])
                if index_var is not None and pt["kind"] == "modified_type":
                    raise self.fail("unsupported", "indexed union fields require plain mathematical types", pt)
                if pt["kind"] == "modified_type" and pt.get("modifier") not in {"in", "ref", "shared_ref", "owned"}:
                    raise self.fail("unsupported", f"union constructor fields cannot have loan modifier '{pt.get('modifier')}'", param_node)
            field_vars, field_env = self.telescope([], cparams, generic_env, unit=False)
            field_names = [self.name(p["name"]) for p in cparams]
            is_dep = False
            for idx, fv in enumerate(field_vars):
                ftype = self.types[cast("int", fv.value)]
                if any(cast("int", earlier.value) in self.free(ftype) for earlier in field_vars[:idx]):
                    is_dep = True
                    break
            tail_sig_types: tuple[_Term, ...] = ()
            result_index = None
            if index_var is not None:
                if ctor_node["result"] is None:
                    raise self.fail("type", "indexed union constructor requires a result index", ctor_node)
                for fv in field_vars:
                    ftype = self.types[cast("int", fv.value)]
                    if self._contains_indexed_family(ftype, type_emitted):
                        raise self.fail("unsupported", "recursive indexed union fields require an inductive family", ctor_node)
                result_node = self.node(ctor_node["result"])
                head, args = self.spine(self.type(result_node, field_env))
                if head != _constant(type_emitted) or args[:-1] != ctor_generics or len(args) != len(generic_vars):
                    raise self.fail("type", "constructor result must use its union and uniform type parameters", result_node)
                result_index = args[-1]
                if self._contains_indexed_family(result_index, type_emitted):
                    raise self.fail("unsupported", "an indexed union cannot occur in its own result index", result_node)
                curr_type = _apps(_constant("Eq"), _NAT, result_index, index_var)
                tails = [curr_type]
                for fv in reversed(field_vars):
                    fv_type = self.types[cast("int", fv.value)]
                    curr_type = _term("sigT", fv_type, _term("lam", fv_type, curr_type, value=fv.value))
                    tails.append(curr_type)
                tail_sig_types = tuple(reversed(tails))
                payload_type = tail_sig_types[0]
                is_dep = True
            elif not field_vars:
                payload_type = _UNIT
            elif len(field_vars) == 1:
                f0_type = self.types[cast("int", field_vars[0].value)]
                payload_type = _term("prod", f0_type, _UNIT) if len(constructors) == 1 else f0_type
            elif is_dep:
                curr_type = self.types[cast("int", field_vars[-1].value)]
                tail_sigs_rev: list[_Term] = [curr_type]
                for fv in reversed(field_vars[:-1]):
                    fv_id = cast("int", fv.value)
                    fv_type = self.types[fv_id]
                    curr_type = _term("sigT", fv_type, _term("lam", fv_type, curr_type, value=fv_id))
                    tail_sigs_rev.append(curr_type)
                tail_sigs_rev.reverse()
                tail_sig_types = tuple(tail_sigs_rev)
                payload_type = tail_sig_types[0]
            else:
                payload_type = self.types[cast("int", field_vars[-1].value)]
                for fv in reversed(field_vars[:-1]):
                    payload_type = _term("prod", self.types[cast("int", fv.value)], payload_type)
            ctor_specs.append((ctor_node, cname, field_names, field_vars, payload_type, is_dep, tail_sig_types, result_index))

        payload_types = [spec[4] for spec in ctor_specs]
        if len(constructors) == 1:
            suffix_types = [payload_types[0]]
            rep_type = payload_types[0]
        else:
            suffix_types = [payload_types[-1]]
            for pt in reversed(payload_types[:-1]):
                suffix_types.append(_term("sum", pt, suffix_types[-1]))
            suffix_types.reverse()
            rep_type = suffix_types[0]
        rep_sort = _term("sort", value=max(self.sort(rep_type), 0))
        type_sig = self.wrap("pi", generic_vars, rep_sort)
        type_def = self.wrap("lam", generic_vars, rep_type)
        self.site = node
        self.complete(type_sig)
        self.complete(type_def)
        for index in range(first_meta, len(self.metas)):
            self.complete(_term("meta", value=index))
            self.complete(self.metas[index].type)
        self.output.append(f"Definition {type_emitted} : {self.render(type_sig)} :=\n  {self.render(type_def)}.")
        type_binding = _Binding(_constant(type_emitted), type_sig, len(generics))
        self.globals[name] = type_binding
        self.constants[type_emitted] = type_binding
        decl_reg_tuple = tuple(sorted(decl_regions))
        self.type_region_params[type_emitted] = decl_reg_tuple
        all_ctor_params = [p for c in constructors for p in self.nodes(c["parameters"])]
        self.type_region_variances[type_emitted] = self._compute_record_region_variances(decl_reg_tuple, all_ctor_params)
        self.union_ctor_borrows[type_emitted] = {
            self.name(c["name"]): tuple(
                (
                    self.name(p["name"]),
                    self._extract_type_region_qualifiers(self.node(p["type"])).modifier,
                    self._extract_type_region_qualifiers(self.node(p["type"])).region,
                )
                for p in self.nodes(c["parameters"])
            )
            for c in constructors
        }

        union_type_app = _apps(_constant(type_emitted), *generic_vars)
        union_ctors: list[_UnionCtor] = []
        for idx, (ctor_node, cname, field_names, field_vars, payload_type, is_dep, tail_sig_types, result_index) in enumerate(ctor_specs):
            self.site = ctor_node
            result_type = union_type_app
            ctor_payload_types = payload_types
            ctor_suffix_types = suffix_types
            if index_var is not None and result_index is not None:
                index_id = cast("int", index_var.value)
                constructed_fields: list[_Term] = []
                field_substitutions: list[tuple[int, _Term]] = []
                for field_name, field_var in zip(field_names, field_vars, strict=True):
                    field_id = cast("int", field_var.value)
                    field_type = self.types[field_id]
                    for previous, replacement in field_substitutions:
                        field_type = self.substitute(field_type, previous, replacement)
                    ctor_field = self.fresh(field_type)
                    self.parameter_names[cast("int", ctor_field.value)] = field_name
                    constructed_fields.append(ctor_field)
                    field_substitutions.append((field_id, ctor_field))
                constructed_index = result_index
                for field_id, replacement in field_substitutions:
                    constructed_index = self.substitute(constructed_index, field_id, replacement)
                result_type = self.substitute(result_type, index_id, constructed_index)
                ctor_payload_types = [self.substitute(typ, index_id, constructed_index) for typ in payload_types]
                ctor_suffix_types = [self.substitute(typ, index_id, constructed_index) for typ in suffix_types]
                ctor_vars = [*ctor_generics, *constructed_fields]
                if not field_vars:
                    unit_var = self.fresh(_UNIT)
                    self.nullary_parameters.add(cast("int", unit_var.value))
                    ctor_vars.append(unit_var)
                payload_val = _apps(_constant("Refl"), _NAT, constructed_index)
                for f_idx in reversed(range(len(constructed_fields))):
                    sig_ty = self.substitute(tail_sig_types[f_idx], index_id, constructed_index)
                    for field_id, replacement in field_substitutions[:f_idx]:
                        sig_ty = self.substitute(sig_ty, field_id, replacement)
                    payload_val = _term("existT", sig_ty.args[0], sig_ty.args[1], constructed_fields[f_idx], payload_val)
            elif not field_vars:
                unit_var = self.fresh(_UNIT)
                self.nullary_parameters.add(cast("int", unit_var.value))
                ctor_vars = [*generic_vars, unit_var]
                payload_val = _term("unit")
            elif len(field_vars) == 1:
                ctor_vars = [*generic_vars, field_vars[0]]
                f0_type = self.types[cast("int", field_vars[0].value)]
                payload_val = (
                    _term("pair", f0_type, _UNIT, field_vars[0], _term("unit"))
                    if len(constructors) == 1
                    else field_vars[0]
                )
            elif is_dep:
                ctor_vars = [*generic_vars, *field_vars]
                payload_val = field_vars[-1]
                for f_idx in range(len(field_vars) - 2, -1, -1):
                    fv = field_vars[f_idx]
                    sig_ty = tail_sig_types[f_idx]
                    payload_val = _term("existT", sig_ty.args[0], sig_ty.args[1], fv, payload_val)
            else:
                ctor_vars = [*generic_vars, *field_vars]
                payload_val = field_vars[-1]
                acc_type = self.types[cast("int", field_vars[-1].value)]
                for fv in reversed(field_vars[:-1]):
                    fv_type = self.types[cast("int", fv.value)]
                    payload_val = _term("pair", fv_type, acc_type, fv, payload_val)
                    acc_type = _term("prod", fv_type, acc_type)
            if len(constructors) == 1:
                ctor_body = payload_val
            else:
                ctor_body = (
                    _term("inl", ctor_payload_types[idx], ctor_suffix_types[idx + 1], payload_val)
                    if idx < len(constructors) - 1
                    else payload_val
                )
                for j in range(idx - 1, -1, -1):
                    ctor_body = _term("inr", ctor_payload_types[j], ctor_suffix_types[j + 1], ctor_body)
            ctor_sig = self.wrap("pi", ctor_vars, result_type)
            ctor_def = self.wrap("lam", ctor_vars, ctor_body)
            self.complete(ctor_sig)
            self.complete(ctor_def)
            ctor_emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}_{cname}"
            self.output.append(f"Definition {ctor_emitted} : {self.render(ctor_sig)} :=\n  {self.render(ctor_def)}.")
            ctor_binding = _Binding(_constant(ctor_emitted), ctor_sig, len(ctor_generics))
            self.globals[cname] = ctor_binding
            self.constants[ctor_emitted] = ctor_binding
            ctor_fields = tuple(
                _RecordField(fname, fvar, self.types[cast("int", fvar.value)], "",
                             pattern_use=self._pattern_field_use(parameter))
                for fname, fvar, parameter in zip(field_names, field_vars, self.nodes(ctor_node["parameters"]), strict=True)
            )
            union_ctors.append(
                _UnionCtor(
                    name=cname,
                    ctor_const=ctor_emitted,
                    ctor_binding=ctor_binding,
                    fields=ctor_fields,
                    payload_type=payload_type,
                    index=idx,
                    is_dependent=is_dep,
                    tail_sig_types=tail_sig_types,
                    result_index=result_index,
                )
            )

        # Recognize the standard library declaration once, before an import can rename it.
        propagation = None
        generic_count = len(generic_vars)
        case_shapes = {ctor.name: tuple(field.type for field in ctor.fields) for ctor in union_ctors}
        standard_cases = ((name == "Result" and generic_count == 2
             and case_shapes == {"Ok": (generic_vars[0],), "Err": (generic_vars[1],)})
            or (name == "Option" and generic_count == 1
                and case_shapes == {"Some": (generic_vars[0],), "None": ()}))
        if index_var is None and standard_cases and not any(cast("int", field.var.value) in self.owned_parameters
                                      for ctor in union_ctors for field in ctor.fields):
            success = next(ctor.index for ctor in union_ctors if ctor.name in {"Ok", "Some"})
            propagation = success, 1 - success
        union_info = _UnionInfo(
            name=name,
            type_const=type_emitted,
            generic_vars=tuple(generic_vars),
            constructors=tuple(union_ctors),
            suffix_types=tuple(suffix_types),
            propagation=propagation,
            index_var=index_var,
        )
        self.unions[name] = union_info
        if self.package_instance is not None:
            self.nominal_owners[type_emitted] = self.package_instance
        self.unions_by_type[type_emitted] = union_info
        for uc in union_ctors:
            self.union_ctors[uc.name] = (union_info, uc)
            self.unions_by_ctor[uc.ctor_const] = (union_info, uc)
            self.local_union_ctors.add(uc.ctor_const)

    def _has_unapplied_rec_var(self: _Elaborator, term: _Term, rec_var_id: int) -> bool:
        expected_arity = len(self.current_rec_generics) + len(self.current_rec_params) + len(self.current_rec_witnesses)
        if self.current_induction is not None:
            expected_arity += 1
        checked_work: dict[int, int] = {}

        def visit(node: _Term) -> bool:
            identity = id(node)
            if (previous_work := checked_work.get(identity)) is not None:
                # Charge every occurrence by the same work budget as a full walk.
                self.work = max(0, self.work - previous_work + 1)
                self.tick()
                return False
            start_work = self.work
            resolved = self.resolve(node)
            if resolved.kind == "var" and resolved.value == rec_var_id:
                return True
            children: Sequence[_Term] = resolved.args
            if resolved.kind == "app":
                head, children = self.spine(resolved)
                if head.kind == "var" and head.value == rec_var_id:
                    if len(children) < expected_arity:
                        return True
                elif visit(head):
                    return True
            for child in children:
                if visit(child):
                    return True
            checked_work[identity] = start_work - self.work
            return False

        return visit(term)

    def _import_bindings(
        self: _Elaborator, node: Node, namespace: str, public: set[str],
    ) -> dict[str, tuple[str, ...]]:
        if "items" not in node:
            return {name: (f"{namespace}.{name}",) for name in sorted(public)}
        bindings: dict[str, tuple[str, ...]] = {}
        local_names: set[str] = set()
        for item in self.nodes(node["items"]):
            name = self.name(item["name"])
            local = self.name(item["alias"]) if item["alias"] is not None else name
            if name not in public:
                raise self.fail("name", f"module '{namespace}' has no public declaration '{name}'", item)
            if name in bindings or local in local_names:
                raise self.fail("name", f"duplicate selection or local name '{local}' in import", item)
            bindings[name] = (local,)
            local_names.add(local)
        return bindings

    def _import_declaration(self: _Elaborator, node: Node) -> None:
        modifiers = node.get("modifiers", [])
        if modifiers:
            raise self.fail("unsupported", "import declarations do not accept modifiers", node)
        imp_name = self.name(node["name"])
        qualified_only = "alias" in node or "items" not in node
        if "alias" in node:
            namespace = self.name(node["alias"])
        elif "items" not in node:
            namespace = imp_name.rsplit(".", 1)[-1]
        else:
            namespace = imp_name
        if namespace in self.module_aliases or (qualified_only and (
            namespace in self.globals or namespace in self.interfaces or namespace in self.imported_modules
        )):
            raise self.fail("name", f"import namespace '{namespace}' conflicts with an existing binding", node)
        if qualified_only:
            self.module_aliases.add(namespace)
        if imp_name == self.module_name:
            raise self.fail("name", f"module '{imp_name}' cannot import itself", node)
        if imp_name in self.imported_modules:
            raise self.fail("name", f"duplicate import of module '{imp_name}'", node)
        if imp_name not in self.available_modules:
            raise self.fail("unsupported", f"import '{imp_name}' requires the full frontend", node)
        self.imported_modules.add(imp_name)
        mod = self.available_modules[imp_name]
        if self.package_instance is None:
            self.serial = max(self.serial, mod.serial)
        self.interfaces_by_identity.update(mod.interfaces_by_identity)
        self.nominal_owners.update(mod.nominal_owners)
        self.types.update(mod.types)
        self.parameter_names.update(mod.parameter_names)
        self.nullary_parameters.update(mod.nullary_parameters)
        self.constant_parameters.update(mod.constant_parameters)
        self.readonly_span_vars.update(mod.readonly_span_vars)
        self.ref_parameters.update(mod.ref_parameters)
        self.out_parameters.update(mod.out_parameters)
        self.owned_parameters.update(mod.owned_parameters)
        self.constants.update(mod.constants)
        self.sealed_bodies.update(mod.sealed_bodies)
        self.sealed_updates.update(mod.sealed_updates)
        self.imported_postconditions.update(mod.imported_postconditions)
        # Restoration is a guarantee on each opaque post-state, even when the
        # caller discards the result or the call has multiple writable loans.
        for owner, (_, updates) in mod.sealed_updates.items():
            restores = tuple(key for key in mod.constants if key.startswith(f"{owner}_restores_"))
            if restores:
                for index, update in updates.items():
                    head, _ = self.spine(update)
                    self.imported_postconditions[str(head.value)] = restores
                    self.imported_span_origins[str(head.value)] = index + mod.constants[owner].generics
        for name in mod.sealed_bodies:
            prefix = f"{name}_ensures_"
            contracts = tuple(key for key in mod.constants if key.startswith(prefix) and key[len(prefix):].isdecimal())
            if contracts:
                self.imported_postconditions[name] = contracts
                if name in mod.sealed_updates:
                    for update in mod.sealed_updates[name][1].values():
                        head, _ = self.spine(update)
                        key = str(head.value)
                        self.imported_postconditions[key] = (*self.imported_postconditions.get(key, ()), *contracts)
        self.definitions.update({key: value for key, value in mod.definitions.items() if key not in mod.sealed_bodies})
        self.specification_values.update(mod.specification_values)
        self.nonstatic_callables.update(mod.nonstatic_callables)
        self.records_by_type.update(mod.records_by_type)
        self.records_by_ctor.update(mod.records_by_ctor)
        self.record_projections.update(mod.record_projections)
        self.unions_by_type.update(mod.unions_by_type)
        self.unions_by_ctor.update(mod.unions_by_ctor)
        self.domains.update(mod.domains)
        self.custom_grade_domains.update(mod.custom_grade_domains)
        self.inductives_by_type.update(mod.inductives_by_type)
        self.inductives_by_ctor.update(mod.inductives_by_ctor)
        self.callable_preconditions.update(mod.callable_preconditions)
        self.fn_contracts.update(mod.fn_contracts)
        self.callable_ensures.update(mod.callable_ensures)
        self.callable_ref_updates.update({key: value for key, value in mod.callable_ref_updates.items()
                                          if key not in mod.sealed_bodies})
        self.callable_ref_updates.update(mod.sealed_updates)
        self.callable_where_constraints.update(mod.callable_where_constraints)
        self.callable_source_names.update(mod.callable_source_names)
        self.scalar_callables.update(mod.scalar_callables)
        self.callable_has_effects.update(mod.callable_has_effects)
        self.callable_effect_calls.update(mod.callable_effect_calls)
        self.callable_effect_writes.update(mod.callable_effect_writes)
        self.callable_effect_reads.update(mod.callable_effect_reads)
        self.callable_callback_effects.update(mod.callable_callback_effects)
        self.callable_effect_arities.update(mod.callable_effect_arities)
        self.methods_by_const.update(mod.methods_by_const)
        self._borrow_import_state(mod)
        self.untracked_effect_functions.update(mod.untracked_effect_functions)
        self.checked_resource_consumers.update(mod.checked_resource_consumers)
        self.verdict_relays.update(mod.verdict_relays)
        self.error_mappers.update(mod.error_mappers)
        self.fix_names.update(mod.fix_names)
        existing_out = set(self.output)
        if self.proof_unit is None:
            if mod.uses_pairs:
                self.uses_pairs = True
            if mod.search_folds or mod.imports_search:
                self.imports_search = True
            if mod.uses_word_span:
                self.uses_word_span = True
            if mod.uses_extent_bound or mod.word_proofs:
                self.uses_extent_bound = True
            if mod.uses_affine_bound:
                self.uses_affine_bound = True
            for line in mod.output:
                if line not in existing_out:
                    self.output.append(line)
                    existing_out.add(line)
        # The supplier's proofs can unfold its own definitions until this import boundary.
        for name in sorted(mod.sealed_bodies):
            directive = f"Opaque {name}."
            if directive not in existing_out:
                self.output.append(directive)
        siblings = self.package_instance is not None and self.package_instance == mod.package_instance
        if siblings:
            self.local_effect_invocations.update(mod.local_effect_invocations)
            self.local_callback_positions.update(mod.local_callback_positions)
        accessible = mod.public_symbols | mod.internal_symbols if siblings else mod.public_symbols
        inaccessible = mod.private_symbols if siblings else mod.private_symbols | mod.internal_symbols
        for priv_sym in inaccessible:
            self.inaccessible_private_symbols[f"{namespace}.{priv_sym}"] = imp_name
        for symbol, bindings in self._import_bindings(node, namespace, accessible).items():
            for visible_name in bindings:
                if (symbol in mod.union_ctors or symbol in mod.inductive_ctors) and not visible_name.rsplit(".", 1)[-1][:1].isupper():
                    raise self.fail("name", f"constructor import '{visible_name}' requires an uppercase initial", node)
                if (visible_name in self.globals or visible_name in self.records or visible_name in self.unions
                        or visible_name in self.union_ctors or visible_name in self.interfaces
                        or visible_name in self.effect_sets or visible_name in self.module_aliases):
                    raise self.fail("name", f"imported declaration '{visible_name}' from '{imp_name}' conflicts with an existing binding", node)
                self.inaccessible_private_symbols.pop(visible_name, None)
                if symbol in mod.globals:
                    self.globals[visible_name] = mod.globals[symbol]
                if symbol in mod.records:
                    self.records[visible_name] = mod.records[symbol]
                if symbol in mod.unions:
                    self.unions[visible_name] = mod.unions[symbol]
                if symbol in mod.union_ctors:
                    self.union_ctors[visible_name] = mod.union_ctors[symbol]
                if symbol in mod.inductives:
                    self.inductives[visible_name] = mod.inductives[symbol]
                if symbol in mod.inductive_ctors:
                    self.inductive_ctors[visible_name] = mod.inductive_ctors[symbol]
                if symbol in mod.interfaces:
                    self.interfaces[visible_name] = mod.interfaces[symbol]
                if symbol in mod.effect_sets:
                    self.effect_sets[visible_name] = mod.effect_sets[symbol]
        for iface_name, mod_inst_list in mod.impls.items():
            target_list = self.impls.setdefault(iface_name, [])
            for inst in mod_inst_list:
                if inst not in target_list:
                    for existing_inst in target_list:
                        if self._impl_instances_overlap(existing_inst, inst):
                            raise self.fail(
                                "type",
                                f"imported impl for interface '{iface_name}' from '{imp_name}' overlaps an existing impl",
                                node,
                            )
                    target_list.append(inst)

    def _interface_arguments(
        self: _Elaborator, iface: _InterfaceInfo, application: Node, environment: dict[str, _Binding], *,
        implicit_self: _Term | None = None,
    ) -> tuple[_Term, ...]:
        arguments = self.nodes(application["arguments"])
        if implicit_self is not None:
            expected = len(iface.generic_vars) - 1
            if len(arguments) != expected:
                raise self.fail(
                    "type",
                    f"interface '{self.name(application['name'])}' expects {expected} arguments, got {len(arguments)}",
                    application,
                )
            values: list[_Term] = [self.whnf(implicit_self)]
            for offset, argument in enumerate(arguments, start=1):
                domain = self._instantiate_generic_type(
                    iface.generic_vars[:offset], values, self.types[cast("int", iface.generic_vars[offset].value)],
                )
                values.append(self.whnf(self.argument(argument, domain, environment)))
            return tuple(values)
        if len(arguments) != len(iface.generic_vars):
            raise self.fail(
                "type",
                f"interface '{self.name(application['name'])}' expects {len(iface.generic_vars)} arguments, got {len(arguments)}",
                application,
            )
        values = []
        for index, argument in enumerate(arguments):
            domain = self._instantiate_generic_type(
                iface.generic_vars[:index], values, self.types[cast("int", iface.generic_vars[index].value)],
            )
            values.append(self.whnf(self.argument(argument, domain, environment)))
        return tuple(values)

    def _interface_constraints(
        self: _Elaborator,
        clauses: list[Node],
        generics: list[Node],
        environment: dict[str, _Binding],
    ) -> list[tuple[_InterfaceInfo, tuple[_Term, ...], Node]]:
        type_parameters = {
            self.name(generic["name"]) for generic in generics if generic["mode"] == "type"
        }
        seen: set[str] = set()
        constraints: list[tuple[_InterfaceInfo, tuple[_Term, ...], Node]] = []
        for clause in clauses:
            parameter = self.name(clause["parameter"])
            if parameter not in type_parameters:
                raise self.fail("type", f"where parameter '{parameter}' must be a declared type parameter", clause)
            if parameter in seen:
                raise self.fail("type", f"repeated where clause for type parameter '{parameter}'", clause)
            seen.add(parameter)
            for bound in self.nodes(clause["bounds"]):
                name = self.name(bound["name"])
                if name not in self.interfaces or name.split(".", 1)[0] in environment:
                    raise self.fail("name", f"unknown interface '{name}' in where clause", bound)
                iface = self.interfaces[name]
                args = self._interface_arguments(
                    iface, bound, environment, implicit_self=environment[parameter].term
                )
                constraints.append((iface, args, bound))
        return constraints

    def _bind_where_constraints(
        self: _Elaborator,
        where_iface_constraints: list[tuple[_InterfaceInfo, tuple[_Term, ...], Node]],
    ) -> tuple[list[_Term], list[tuple[str, tuple[_Term, ...]]]]:
        witness_vars: list[_Term] = []
        active_keys: list[tuple[str, tuple[_Term, ...]]] = []
        for iface, t_args, c_node in where_iface_constraints:
            key = (iface.name, t_args)
            if key in self.active_interface_witnesses:
                raise self.fail("type", f"duplicate interface constraint '{iface.name}' in where clause", c_node)
            active_keys.append(key)
            w_dict: dict[str, _Binding] = {}
            e_dict: dict[str, tuple[tuple[int, ...], tuple[_Term, ...]]] = {}
            if iface.methods:
                for mname, mspec in iface.methods.items():
                    inst_sig = mspec.signature
                    for gv, tv in zip(iface.generic_vars, t_args, strict=True):
                        inst_sig = self.substitute(inst_sig, cast("int", gv.value), tv)
                    w_var = self.fresh(inst_sig)
                    witness_vars.append(w_var)
                    w_dict[mname] = _Binding(w_var, inst_sig, mspec.method_generics)
                    if mspec.preconditions:
                        inst_preconds: list[tuple[tuple[int, ...], _Term]] = []
                        for p_ids, req_t in mspec.preconditions:
                            sub_req = req_t
                            for gv, tv in zip(iface.generic_vars, t_args, strict=True):
                                sub_req = self.substitute(sub_req, cast("int", gv.value), tv)
                            rem_ids = tuple(
                                pid for pid in p_ids if all(pid != cast("int", gv.value) for gv in iface.generic_vars)
                            )
                            inst_preconds.append((rem_ids, sub_req))
                        self.var_preconditions[cast("int", w_var.value)] = inst_preconds
                    if mspec.ensures_props:
                        inst_ens: list[_Term] = []
                        for ep in mspec.ensures_props:
                            sub_ep = ep
                            for gv, tv in zip(iface.generic_vars, t_args, strict=True):
                                sub_ep = self.substitute(sub_ep, cast("int", gv.value), tv)
                            sub_ep = self.substitute(sub_ep, cast("int", mspec.self_var.value), w_var)
                            inst_ens.append(sub_ep)
                        rem_m_ids = tuple(
                            cast("int", v.value) for v in [*mspec.generic_vars, *mspec.param_vars]
                        )
                        e_dict[mname] = (rem_m_ids, tuple(inst_ens))
            else:
                w_var = self.fresh(_UNIT)
                witness_vars.append(w_var)
            self.active_interface_witnesses[key] = w_dict
            if e_dict:
                self.active_interface_ensures[key] = e_dict
        return witness_vars, active_keys

    def _interface_declaration(self: _Elaborator, node: Node, first_meta: int) -> None:
        modifiers = node["modifiers"]
        allowed_modifiers = {"public", "private", "internal"}
        if (
            not isinstance(modifiers, list)
            or any(not isinstance(value, str) or value not in allowed_modifiers for value in modifiers)
            or len(modifiers) != len(set(modifiers))
        ):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers", node)
        if node["contracts"]:
            raise self.fail("unsupported", "interface-level contracts require the full frontend", node)
        name = self.name(node["name"])
        self._evict_builtin_if_shadowed(name)
        if (
            name in self.globals
            or name in self.records
            or name in self.unions
            or name in self.union_ctors
            or name in self.interfaces
            or name in self.effect_sets
            or name in {"Type", "_", "this"}
            or "." in name
        ):
            raise self.fail("name", f"duplicate or reserved declaration '{name}'", node)
        self._record_visibility(name, modifiers, node)
        generics = self.nodes(node["generics"])
        member_nodes = self.nodes(node["declarations"])
        if not member_nodes:
            raise self.fail("type", f"interface '{name}' requires at least one member or law declaration", node)
        for g in generics:
            if self.name(g["name"]) == "This":
                raise self.fail("name", "interface parameter 'This' is implicit and cannot be redeclared", g)
        this_var = self.fresh(_SORT)
        explicit_vars, generic_env = self.telescope(generics, [], {"This": _Binding(this_var, _SORT)}, unit=False)
        generic_vars = [this_var, *explicit_vars]
        methods: dict[str, _InterfaceMethodSpec] = {}
        laws: dict[str, _InterfaceLawSpec] = {}
        identity = f"{self.module_name}.{name}" if self.emission_prefix != "holdfast" else name
        if self.package_instance is not None:
            self.nominal_owners[identity] = self.package_instance
        active_key = (identity, tuple(generic_vars))
        self.active_interface_witnesses[active_key] = {}
        self.active_interface_ensures[active_key] = {}
        self.interfaces_by_identity[identity] = self.interfaces[name] = _InterfaceInfo(
            name=identity,
            generic_vars=tuple(generic_vars),
            methods={},
            laws={},
        )
        try:
            for mnode in member_nodes:
                self.site = mnode
                self.mutable_locals.clear()
                self.local_borrows.clear()
                self.indexed_local_borrows.clear()
                self.indexed_borrow_peers.clear()
                self.indexed_borrow_serial = 0
                self.readonly_in_params.clear()
                self.out_param_names.clear()
                self.uninitialized_out_params.clear()
                mkind = mnode["kind"]
                if mkind == "associated_type":
                    self._declare_interface_assoc_type(name, identity, mnode, generic_env)
                    continue
                if mkind not in {"function", "definition", "lemma", "theorem"}:
                    raise self.fail("unsupported", f"interface member '{mkind}' is not supported", mnode)
                m_modifiers = mnode["modifiers"]
                m_allowed = {"public", "private", "internal"} | (
                    {"const"} if mkind in {"function", "definition"} else set()
                )
                if (
                    not isinstance(m_modifiers, list)
                    or any(not isinstance(v, str) or v not in m_allowed for v in m_modifiers)
                    or len(m_modifiers) != len(set(m_modifiers))
                ):
                    raise self.fail("unsupported", "unsupported or repeated declaration modifiers", mnode)
                mname = self.name(mnode["name"])
                if (
                    mname in methods
                    or mname in laws
                    or mname == name
                    or mname in {"Type", "_", "this"}
                    or "." in mname
                ):
                    raise self.fail("name", f"duplicate or reserved interface member '{mname}'", mnode)
                if self.navigation is not None:
                    self.navigation.methods[identity, mname] = self.navigation.declare(self.module_name, mnode["name"], "method")
                m_generics = self.nodes(mnode["generics"])
                m_params = self.nodes(mnode["parameters"])
                if mkind in {"function", "definition"}:
                    raw_body = mnode["value"] if mkind == "definition" else mnode["body"]
                    if raw_body is not None:
                        raise self.fail(
                            "type",
                            f"interface member '{mname}' must be an abstract signature without a body",
                            mnode,
                        )
                    self.no_roles(mnode, "cancel")
                    m_reqs: list[Node] = []
                    m_enss: list[Node] = []
                    for cnode in self.nodes(mnode["contracts"]):
                        self.node(cnode, "contract")
                        crole = cnode["role"]
                        if crole == "requires":
                            m_reqs.append(cnode)
                        elif crole == "ensures":
                            m_enss.append(cnode)
                        else:
                            raise self.fail(
                                "unsupported",
                                f"interface member contract '{crole}' is not supported",
                                cnode,
                            )
                    m_vars, m_env = self.telescope(m_generics, m_params, generic_env, unit=True)
                    non_region_m_generics = [g for g in m_generics if g.get("mode") != "region"]
                    m_gen_vars = m_vars[: len(non_region_m_generics)]
                    m_param_vars = m_vars[len(non_region_m_generics) :]
                    m_param_labels = [
                        self.name(p["name"]) if p["name"] is not None else None for p in m_params
                    ]
                    m_param_mods = [self._parameter_mode(cast("int", v.value)) for v in m_param_vars[:len(m_params)]]
                    prev_sig_k = self.in_callable_signature_kind
                    self.in_callable_signature_kind = "function" if mkind == "function" else "definition"
                    try:
                        m_res_type = self.type(self.node(mnode["result"]), m_env)
                    finally:
                        self.in_callable_signature_kind = prev_sig_k
                    m_sig = self.wrap("pi", m_vars, m_res_type)
                    m_self_var = self.fresh(m_sig)
                    all_m_param_ids = tuple(cast("int", v.value) for v in [*generic_vars, *m_vars])
                    m_preconds: list[tuple[tuple[int, ...], _Term]] = []
                    m_req_bools: list[_Term] = []
                    for rc in m_reqs:
                        rv_node = self.node(rc["value"])
                        rb = self.expression(rv_node, m_env)
                        if self.whnf(rb.type) != _BOOL:
                            raise self.fail(
                                "type", "interface method requires clause must be a boolean expression", rc
                            )
                        m_preconds.append((all_m_param_ids, rb.term))
                        m_req_bools.append(rb.term)
                    if m_preconds:
                        rem_ids = tuple(cast("int", v.value) for v in m_vars)
                        self.var_preconditions[cast("int", m_self_var.value)] = [
                            (rem_ids, rt) for _, rt in m_preconds
                        ]
                    m_ens_terms: list[_Term] = []
                    if m_enss:
                        post_m_env = dict(m_env)
                        for out_pname in self.out_param_names:
                            self.uninitialized_out_params.discard(out_pname)
                        call_m_term = _apps(m_self_var, *m_vars)
                        post_m_env["result"] = _Binding(call_m_term, m_res_type)
                        saved_f = list(self.active_facts)
                        self.active_facts.extend(m_req_bools)
                        try:
                            for ec in m_enss:
                                ev_node = self.node(ec["value"])
                                eb = self.expression(ev_node, post_m_env)
                                if self.whnf(eb.type) != _BOOL:
                                    raise self.fail(
                                        "type",
                                        "interface method ensures clause must be a boolean expression",
                                        ec,
                                    )
                                m_ens_terms.append(eb.term)
                        finally:
                            self.active_facts = saved_f
                    mspec = _InterfaceMethodSpec(
                        name=mname,
                        method_generics=len(m_generics),
                        generic_vars=tuple(m_gen_vars),
                        param_vars=tuple(m_param_vars),
                        param_labels=tuple(m_param_labels),
                        param_modifiers=tuple(m_param_mods),
                        returns_receiver_loan=loans._returns_borrow_from(
                            mnode["result"], self.name(m_params[0]["name"]) if m_params and m_params[0]["name"] is not None else None
                        ),
                        return_type=m_res_type,
                        signature=m_sig,
                        self_var=m_self_var,
                        nullary=not bool(m_params),
                        preconditions=tuple(m_preconds),
                        ensures_props=tuple(m_ens_terms),
                    )
                    methods[mname] = mspec
                    self.active_interface_witnesses[active_key][mname] = _Binding(
                        m_self_var, m_sig, len(non_region_m_generics)
                    )
                    if m_ens_terms:
                        rem_ids = tuple(cast("int", v.value) for v in m_vars)
                        self.active_interface_ensures[active_key][mname] = (rem_ids, tuple(m_ens_terms))
                else:
                    if mnode["body"] is not None:
                        raise self.fail(
                            "type",
                            f"interface law '{mname}' must be an abstract signature without a proof body",
                            mnode,
                        )
                    if m_generics:
                        raise self.fail(
                            "unsupported", "generic interface laws require the full frontend", mnode
                        )
                    l_reqs: list[Node] = []
                    l_enss: list[Node] = []
                    for cnode in self.nodes(mnode["contracts"]):
                        self.node(cnode, "contract")
                        crole = cnode["role"]
                        if crole == "requires":
                            l_reqs.append(cnode)
                        elif crole == "ensures":
                            l_enss.append(cnode)
                        else:
                            raise self.fail(
                                "unsupported",
                                f"interface law contract '{crole}' is not supported",
                                cnode,
                            )
                    if not l_enss:
                        raise self.fail("protocol", "interface law requires at least one ensures clause", mnode)
                    l_vars, l_env = self.telescope([], m_params, generic_env, unit=True)
                    if self.out_param_names:
                        raise self.fail(
                            "type", "interface law parameters cannot use 'out' modifier", mnode
                        )
                    l_req_props: list[_Term] = []
                    l_req_bools: list[_Term] = []
                    for rc in l_reqs:
                        rp = self.asserted_proposition(self.node(rc["value"]), l_env)
                        l_req_props.append(rp)
                        ext = self._extract_equality(rp)
                        if (
                            ext is not None
                            and self.whnf(ext[0]) == _BOOL
                            and self.whnf(ext[2]) == _term("bool", value=1)
                        ):
                            l_req_bools.append(ext[1])
                    l_ens_props: list[_Term] = []
                    saved_f = list(self.active_facts)
                    self.active_facts.extend(l_req_bools)
                    try:
                        for ec in l_enss:
                            ep = self.proposition(self.node(ec["value"]), l_env)
                            l_ens_props.append(ep)
                    finally:
                        self.active_facts = saved_f
                    laws[mname] = _InterfaceLawSpec(
                        name=mname,
                        kind=cast("str", mkind),
                        param_vars=tuple(l_vars),
                        req_props=tuple(l_req_props),
                        ensures_props=tuple(l_ens_props),
                    )
                self.interfaces_by_identity[identity] = self.interfaces[name] = _InterfaceInfo(
                    name=identity,
                    generic_vars=tuple(generic_vars),
                    methods=dict(methods),
                    laws=dict(laws),
                )
        finally:
            self.active_interface_witnesses.pop(active_key, None)
            self.active_interface_ensures.pop(active_key, None)
            self.active_assoc_types.clear()
            self.mutable_locals.clear()
            self.local_borrows.clear()
            self.indexed_local_borrows.clear()
            self.indexed_borrow_peers.clear()
            self.indexed_borrow_serial = 0
            self.readonly_in_params.clear()
            self.out_param_names.clear()
            self.uninitialized_out_params.clear()
        for index in range(first_meta, len(self.metas)):
            self.complete(_term("meta", value=index))
            self.complete(self.metas[index].type)

    def _check_no_computed_impl_type(self: _Elaborator, node: Node) -> None:
        kind = node["kind"]
        if kind in {"computed_type", "function_type", "modified_type"}:
            raise self.fail(
                "type",
                f"impl target type head cannot contain '{kind}'",
                node,
            )
        if kind in {"group_type", "type_argument"}:
            self._check_no_computed_impl_type(self.node(node["type"]))
        elif kind == "tuple_type":
            for child in self.nodes(node["types"]):
                self._check_no_computed_impl_type(child)
        elif kind == "type":
            for arg in self.nodes(node["arguments"]):
                if arg["kind"] in {"type_argument", "type", "group_type", "tuple_type", "computed_type", "function_type", "modified_type"}:
                    self._check_no_computed_impl_type(arg)

    def _impl_instances_overlap(
        self: _Elaborator, first: _ImplInstance, second: _ImplInstance
    ) -> bool:
        if len(first.target_types) != len(second.target_types):
            return False
        with self.speculative_metas():
            first_metas: list[_Term] = []
            for gv in first.generic_vars:
                dom = self.types[cast("int", gv.value)]
                for prev_gv, prev_m in zip(first.generic_vars[: len(first_metas)], first_metas, strict=True):
                    dom = self.substitute(dom, cast("int", prev_gv.value), prev_m)
                first_metas.append(self.meta(dom, {}))
            second_metas: list[_Term] = []
            for gv in second.generic_vars:
                dom = self.types[cast("int", gv.value)]
                for prev_gv, prev_m in zip(second.generic_vars[: len(second_metas)], second_metas, strict=True):
                    dom = self.substitute(dom, cast("int", prev_gv.value), prev_m)
                second_metas.append(self.meta(dom, {}))
            inst_first: list[_Term] = []
            for t in first.target_types:
                sub_t = t
                for gv, gm in zip(first.generic_vars, first_metas, strict=True):
                    sub_t = self.substitute(sub_t, cast("int", gv.value), gm)
                inst_first.append(sub_t)
            inst_second: list[_Term] = []
            for t in second.target_types:
                sub_t = t
                for gv, gm in zip(second.generic_vars, second_metas, strict=True):
                    sub_t = self.substitute(sub_t, cast("int", gv.value), gm)
                inst_second.append(sub_t)
            return all(
                self._try_unify(t1, t2) for t1, t2 in zip(inst_first, inst_second, strict=True)
            )

    def _impl_declaration(self: _Elaborator, node: Node, _first_meta: int) -> None:
        modifiers = node["modifiers"]
        allowed_modifiers = {"public", "private", "internal"}
        if (
            not isinstance(modifiers, list)
            or any(not isinstance(value, str) or value not in allowed_modifiers for value in modifiers)
            or len(modifiers) != len(set(modifiers))
        ):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers", node)
        generics = self.nodes(node["generics"])
        impl_generic_vars, impl_env = self.telescope(generics, [], {}, unit=False)
        target_node = self.node(node["target"])
        self._check_no_computed_impl_type(target_node)
        self_type = self.whnf(self.type(target_node, impl_env, require_sort=False))
        impl_type_node = self.node(node["interface"])
        if impl_type_node["kind"] != "type":
            raise self.fail("type", "impl interface clause must name an interface application", impl_type_node)
        iface_name = self.name(impl_type_node["name"])
        if iface_name not in self.interfaces:
            raise self.fail("name", f"unknown interface '{iface_name}' in impl declaration", impl_type_node)
        iface = self.interfaces[iface_name]
        for arg_node in self.nodes(impl_type_node["arguments"]):
            self._check_no_computed_impl_type(arg_node)
        target_types = self._interface_arguments(iface, impl_type_node, impl_env, implicit_self=self_type)
        impl_member_env = impl_env if "This" in impl_env else {**impl_env, "This": _Binding(self_type, _SORT)}
        if all(self.resolve(t) in impl_generic_vars for t in target_types):
            raise self.fail(
                "type",
                f"blanket impl for '{iface_name}' over bare type parameters is not permitted",
                impl_type_node,
            )
        if self.package_instance is not None and self.nominal_owners.get(iface.name) != self.package_instance:
            heads = [self.spine(term)[0] for term in target_types]
            if not any(head.kind == "const" and self.nominal_owners.get(str(head.value)) == self.package_instance for head in heads):
                raise self.fail("type", f"package must own interface '{iface_name}' or an outer nominal implementing type", impl_type_node)
        used_gen_ids = set().union(*(self.free(t) for t in target_types))
        for gv in impl_generic_vars:
            if cast("int", gv.value) not in used_gen_ids:
                raise self.fail(
                    "type",
                    "impl generic parameter must be determined by the implemented interface arguments",
                    node,
                )
        constraint_clauses = self.nodes(node["contracts"])
        for clause in constraint_clauses:
            if clause["kind"] != "type_constraint":
                raise self.fail("unsupported", "impl declarations only support interface constraints", clause)
        where_iface_constraints = self._interface_constraints(constraint_clauses, generics, impl_env)
        candidate_inst = _ImplInstance(
            generic_vars=tuple(impl_generic_vars),
            target_types=tuple(target_types),
            where_constraints=tuple((wi.name, wt) for wi, wt, _ in where_iface_constraints),
            methods={},
        )
        for existing_inst in self.impls.get(iface.name, []):
            if self._impl_instances_overlap(existing_inst, candidate_inst):
                raise self.fail(
                    "type",
                    f"overlapping or duplicate impl for interface '{iface_name}'",
                    node,
                )
        member_nodes = self.nodes(node["declarations"])
        impl_assoc_nodes: dict[str, Node] = {}
        impl_methods_by_name: dict[str, Node] = {}
        impl_laws_by_name: dict[str, Node] = {}
        for mnode in member_nodes:
            self.site = mnode
            mkind = mnode["kind"]
            if mkind == "associated_type":
                aname = self.name(mnode["name"])
                if aname in impl_assoc_nodes:
                    raise self.fail("name", f"duplicate associated type '{aname}' in impl of '{iface_name}'", mnode)
                impl_assoc_nodes[aname] = mnode
                continue
            if mkind not in {"function", "definition", "lemma", "theorem"}:
                raise self.fail("unsupported", f"impl member '{mkind}' is not supported", mnode)
            mname = self.name(mnode["name"])
            if mname in impl_methods_by_name or mname in impl_laws_by_name:
                raise self.fail("name", f"duplicate member '{mname}' in impl of '{iface_name}'", mnode)
            if mkind in {"function", "definition"}:
                if mname not in iface.methods:
                    raise self.fail(
                        "name",
                        f"method '{mname}' is not declared by interface '{iface_name}'",
                        mnode,
                    )
                impl_methods_by_name[mname] = mnode
            else:
                if mname not in iface.laws:
                    raise self.fail(
                        "name",
                        f"law '{mname}' is not declared by interface '{iface_name}'",
                        mnode,
                    )
                impl_laws_by_name[mname] = mnode
        for req_mname in iface.methods:
            if req_mname not in impl_methods_by_name:
                raise self.fail(
                    "type",
                    f"impl of '{iface_name}' is missing required method '{req_mname}'",
                    node,
                )
        for req_lname in iface.laws:
            if req_lname not in impl_laws_by_name:
                raise self.fail(
                    "type",
                    f"impl of '{iface_name}' is missing required law '{req_lname}'",
                    node,
                )
        impl_witness_vars, active_where_keys = self._bind_where_constraints(where_iface_constraints)
        self_active_key = (iface.name, tuple(target_types))
        self.active_interface_witnesses[self_active_key] = {}
        self.active_interface_ensures[self_active_key] = {}
        emitted_methods: dict[str, _Binding] = {}
        applied_self_methods: dict[str, _Term] = {}
        try:
            resolved_assoc = self._check_impl_assoc_types(
                iface_name, iface.name, impl_assoc_nodes, impl_env, tuple(target_types), node
            )
            if resolved_assoc:
                self.impl_assoc_types[(iface.name, tuple(target_types))] = resolved_assoc
            for mname, mspec in iface.methods.items():
                self._reset_borrow_callable_state()
                mnode = impl_methods_by_name[mname]
                self.site = mnode
                self.reset_budget()
                m_first_meta = len(self.metas)
                self.mutable_locals.clear()
                self.local_borrows.clear()
                self.indexed_local_borrows.clear()
                self.indexed_borrow_peers.clear()
                self.indexed_borrow_serial = 0
                self.readonly_in_params.clear()
                self.out_param_names.clear()
                self.uninitialized_out_params.clear()
                self.entry_env = {}
                self.final_ref_bindings = {}
                self.final_return_facts = []
                self.frozen_collections.clear()
                self.lifted_invariants.clear()
                self.active_lift_scopes = 0
                self.in_loop_depth = 0
                mkind = mnode["kind"]
                raw_body = mnode["value"] if mkind == "definition" else mnode["body"]
                if raw_body is None:
                    raise self.fail(
                        "type",
                        f"impl method '{mname}' requires a concrete body",
                        mnode,
                    )
                m_generics = self.nodes(mnode["generics"])
                if len(m_generics) != mspec.method_generics:
                    raise self.fail(
                        "type",
                        f"impl method '{mname}' generic arity does not match interface '{iface_name}'",
                        mnode,
                    )
                m_params = self.nodes(mnode["parameters"])
                expected_p_count = 0 if mspec.nullary else len(mspec.param_vars)
                if len(m_params) != expected_p_count:
                    raise self.fail(
                        "type",
                        f"impl method '{mname}' parameter count does not match interface '{iface_name}'",
                        mnode,
                    )
                for p_idx, p_node in enumerate(m_params):
                    pt = self.node(p_node["type"])
                    p_mod = self._extract_type_region_qualifiers(pt).modifier
                    if p_mod != mspec.param_modifiers[p_idx]:
                        raise self.fail(
                            "type",
                            f"parameter modifier of '{mname}' in impl does not match interface '{iface_name}'",
                            p_node,
                        )
                    p_const = bool(p_node.get("const", False))
                    expected_const = (
                        cast("int", mspec.param_vars[p_idx].value) in self.constant_parameters
                    )
                    if p_const != expected_const:
                        raise self.fail(
                            "type",
                            f"constant-parameter requirement of '{mname}' in impl does not match interface '{iface_name}'",
                            p_node,
                        )
                m_vars, m_env = self.telescope(m_generics, m_params, impl_member_env, unit=True)
                ref_param_names = self.mutable_locals | self.shared_ref_locals
                self.entry_env = dict(m_env)
                self.final_ref_bindings = dict(m_env)
                spec_m_vars = [*mspec.generic_vars, *mspec.param_vars]
                for idx_v, (mv, spec_mv) in enumerate(zip(m_vars, spec_m_vars, strict=True)):
                    expected_dom = self.types[cast("int", spec_mv.value)]
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        expected_dom = self.substitute(expected_dom, cast("int", gv.value), tv)
                    for prev_smv, prev_mv in zip(spec_m_vars[:idx_v], m_vars[:idx_v], strict=True):
                        expected_dom = self.substitute(expected_dom, cast("int", prev_smv.value), prev_mv)
                    for aspec, arhs in self.active_assoc_types.values():
                        if aspec.abstract_var.kind == "var":
                            expected_dom = self.substitute(expected_dom, cast("int", aspec.abstract_var.value), arhs)
                    self.site = mnode
                    self.unify(self.types[cast("int", mv.value)], expected_dom)
                expected_ret = mspec.return_type
                for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                    expected_ret = self.substitute(expected_ret, cast("int", gv.value), tv)
                for spec_mv, mv in zip(spec_m_vars, m_vars, strict=True):
                    expected_ret = self.substitute(expected_ret, cast("int", spec_mv.value), mv)
                for aspec, arhs in self.active_assoc_types.values():
                    if aspec.abstract_var.kind == "var":
                        expected_ret = self.substitute(expected_ret, cast("int", aspec.abstract_var.value), arhs)
                m_res_node = self.node(mnode["result"])
                non_region_impl_m_generics = [g for g in m_generics if g.get("mode") != "region"]
                self._prepare_callable_prophecy_context(
                    m_params, m_vars[len(non_region_impl_m_generics):], m_res_node
                )
                prev_sig_k = self.in_callable_signature_kind
                self.in_callable_signature_kind = "function" if mkind == "function" else "definition"
                self._prophecy_return_depth += 1
                try:
                    m_res_type = self.type(m_res_node, m_env)
                finally:
                    self._prophecy_return_depth -= 1
                    self.in_callable_signature_kind = prev_sig_k
                self.site = m_res_node
                self.unify(m_res_type, expected_ret)

                inst_req_bools: list[_Term] = []
                for _, req_t in mspec.preconditions:
                    sub_req = req_t
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        sub_req = self.substitute(sub_req, cast("int", gv.value), tv)
                    for spec_mv, mv in zip(spec_m_vars, m_vars, strict=True):
                        sub_req = self.substitute(sub_req, cast("int", spec_mv.value), mv)
                    inst_req_bools.append(sub_req)

                m_ens_clauses: list[Node] = []
                m_checked_reqs: list[tuple[Node, _Term]] = []
                for cnode in self.nodes(mnode["contracts"]):
                    self.node(cnode, "contract")
                    crole = cnode["role"]
                    if crole == "requires":
                        rv_b = self.expression(self.node(cnode["value"]), m_env)
                        if self.whnf(rv_b.type) != _BOOL:
                            raise self.fail(
                                "type",
                                "impl method requires clause must be a boolean expression",
                                cnode,
                            )
                        saved_rf = list(self.active_facts)
                        self.active_facts.extend(inst_req_bools)
                        try:
                            if not self._prove_bool_precondition(rv_b.term, m_env):
                                raise self.fail(
                                    "type",
                                    f"impl method '{mname}' cannot strengthen preconditions beyond interface '{iface_name}'",
                                    cnode,
                                )
                        finally:
                            self.active_facts = saved_rf
                        m_checked_reqs.append((cnode, rv_b.term))
                    elif crole == "ensures":
                        m_ens_clauses.append(cnode)
                    else:
                        raise self.fail(
                            "unsupported",
                            f"impl method contract '{crole}' is not supported",
                            cnode,
                        )

                self._lint_contracts("requires", m_checked_reqs, inherited=tuple(inst_req_bools))
                body_node = self.node(raw_body)
                if mkind == "definition":
                    body_node = definition_expression(body_node)
                prev_ret = self.current_return_type
                self.current_return_type = m_res_type
                prev_executable = self.in_executable_function
                self.in_executable_function = mkind == "function"
                param_vars = m_vars[len(non_region_impl_m_generics):]
                effect_calls: set[_Term] = set()
                invocations: set[_EffectInvocation] = set()
                self.body_effect_invocations = invocations
                self.inferred_effect_calls = effect_calls
                self.inferred_effect_parameters = {cast("int", var.value) for var in param_vars}
                self.definition_effects_closed = True
                self.summarizing_implementation = True
                self.unread_loan_sites.clear()
                self.unread_loan_applications.clear()
                self.runtime_reads.clear()
                self.runtime_writes.clear()
                self.result_bindings.clear()
                saved_body_f = list(self.active_facts)
                self.active_facts.extend([*inst_req_bools, *self._fact_bool_terms((), m_env)])
                try:
                    m_body = self.check(body_node, m_res_type, m_env)
                    reads, writes = self._memory_footprint(m_params, ref_param_names, body_node, m_body)
                    if self.uninitialized_out_params:
                        uninit_name = min(self.uninitialized_out_params)
                        raise self.fail(
                            "type",
                            f"out parameter '{uninit_name}' is not initialized on all exit paths",
                            body_node,
                        )
                    for pname in ref_param_names:
                        if pname in self.final_ref_bindings:
                            fin_b = self.final_ref_bindings[pname]
                            fin_head, fin_targs = self.spine(self.whnf(fin_b.type))
                            if (
                                fin_head.kind == "const"
                                and isinstance(fin_head.value, str)
                                and fin_head.value in self.records_by_type
                            ):
                                rinfo = self.records_by_type[fin_head.value]
                                self._check_record_invariants(
                                    rinfo, fin_targs, fin_b.term, self.final_ref_bindings, body_node
                                )
                    self._check_callable_loans(mnode)
                finally:
                    self.summarizing_implementation = False
                    self.inferred_effect_calls = None
                    self.inferred_effect_parameters = None
                    self.body_effect_invocations = None
                    self.active_facts = saved_body_f
                    self.current_return_type = prev_ret
                    self.in_executable_function = prev_executable

                full_m_vars = [*impl_generic_vars, *impl_witness_vars, *m_vars]
                m_sig = self.wrap("pi", full_m_vars, m_res_type)
                m_def = self.wrap("lam", full_m_vars, m_body)
                self.site = mnode
                self.complete(m_sig)
                self.complete(m_def)
                for index in range(m_first_meta, len(self.metas)):
                    self.complete(_term("meta", value=index))
                    self.complete(self.metas[index].type)
                m_emitted = f"{self.emission_prefix}_d{len(self.output)}_impl_{iface_name.replace('.', '_')}_{mname}"
                self._classify_phase(m_emitted, body_node, executable=True)
                if mkind == "function":
                    self.checked_resource_consumers.add(m_emitted)
                self.output.append(
                    f"Definition {m_emitted} : {self.render(m_sig)} :=\n  {self.render(m_def)}."
                )
                m_binding = _Binding(
                    _constant(m_emitted), m_sig, len(impl_generic_vars) + len(m_generics)
                )
                self.constants[m_emitted] = m_binding
                self.definitions[m_emitted] = m_def
                self.callable_source_names[m_emitted] = f"{iface_name}.{mname}"
                self._publish_implementation_effects(m_emitted, m_params, param_vars, m_env, effect_calls, invocations, reads, writes)
                if mkind == "function":
                    self.sealed_bodies.add(m_emitted)
                emitted_methods[mname] = m_binding
                if self.navigation is not None:
                    self.navigation.declare(self.module_name, mnode["name"], "implementation", binding=m_emitted,
                                            emitted=m_emitted, implements=self.navigation.methods[iface.name, mname])

                if ref_param_names:
                    all_m_ids = tuple(cast("int", v.value) for v in full_m_vars)
                    idx_to_t: dict[int, _Term] = {}
                    for p_idx, p_node in enumerate(m_params):
                        if p_node["name"] is not None:
                            pname = self.name(p_node["name"])
                            if pname in ref_param_names and pname in self.final_ref_bindings:
                                ft = self.final_ref_bindings[pname].term
                                if self.free(ft) <= set(all_m_ids):
                                    idx_to_t[p_idx] = ft
                    if idx_to_t:
                        self.callable_ref_updates[m_emitted] = (all_m_ids, idx_to_t)

                applied_m_term = _apps(_constant(m_emitted), *impl_generic_vars, *impl_witness_vars)
                applied_m_sig = self.wrap("pi", m_vars, m_res_type)
                applied_self_methods[mname] = applied_m_term
                self.active_interface_witnesses[self_active_key][mname] = _Binding(
                    applied_m_term, applied_m_sig, len(m_generics)
                )
                if mspec.ensures_props:
                    inst_self_ens: list[_Term] = []
                    for ep in mspec.ensures_props:
                        sub_ep = ep
                        for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                            sub_ep = self.substitute(sub_ep, cast("int", gv.value), tv)
                        sub_ep = self.substitute(
                            sub_ep, cast("int", mspec.self_var.value), applied_m_term
                        )
                        inst_self_ens.append(sub_ep)
                    rem_self_ids = tuple(
                        cast("int", v.value) for v in [*mspec.generic_vars, *mspec.param_vars]
                    )
                    self.active_interface_ensures[self_active_key][mname] = (
                        rem_self_ids,
                        tuple(inst_self_ens),
                    )

                if mspec.ensures_props or m_ens_clauses:
                    post_env = dict(m_env)
                    for pname in ref_param_names:
                        if pname in self.final_ref_bindings:
                            post_env[pname] = self.final_ref_bindings[pname]
                    call_term = _apps(_constant(m_emitted), *full_m_vars)
                    post_env["result"] = _Binding(call_term, m_res_type)
                    saved_pf = list(self.active_facts)
                    self.active_facts.extend(
                        [
                            *inst_req_bools,
                            *self.final_return_facts,
                            *self._fact_bool_terms((), self.entry_env),
                            *self._fact_bool_terms((), post_env),
                        ]
                    )
                    self.post_env = dict(post_env)
                    try:
                        inherited_ensures: list[_Term] = []
                        for spec_ep in mspec.ensures_props:
                            sub_ep = spec_ep
                            for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                                sub_ep = self.substitute(sub_ep, cast("int", gv.value), tv)
                            for spec_mv, mv in zip(spec_m_vars, m_vars, strict=True):
                                sub_ep = self.substitute(sub_ep, cast("int", spec_mv.value), mv)
                            sub_ep = self.substitute(
                                sub_ep, cast("int", mspec.self_var.value), applied_m_term
                            )
                            if not self._prove_bool_precondition(sub_ep, post_env):
                                raise self.fail(
                                    "type",
                                    f"impl method '{mname}' does not satisfy ensures clause of interface '{iface_name}'",
                                    mnode,
                                )
                            inherited_ensures.append(sub_ep)
                        authored_ensures: list[tuple[Node, _Term]] = []
                        for ec in m_ens_clauses:
                            ev_b = self.expression(self.node(ec["value"]), post_env)
                            if self.whnf(ev_b.type) != _BOOL or not self._prove_bool_precondition(
                                ev_b.term, post_env
                            ):
                                raise self.fail(
                                    "type",
                                    f"impl method '{mname}' does not satisfy its ensures clause",
                                    ec,
                                )
                            authored_ensures.append((ec, ev_b.term))
                        self._lint_contracts("ensures", authored_ensures, inherited=tuple(inherited_ensures))
                    finally:
                        self.post_env = {}
                        self.active_facts = saved_pf

            for lname, lspec in iface.laws.items():
                lnode = impl_laws_by_name[lname]
                self.site = lnode
                self.reset_budget()
                l_first_meta = len(self.metas)
                self.mutable_locals.clear()
                self.local_borrows.clear()
                self.indexed_local_borrows.clear()
                self.indexed_borrow_peers.clear()
                self.indexed_borrow_serial = 0
                self.readonly_in_params.clear()
                self.out_param_names.clear()
                self.uninitialized_out_params.clear()
                if lnode["body"] is None:
                    raise self.fail(
                        "type",
                        f"impl law '{lname}' requires an explicit proof body",
                        lnode,
                    )
                if self.nodes(lnode["generics"]):
                    raise self.fail(
                        "unsupported",
                        "generic impl laws require the full frontend",
                        lnode,
                    )
                l_params = self.nodes(lnode["parameters"])
                expected_l_pcount = (
                    0
                    if (
                        len(lspec.param_vars) == 1
                        and cast("int", lspec.param_vars[0].value) in self.nullary_parameters
                    )
                    else len(lspec.param_vars)
                )
                if len(l_params) != expected_l_pcount:
                    raise self.fail(
                        "type",
                        f"impl law '{lname}' parameter count does not match interface '{iface_name}'",
                        lnode,
                    )
                l_vars, l_env = self.telescope([], l_params, impl_member_env, unit=True)
                for idx_v, (lv, spec_lv) in enumerate(zip(l_vars, lspec.param_vars, strict=True)):
                    expected_dom = self.types[cast("int", spec_lv.value)]
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        expected_dom = self.substitute(expected_dom, cast("int", gv.value), tv)
                    for prev_slv, prev_lv in zip(lspec.param_vars[:idx_v], l_vars[:idx_v], strict=True):
                        expected_dom = self.substitute(expected_dom, cast("int", prev_slv.value), prev_lv)
                    self.site = lnode
                    self.unify(self.types[cast("int", lv.value)], expected_dom)

                inst_l_reqs: list[_Term] = []
                inst_l_req_bools: list[_Term] = []
                for rp in lspec.req_props:
                    sub_rp = rp
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        sub_rp = self.substitute(sub_rp, cast("int", gv.value), tv)
                    for spec_lv, lv in zip(lspec.param_vars, l_vars, strict=True):
                        sub_rp = self.substitute(sub_rp, cast("int", spec_lv.value), lv)
                    for mname, mspec in iface.methods.items():
                        sub_rp = self.substitute(
                            sub_rp,
                            cast("int", mspec.self_var.value),
                            applied_self_methods[mname],
                        )
                    inst_l_reqs.append(sub_rp)
                    ext = self._extract_equality(sub_rp)
                    if (
                        ext is not None
                        and self.whnf(ext[0]) == _BOOL
                        and self.whnf(ext[2]) == _term("bool", value=1)
                    ):
                        inst_l_req_bools.append(ext[1])

                l_ens_nodes = [
                    c for c in self.nodes(lnode["contracts"]) if c["role"] == "ensures"
                ]
                if len(l_ens_nodes) != len(lspec.ensures_props):
                    raise self.fail(
                        "type",
                        f"impl law '{lname}' ensures clause count does not match interface '{iface_name}'",
                        lnode,
                    )
                for ens_idx, (spec_ep, impl_ec) in enumerate(
                    zip(lspec.ensures_props, l_ens_nodes, strict=True)
                ):
                    expected_ep = spec_ep
                    for gv, tv in zip(iface.generic_vars, target_types, strict=True):
                        expected_ep = self.substitute(expected_ep, cast("int", gv.value), tv)
                    for spec_lv, lv in zip(lspec.param_vars, l_vars, strict=True):
                        expected_ep = self.substitute(expected_ep, cast("int", spec_lv.value), lv)
                    for mname, mspec in iface.methods.items():
                        expected_ep = self.substitute(
                            expected_ep,
                            cast("int", mspec.self_var.value),
                            applied_self_methods[mname],
                        )
                    saved_lf = list(self.active_facts)
                    self.active_facts.extend(inst_l_req_bools)
                    try:
                        impl_ep = self.proposition(self.node(impl_ec["value"]), l_env)
                    finally:
                        self.active_facts = saved_lf
                    self.site = impl_ec
                    self.unify(impl_ep, expected_ep)
                    law_goal = expected_ep
                    for rp in reversed(inst_l_reqs):
                        law_goal = self.pi(rp, law_goal)
                    full_l_vars = [*impl_generic_vars, *impl_witness_vars, *l_vars]
                    law_sig = self.wrap("pi", full_l_vars, law_goal)
                    prev_ret = self.current_return_type
                    self.current_return_type = law_goal
                    saved_lbody_f = list(self.active_facts)
                    self.active_facts.extend([*inst_l_req_bools, *self._fact_bool_terms((), l_env)])
                    try:
                        law_proof = self.check(self._proof_body(lnode), law_goal, l_env)
                    finally:
                        self.active_facts = saved_lbody_f
                        self.current_return_type = prev_ret
                    law_def = self.wrap("lam", full_l_vars, law_proof)
                    self.site = lnode
                    self.complete(law_sig)
                    self.complete(law_def)
                    for index in range(l_first_meta, len(self.metas)):
                        self.complete(_term("meta", value=index))
                        self.complete(self.metas[index].type)
                    suffix = "" if ens_idx == 0 else f"_ensures_{ens_idx}"
                    l_emitted = f"{self.emission_prefix}_d{len(self.output)}_impl_{iface_name.replace('.', '_')}_{lname}{suffix}"
                    self.output.append(
                        f"Definition {l_emitted} : {self.render(law_sig)} :=\n  {self.render(law_def)}."
                    )
                    l_binding = _Binding(_constant(l_emitted), law_sig, len(impl_generic_vars))
                    self.constants[l_emitted] = l_binding
                    self.definitions[l_emitted] = law_def
        finally:
            self.active_interface_witnesses.pop(self_active_key, None)
            self.active_interface_ensures.pop(self_active_key, None)
            self.active_assoc_types.clear()
            for wk in active_where_keys:
                self.active_interface_witnesses.pop(wk, None)
                self.active_interface_ensures.pop(wk, None)
            self.mutable_locals.clear()
            self.local_borrows.clear()
            self.indexed_local_borrows.clear()
            self.indexed_borrow_peers.clear()
            self.indexed_borrow_serial = 0
            self.readonly_in_params.clear()
            self.out_param_names.clear()
            self.uninitialized_out_params.clear()

        final_inst = _ImplInstance(
            generic_vars=tuple(impl_generic_vars),
            target_types=tuple(target_types),
            where_constraints=tuple((wi.name, wt) for wi, wt, _ in where_iface_constraints),
            methods=emitted_methods,
        )
        self.impls.setdefault(iface.name, []).append(final_inst)
        if self.package_instance is not None:
            self.local_instances.append((iface.name, final_inst))

    def _publish_implementation_effects(
        self: _Elaborator, m_emitted: str, m_params: list[Node], param_vars: list[_Term], m_env: dict[str, _Binding],
        effect_calls: set[_Term], invocations: set[_EffectInvocation], reads: set[str], writes: set[str],
    ) -> None:
        # An instance body can reach mutable storage through a field of an aggregate argument.
        # Its originating caller place needs a separate capture summary.
        parameter_types = [self.types[cast("int", var.value)] for var in param_vars]
        captured_storage = any(
            self._contains_borrow_or_region_type(ty) and (
                self.spine(self.whnf(ty))[0] not in {_constant("Span"), _constant("Slots")}
                or bool(self.runtime_writes - writes)
            ) for ty in parameter_types
        )
        if self.definition_effects_closed and not captured_storage:
            self._save_effect_invocations(m_emitted, invocations, param_vars, set())
            self.callable_has_effects.add(m_emitted)
            named_calls, callbacks = self._split_effect_calls(effect_calls, m_params, m_env)
            self.callable_effect_calls[m_emitted] = named_calls
            self.callable_callback_effects[m_emitted] = callbacks
            names = [self.name(p["name"]) if p["name"] else None for p in m_params]
            self.callable_effect_reads[m_emitted] = {i for i, name in enumerate(names) if name in reads}
            self.callable_effect_writes[m_emitted] = {i for i, name in enumerate(names) if name in writes}
        else:
            self.untracked_effect_functions.add(m_emitted)
            self.nonstatic_callables.add(m_emitted)

    def _match_impl_arguments(
        self: _Elaborator, instance: _ImplInstance, arguments: tuple[_Term, ...], environment: dict[str, _Binding],
    ) -> list[_Term] | None:
        saved_metas = self.snapshot_metas()
        g_metas: list[_Term] = []
        for gv in instance.generic_vars:
            dom = self.types[cast("int", gv.value)]
            for prev_gv, prev_m in zip(instance.generic_vars[: len(g_metas)], g_metas, strict=True):
                dom = self.substitute(dom, cast("int", prev_gv.value), prev_m)
            g_metas.append(self.meta(dom, environment))
        inst_targets: list[_Term] = []
        for t in instance.target_types[:len(arguments)]:
            sub_t = t
            for gv, gm in zip(instance.generic_vars, g_metas, strict=True):
                sub_t = self.substitute(sub_t, cast("int", gv.value), gm)
            inst_targets.append(sub_t)
        if all(self._try_unify(target, arg) for target, arg in zip(inst_targets, arguments, strict=True)):
            return g_metas
        self.restore_metas(saved_metas)
        return None

    def _resolve_single_interface_witness(
        self: _Elaborator,
        iface_name: str,
        inst_t_args: tuple[_Term, ...],
        environment: dict[str, _Binding],
        call_site: Node | None,
    ) -> tuple[dict[str, _Binding], dict[str, tuple[tuple[int, ...], tuple[_Term, ...]]]]:
        # Candidate probes roll back their metavariables and solutions. Reapply the unique match.
        active_matches = []
        for key, witness in self.active_interface_witnesses.items():
            name, arguments = key
            if name != iface_name:
                continue
            with self.speculative_metas():
                if all(self._try_unify(a, b) for a, b in zip(arguments, inst_t_args, strict=True)):
                    active_matches.append((key, witness))
        if len(active_matches) > 1:
            raise self.fail("type", f"ambiguous bounds for interface '{iface_name}'", call_site)
        if active_matches:
            key, witness = active_matches[0]
            for bound, target in zip(key[1], inst_t_args, strict=True):
                self.unify(bound, target)
            return witness, self.active_interface_ensures.get(key, {})

        matches = []
        for instance in self.impls.get(iface_name, []):
            with self.speculative_metas():
                if self._match_impl_arguments(instance, inst_t_args, environment) is not None:
                    matches.append(instance)
        if not matches:
            raise self.fail(
                "type", f"no implementation of interface '{iface_name}' for the given type arguments", call_site,
            )
        if len(matches) > 1:
            raise self.fail("type", f"ambiguous implementations of interface '{iface_name}'", call_site)
        impl_inst = matches[0]
        g_metas = self._match_impl_arguments(impl_inst, inst_t_args, environment)
        assert g_metas is not None  # noqa: S101
        g_sols = [self.whnf(self.resolve(gm)) for gm in g_metas]
        iface = self.interfaces_by_identity[iface_name]
        impl_witness_args: list[_Term] = []
        for w_iface_name, w_raw_t_args in impl_inst.where_constraints:
            w_inst_t_args: list[_Term] = []
            for wt in w_raw_t_args:
                wt_sub = wt
                for gv, gsol in zip(impl_inst.generic_vars, g_sols, strict=True):
                    wt_sub = self.substitute(wt_sub, cast("int", gv.value), gsol)
                w_inst_t_args.append(self.whnf(wt_sub))
            sub_w_dict, _ = self._resolve_single_interface_witness(
                w_iface_name, tuple(w_inst_t_args), environment, call_site
            )
            sub_iface = self.interfaces_by_identity[w_iface_name]
            if sub_iface.methods:
                impl_witness_args.extend(
                    sub_w_dict[sub_mname].term for sub_mname in sub_iface.methods
                )
            else:
                impl_witness_args.append(_term("unit"))
        res_methods: dict[str, _Binding] = {}
        res_ensures: dict[str, tuple[tuple[int, ...], tuple[_Term, ...]]] = {}
        for mname, mspec in iface.methods.items():
            m_b = impl_inst.methods[mname]
            m_term, m_type = m_b.term, m_b.type
            for arg_term in [*g_sols, *impl_witness_args]:
                m_type = self.whnf(m_type)
                m_term = _app(m_term, arg_term)
                m_type = self.substitute(m_type.args[1], cast("int", m_type.value), arg_term)
            res_methods[mname] = _Binding(m_term, m_type, mspec.method_generics)
            if mspec.ensures_props:
                inst_ens: list[_Term] = []
                for ep in mspec.ensures_props:
                    sub_ep = ep
                    for gv, tv in zip(iface.generic_vars, inst_t_args, strict=True):
                        sub_ep = self.substitute(sub_ep, cast("int", gv.value), tv)
                    sub_ep = self.substitute(
                        sub_ep, cast("int", mspec.self_var.value), m_term
                    )
                    inst_ens.append(sub_ep)
                rem_m_ids = tuple(
                    cast("int", v.value) for v in [*mspec.generic_vars, *mspec.param_vars]
                )
                res_ensures[mname] = (rem_m_ids, tuple(inst_ens))
        return res_methods, res_ensures

    def _resolve_interface_witnesses(
        self: _Elaborator,
        callee_emitted: str,
        full_args: list[_Term],
        environment: dict[str, _Binding],
        call_site: Node | None,
    ) -> list[_Term]:
        param_ids, specs = self.callable_where_constraints[callee_emitted]
        witness_terms: list[_Term] = []
        for iface_name, raw_t_args in specs:
            inst_t_args: list[_Term] = []
            for rt in raw_t_args:
                sub_t = rt
                for pid, aval in zip(param_ids, full_args, strict=False):
                    sub_t = self.substitute(sub_t, pid, aval)
                inst_t_args.append(self.whnf(sub_t))
            w_dict, _ = self._resolve_single_interface_witness(
                iface_name, tuple(inst_t_args), environment, call_site
            )
            iface = self.interfaces_by_identity[iface_name]
            if iface.methods:
                witness_terms.extend(w_dict[mname].term for mname in iface.methods)
            else:
                witness_terms.append(_term("unit"))
        return witness_terms

    def _check_callable_loans(
        self: _Elaborator, fn_node: Node, enclosing_type: str | None = None, *, result_type: _Term | None = None,
    ) -> None:
        structs, fn_returns, proved_facts = self._build_loans_structs_and_facts()
        fn_name = self.name(fn_node["name"])
        if fn_node["kind"] == "definition" and (body := self.node(fn_node["value"]))["kind"] == "block":
            fn_node = {**fn_node, "value": definition_expression(body)}
        lowerer = loans._FunctionLowerer(
            fn_name,
            fn_node,
            enclosing_type,
            structs,
            fn_returns,
            proved_facts=proved_facts,
        )
        lowerer.checked_receivers = self.checked_receivers
        lowerer.checked_scalar_calls = self.checked_scalar_calls
        lowerer.checked_scalar_read = (
            lambda node: self.runtime_value_types.get(runtime_site(node)) in loans._SCALAR_VALUE_TYPES
        )
        lowerer.checked_returned_ref_args = self.checked_returned_ref_args
        if self.in_executable_function:
            lowerer.result_bindings = dict(self.result_bindings)
            for param in self.nodes(fn_node["parameters"]):
                if param["kind"] == "parameter" and param["name"] is not None:
                    pname = self.name(param["name"])
                    ptype = self.node(param["type"])
                    if ptype.get("modifier") not in {"in", "ref", "shared_ref", "out"} and pname in self.entry_env:
                        lowerer.result_parameters.update(self._result_paths(pname, self.entry_env[pname].type))
            lowerer.result_names = lowerer.result_parameters.union(*lowerer.result_bindings.values())
        try:
            lowered = lowerer.build()
            report = loans.analyze(lowered.owners, lowered.graph)
        except loans.AnalysisRefusalError as error:
            raise self.fail("unsupported", str(error), lowerer.current_site) from error
        if issue := lowerer.unexamined_result(lowered.graph):
            name, site = issue
            raise self.fail("type", f"unexamined Result '{name}': match it, propagate it with '?' or return it", site)
        borrow_origins: dict[str, tuple[loans.Loan, Node]] = {}
        for cfg_node in lowered.graph.nodes:
            if isinstance(event := cfg_node.event, (loans.Borrow, loans.Reserve)):
                entry = (event.loan, lowered.node_sites.get(cfg_node.name, fn_node))
                borrow_origins[event.loan.name] = entry
                borrow_origins.setdefault(loans.base_loan_name(event.loan.name), entry)
        for path in report.paths:
            for issue in path.issues:
                raise self._format_borrow_conflict_error(issue, lowered, borrow_origins, fn_node)
        self._discharge_loan_obligations(report, lowered, fn_node, borrow_origins)
        if self.loan_reports is not None:
            self.loan_reports.append((lowered, report))
        if self.borrow_origin_observations is not None and result_type is not None:
            observation = observe_return_origins(
                lowered, report, result=self.spine(result_type)[0] == _constant("holdfast_Result"),
                constructors=self.borrow_origin_constructors, span_roots=self.borrow_origin_spans,
            )
            if observation is not None:
                self.borrow_origin_observations.append(observation)

    def _resolve_effect_callable(
        self: _Elaborator, eff_val: Node, environment: dict[str, _Binding],
    ) -> tuple[str, _Term]:
        path = self._dotted_member_path(eff_val)
        if path is None:
            raise self.fail("type", "calls(...) target must be an identifier", eff_val)
        binding = environment.get(path)
        if binding is None and path.split(".", 1)[0] not in environment:
            binding = self.globals.get(path)
        if binding is not None:
            if self.whnf(binding.type).kind != "pi":
                raise self.fail("type", f"calls('{path}') target is not a callable", eff_val)
            return path, binding.term
        if eff_val["kind"] == "member":
            recv_node = self._unwrap_group(self.node(eff_val["value"]))
            receiver = self._dotted_member_path(recv_node)
            m_name = self.name(eff_val["name"])
            if receiver is not None:
                record = self.records.get(receiver)
                if receiver in environment:
                    receiver_type, _ = self.spine(self.whnf(environment[receiver].type))
                    record = self.records_by_type.get(str(receiver_type.value)) if receiver_type.kind == "const" else None
                if record is not None and m_name in record.methods:
                    method = record.methods[m_name]
                    if method.private_to is not None and method.private_to != self.module_name:
                        raise self.fail("name", f"cannot access private method '{m_name}' of module '{method.private_to}'", eff_val)
                    return path, _constant(method.method_const)
            root, *fields = path.split(".")
            if root in environment:
                field_value = environment[root]
                for field in fields:
                    field_value = self._project_member(field_value, field, eff_val, environment)
                if self.whnf(field_value.type).kind == "pi" and self._effect_field_path(field_value.term) is not None:
                    return path, field_value.term
        raise self.fail("name", f"unknown callable '{path}' in calls(...)", eff_val)

    def _resolve_effect_set_expr(
        self: _Elaborator, expr: Node, environment: dict[str, _Binding], *, label: str | None = None,
    ) -> tuple[_EffectRule, ...]:
        node = self._unwrap_group(expr)
        kind = node["kind"]
        if kind == "binary" and self.operator(node["operator"]) == "|":
            return (
                *self._resolve_effect_set_expr(self.node(node["left"]), environment, label=label),
                *self._resolve_effect_set_expr(self.node(node["right"]), environment, label=label),
            )
        if kind in {"name", "member"}:
            path = self._dotted_member_path(node)
            if path is None or path not in self.effect_sets:
                raise self.fail("name", f"unknown effect set '{path or ''}'", node)
            return self.effect_sets[path].rules
        if kind == "call":
            eff_callee = self.node(node["callee"])
            eff_name = self.name(eff_callee["name"]) if eff_callee["kind"] == "name" else ""
            if eff_name != "calls":
                raise self.fail(
                    "type",
                    "effect set definitions only support calls(...) or named effect set unions",
                    node,
                )
            eff_args = self.nodes(node["arguments"])
            if not eff_args:
                raise self.fail("type", "calls(...) requires at least one target", node)
            targets: list[_Term] = []
            paths: list[str] = []
            for eff_arg in eff_args:
                self.node(eff_arg, "argument")
                if eff_arg["label"] is not None:
                    raise self.fail("name", "calls(...) does not accept labeled arguments", eff_arg)
                target_path, target_term = self._resolve_effect_callable(
                    self._unwrap_group(self.node(eff_arg["value"])), environment,
                )
                paths.append(target_path)
                targets.append(target_term)
            rule_label = label if label is not None else f"calls({', '.join(paths)})"
            return (_EffectRule(rule_label, frozenset(targets)),)
        raise self.fail(
            "type",
            "effect expression must be calls(...), a named effect set, or a '|' union",
            node,
        )

    def _effect_set_declaration(self: _Elaborator, node: Node) -> None:
        modifiers = node["modifiers"]
        allowed_modifiers = {"public", "private", "internal"}
        if (
            not isinstance(modifiers, list)
            or any(not isinstance(value, str) or value not in allowed_modifiers for value in modifiers)
            or len(modifiers) != len(set(modifiers))
        ):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers", node)
        self.no_roles(node, "contracts")
        name = self.name(node["name"])
        self._evict_builtin_if_shadowed(name)
        if (
            name in self.globals
            or name in self.records
            or name in self.unions
            or name in self.union_ctors
            or name in self.interfaces
            or name in self.effect_sets
            or name in {"Type", "_", "this"}
            or "." in name
        ):
            raise self.fail("name", f"duplicate or reserved declaration '{name}'", node)
        self._record_visibility(name, modifiers, node)
        rules = self._resolve_effect_set_expr(self.node(node["value"]), {}, label=name)
        if node.get("canceled_by") is not None:
            cancel_rules = self._resolve_effect_set_expr(self.node(node["canceled_by"]), {}, label=f"{name}.cancel")
            wrappers = frozenset().union(*(rule.targets for rule in cancel_rules))
            if not wrappers:
                raise self.fail("type", "canceled by clause requires at least one wrapper callable", node)
            rules = tuple(
                _EffectRule(rule.label, rule.targets, rule.canceled_by | wrappers)
                for rule in rules
            )
        self.effect_sets[name] = _EffectSetInfo(name, rules)

    def _parse_effects_items(
        self: _Elaborator,
        eff_items: list[Node],
        environment: dict[str, _Binding],
        write_targets: set[str],
    ) -> _ParsedEffects:
        declared_reads: set[str] = set()
        declared_writes: set[str] = set()
        declared_calls: set[_Term] = set()
        forbid_reads: set[str] = set()
        forbid_writes: set[str] = set()
        forbid_rules: list[_EffectRule] = []
        has_positive = False
        for raw_item in eff_items:
            eff_item = self._unwrap_group(raw_item)
            negated = eff_item["kind"] == "unary" and self.operator(eff_item["operator"]) == "!"
            if negated:
                eff_item = self._unwrap_group(self.node(eff_item["value"]))
            if eff_item["kind"] == "name" and self.name(eff_item["name"]) == "none":
                if negated:
                    raise self.fail("type", "negating 'none' is not permitted in an effects clause", eff_item)
                has_positive = True
                continue
            if eff_item["kind"] in {"name", "member"} or (
                eff_item["kind"] == "binary" and self.operator(eff_item["operator"]) == "|"
            ):
                rules = self._resolve_effect_set_expr(eff_item, environment)
                if negated:
                    forbid_rules.extend(rules)
                else:
                    has_positive = True
                    for rule in rules:
                        declared_calls.update(rule.targets)
                continue
            if eff_item["kind"] != "call":
                raise self.fail(
                    "type",
                    "effects clause item must be reads(...), writes(...), calls(...), an effect set, '!' prohibition, or none",
                    eff_item,
                )
            eff_callee = self.node(eff_item["callee"])
            eff_name = self.name(eff_callee["name"]) if eff_callee["kind"] == "name" else ""
            if eff_name not in {"reads", "writes", "calls"}:
                raise self.fail("type", f"unsupported effect clause item '{eff_name}'", eff_item)
            eff_args = self.nodes(eff_item["arguments"])
            if not eff_args:
                raise self.fail("type", f"{eff_name}(...) requires at least one target", eff_item)
            if not negated:
                has_positive = True
            for eff_arg in eff_args:
                self.node(eff_arg, "argument")
                if eff_arg["label"] is not None:
                    raise self.fail("name", f"{eff_name}(...) does not accept labeled arguments", eff_arg)
                eff_val = self._unwrap_group(self.node(eff_arg["value"]))
                if eff_name in {"reads", "writes"}:
                    if eff_val["kind"] != "name":
                        raise self.fail("type", f"{eff_name}(...) target must be an identifier", eff_val)
                    t_ident = self.name(eff_val["name"])
                    if t_ident not in environment:
                        raise self.fail("name", f"unknown parameter '{t_ident}' in {eff_name}(...)", eff_val)
                    if eff_name == "reads":
                        if t_ident in self.out_param_names:
                            raise self.fail(
                                "type",
                                f"reads('{t_ident}') cannot name an uninitialized 'out' parameter",
                                eff_val,
                            )
                        (forbid_reads if negated else declared_reads).add(t_ident)
                    else:
                        if t_ident not in write_targets:
                            raise self.fail(
                                "type",
                                f"writes('{t_ident}') requires a mutable local, 'ref', 'shared ref', or 'out' target",
                                eff_val,
                            )
                        (forbid_writes if negated else declared_writes).add(t_ident)
                else:
                    path, target_term = self._resolve_effect_callable(eff_val, environment)
                    if negated:
                        forbid_rules.append(_EffectRule(f"calls({path})", frozenset({target_term})))
                    else:
                        declared_calls.add(target_term)
        if overlap := declared_reads & forbid_reads:
            name = min(overlap)
            raise self.fail("type", f"effects clause both allows and forbids reads('{name}')", eff_items[0])
        if overlap := declared_writes & forbid_writes:
            name = min(overlap)
            raise self.fail("type", f"effects clause both allows and forbids writes('{name}')", eff_items[0])
        for rule in forbid_rules:
            for target in declared_calls:
                if target in rule.targets and target not in rule.canceled_by:
                    raise self.fail(
                        "type",
                        f"effects clause both allows and forbids '{self._effect_call_name(target)}'",
                        eff_items[0],
                    )
        return _ParsedEffects(
            reads=declared_reads,
            writes=declared_writes,
            calls=declared_calls,
            forbid_reads=forbid_reads,
            forbid_writes=forbid_writes,
            forbid_rules=tuple(forbid_rules),
            has_positive=has_positive,
        )

    def _parse_effects_clause(
        self: _Elaborator,
        eff_clause: Node,
        environment: dict[str, _Binding],
        ref_param_names: set[str],
    ) -> _ParsedEffects:
        parsed = self._parse_effects_items(self.nodes(eff_clause["values"]), environment, ref_param_names)
        lint_effect_entries(self, eff_clause)
        return parsed

    def _split_effect_calls(
        self: _Elaborator, calls: set[_Term], parameters: list[Node], environment: dict[str, _Binding],
    ) -> tuple[set[_Term], set[int]]:
        named_calls = set(calls)
        callback_positions: set[int] = set()
        for index, parameter in enumerate(parameters):
            if parameter["name"] and (formal := environment[self.name(parameter["name"])].term) in named_calls:
                callback_positions.add(index)
                named_calls.remove(formal)
        return named_calls, callback_positions

    def _classify_phase(self: _Elaborator, emitted: str, body: Node, *, executable: bool) -> None:
        """Carry resolved specification dependencies across definitions, calls and package imports."""
        if not self.phase_uses and not self.static_effect_sites:
            return
        start, end = cast("list[int]", body["span"])
        uses = [(use, reason, False) for use, reason in self.phase_uses]
        uses.extend((use, "static evaluation requires a call with an empty effect footprint", True)
                    for use in self.static_effect_sites)
        uses = [(use, reason, static_only) for use, reason, static_only in uses
                if start <= cast("list[int]", use["span"])[0] and cast("list[int]", use["span"])[1] <= end]
        if not uses:
            return
        erased: list[tuple[int, int]] = []
        pending = [body]
        while pending:
            node = pending.pop()
            for key, value in node.items():
                children = value if isinstance(value, list) else [value]
                for child in children:
                    if not isinstance(child, dict) or "kind" not in child:
                        continue
                    if (child["kind"] in {"proof", "assert", "contract", "invariant"}
                        or key in {"type", "signature", "generics"}
                        or (node["kind"] == "generic_application" and key == "arguments")):
                        lo, hi = child["span"]
                        erased.append((lo, hi))
                    else:
                        pending.append(child)
        for use, reason, static_only in uses:
            lo, hi = cast("list[int]", use["span"])
            if any(a <= lo and hi <= b for a, b in erased):
                continue
            if static_only and emitted:
                self.nonstatic_callables.add(emitted)
            elif executable:
                raise self.fail("type", reason, use)
            else:
                self.specification_values.setdefault(emitted, reason)

    def _collect_runtime_read_names(
        self: _Elaborator,
        node: Node,
        candidates: set[str],
        shadowed: set[str] | None = None,
    ) -> set[str]:
        if not candidates:
            return set()
        active_shadow = set() if shadowed is None else set(shadowed)
        kind = node.get("kind")
        if kind == "effects_block":
            return self._collect_runtime_read_names(
                self.node(node["body"]), candidates, active_shadow
            )
        if kind in {"assert", "proof", "contract", "invariant", "open_invariant"}:
            if kind == "open_invariant" and isinstance(node.get("body"), dict):
                return self._collect_runtime_read_names(
                    self.node(node["body"]), candidates, active_shadow
                )
            return set()
        if kind == "name":
            ident = self.name(node["name"])
            if ident in candidates and ident not in active_shadow and runtime_site(node) not in self.unread_loan_sites:
                return {ident}
            return set()
        if kind == "assignment":
            reads = self._collect_runtime_read_names(self.node(node["value"]), candidates, active_shadow)
            target = self._unwrap_group(self.node(node["target"]))
            if target["kind"] != "name" or cast("Node", node["operator"])["text"] != "=":
                reads |= self._collect_runtime_read_names(target, candidates, active_shadow)
            return reads
        if kind == "block":
            found: set[str] = set()
            block_shadow = set(active_shadow)
            for stmt in self.nodes(node.get("statements", [])):
                skind = stmt.get("kind")
                if skind in {"let", "var", "typed_local", "constant_local"}:
                    if isinstance(stmt.get("value"), dict):
                        found |= self._collect_runtime_read_names(
                            self.node(stmt["value"]), candidates, block_shadow
                        )
                    if stmt.get("name") is not None:
                        block_shadow.add(self.name(stmt["name"]))
                elif skind in {"let_pattern", "var_pattern", "let_else", "var_else"}:
                    if isinstance(stmt.get("value"), dict):
                        found |= self._collect_runtime_read_names(
                            self.node(stmt["value"]), candidates, block_shadow
                        )
                    if isinstance(stmt.get("else"), dict):
                        found |= self._collect_runtime_read_names(
                            self.node(stmt["else"]), candidates, block_shadow
                        )
                else:
                    found |= self._collect_runtime_read_names(stmt, candidates, block_shadow)
            return found
        if kind == "call":
            found = self._collect_runtime_read_names(
                self.node(node["callee"]), candidates, active_shadow
            )
            for arg in self.nodes(node.get("arguments", [])):
                aval = self._unwrap_group(self.node(arg["value"]))
                if (
                    aval.get("kind") == "unary"
                    and isinstance(aval.get("operator"), dict)
                    and cast("Node", aval["operator"]).get("text") == "out"
                ):
                    continue
                found |= self._collect_runtime_read_names(aval, candidates, active_shadow)
            return found
        found = set()
        for key, val in node.items():
            if key in {"kind", "span", "contracts", "type", "result", "generics", "parameters"}:
                continue
            if isinstance(val, dict) and "kind" in val:
                found |= self._collect_runtime_read_names(
                    cast("Node", val), candidates, active_shadow
                )
            elif isinstance(val, list):
                for item in val:
                    if isinstance(item, dict) and "kind" in item:
                        found |= self._collect_runtime_read_names(
                            cast("Node", item), candidates, active_shadow
                        )
        return found

    def _memory_footprint(
        self: _Elaborator,
        parameters: list[Node],
        ref_param_names: set[str],
        body_node: Node,
        body_term: _Term,
        *,
        self_var: _Term | None = None,
    ) -> tuple[set[str], set[str]]:
        reads: set[str] = set()
        writes: set[str] = set()
        for pname in ref_param_names:
            changed = pname in self.final_ref_bindings and self.final_ref_bindings[pname].term != self.entry_env[pname].term
            if pname in self.runtime_writes or changed:
                writes.add(pname)
        # A loan passed to an unused parameter occurs in Gallina even when its contents are never read.
        read_memo: dict[int, tuple[_Term, frozenset[int]]] = {}
        used_var_ids = set(self._free_frozen(body_term, read_memo, unread_loans=self.unread_loan_applications))
        for rname in ref_param_names:
            if (
                rname in self.final_ref_bindings
                and self.final_ref_bindings[rname].term != self.entry_env[rname].term
            ):
                used_var_ids.update(self._free_frozen(self.final_ref_bindings[rname].term, read_memo,
                                                      unread_loans=self.unread_loan_applications))
        if self_var is not None and ("this" in self.runtime_reads or cast("int", self_var.value) in used_var_ids):
            reads.add("this")
        borrowed_read_candidates: list[tuple[str, int]] = []
        for p_node in parameters:
            if p_node["name"] is None:
                continue
            pname = self.name(p_node["name"])
            if pname not in self.entry_env or pname in self.out_param_names:
                continue
            p_b = self.entry_env[pname]
            if p_b.term.kind != "var":
                continue
            p_var_id = cast("int", p_b.term.value)
            p_head, _ = self.spine(self.whnf(p_b.type))
            is_borrowed_param = (
                pname in self.readonly_in_params
                or pname in ref_param_names
                or (p_head in {_constant("Span"), _constant("Slots")} and p_var_id not in self.owned_parameters)
            )
            if is_borrowed_param:
                borrowed_read_candidates.append((pname, p_var_id))
        ast_read_names = self._collect_runtime_read_names(
            body_node, {pname for pname, _ in borrowed_read_candidates}
        )
        for pname, p_var_id in borrowed_read_candidates:
            if p_var_id in used_var_ids or pname in ast_read_names or pname in self.runtime_reads:
                reads.add(pname)
        return reads, writes

    def _verify_closed_effects(
        self: _Elaborator, eff_clause: Node, parameters: list[Node], ref_param_names: set[str],
        declared_reads: set[str], declared_writes: set[str], body_node: Node, body_term: _Term,
        *, self_var: _Term | None = None, lint_public: bool | None = None,
        forbid_reads: frozenset[str] | set[str] = frozenset(),
        forbid_writes: frozenset[str] | set[str] = frozenset(),
    ) -> tuple[set[str], set[str]]:
        reads, writes = self._memory_footprint(parameters, ref_param_names, body_node, body_term, self_var=self_var)
        if violated := writes & forbid_writes:
            raise self.fail("type", f"callable mutates parameter '{min(violated)}' forbidden by !writes(...)", eff_clause)
        if violated := reads & forbid_reads:
            raise self.fail("type", f"callable reads parameter '{min(violated)}' forbidden by !reads(...)", eff_clause)
        if missing := writes - declared_writes:
            raise self.fail("type", f"callable mutates parameter '{min(missing)}' not declared in ~> writes(...)", eff_clause)
        if missing := reads - declared_reads - declared_writes:
            raise self.fail("type", f"callable reads parameter '{min(missing)}' not declared in ~> reads(...) or writes(...)", eff_clause)
        if lint_public is not None:
            lint_unused_effects(self, eff_clause, body_node, reads, writes, public=lint_public)
        return reads, writes

    def _structural_family(self: _Elaborator, domain: _Term) -> bool:
        if not self.inductives_by_type:
            return False
        head, _ = self.spine(self.whnf(domain))
        family = self.inductives_by_type.get(cast("str", head.value)) if head.kind == "const" else None
        return family is not None and not family.index_arity

    def _structural_candidates(self: _Elaborator, parameters: list[_Term]) -> list[tuple[int, int]]:
        candidates: list[tuple[int, int]] = []
        for index, param in enumerate(parameters):
            serial = cast("int", param.value)
            domain = self.types[serial]
            if self.whnf(domain) == _NAT or self._structural_family(domain):
                candidates.append((index, serial))
        return candidates

    def _forwards_verdicts(self: _Elaborator, body: _Term, parameters: list[_Term]) -> bool:
        """Follow each owned input exactly once into the returned product or constructor."""
        pending = set(parameters)
        if not pending or any(p.value not in self.owned_parameters for p in pending):
            return False
        stack = [body]
        while stack:
            self.tick()
            term = self.resolve(stack.pop())
            if term in pending:
                pending.remove(term)
            elif term.kind == "pair":
                stack.extend(term.args[2:])
            else:
                head, args = self.spine(term)
                if head.kind != "const":
                    return False
                name = str(head.value)
                if record := self.records_by_ctor.get(name):
                    if record.is_dependent:
                        return False
                    fields, arity = record.fields, len(record.generic_vars)
                elif pair := self.unions_by_ctor.get(name):
                    union, ctor = pair
                    if ctor.is_dependent or union.index_var is not None:
                        return False
                    fields, arity = ctor.fields, len(union.generic_vars)
                else:
                    return False
                if len(args) != arity + len(fields) or any(f.var.value in self.ghost_parameters for f in fields):
                    return False
                stack.extend(args[arity:])
        return not pending

    def _maps_error(self: _Elaborator, definition: _Term, variables: list[_Term]) -> bool:
        """Recognize the two exact branches in the checked polymorphic term."""
        if len(variables) != 5:
            return False
        t, e, f, item, transform = variables
        body = definition
        for variable in variables:
            if body.kind != "lam" or body.value != variable.value:
                return False
            if variable == item and body.args[0] != _apps(_constant("holdfast_Result"), t, e):
                return False
            if variable == transform:
                callback = body.args[0]
                if callback.kind != "pi" or callback.args != (e, f):
                    return False
            body = body.args[1]
        if body.kind != "sum_match" or body.args[1] != item:
            return False
        err, ok = body.args[2:]
        return (
            err.args[0] == e and ok.args[0] == t
            and err.args[1] == _apps(_constant("holdfast_Result_Err"), t, f,
                                    _app(transform, _term("var", value=err.value)))
            and ok.args[1] == _apps(_constant("holdfast_Result_Ok"), t, f, _term("var", value=ok.value))
        )

    def declaration(self: _Elaborator, node: Node) -> None:
        self.site = node
        self.reset_budget()
        first_meta = len(self.metas)
        self.whnf_cache.clear()
        self._bool_facts_cache.clear()
        self.mutable_locals.clear()
        self.local_borrows.clear()
        self.indexed_local_borrows.clear()
        self.indexed_borrow_peers.clear()
        self.indexed_borrow_serial = 0
        self.readonly_in_params.clear()
        self.out_param_names.clear()
        self.uninitialized_out_params.clear()
        self.last_call_updates.clear()
        self.entry_env = {}
        self.final_ref_bindings = {}
        self.final_return_facts = []
        self.frozen_collections.clear()
        self.lifted_invariants.clear()
        self.active_lift_scopes = 0
        self.active_using_cleanups.clear()
        self.active_using_names.clear()
        self.in_loop_depth = 0
        self.active_regions.clear()
        self.phase_uses.clear()
        self.static_effect_sites.clear()
        self.slice_views.clear()
        self.restored_view_terms.clear()
        self._reset_borrow_callable_state()
        kind = node["kind"]
        if kind == "import":
            self._import_declaration(node)
            return
        if kind == "record":
            self._record_declaration(node, first_meta)
            return
        if kind == "distinct":
            self._distinct_declaration(node, first_meta)
            return
        if kind == "union":
            self._union_declaration(node, first_meta)
            return
        if kind == "domain":
            self._domain_declaration(node, first_meta)
            return
        if kind == "inductive":
            self._inductive_declaration(node, first_meta)
            return
        if kind == "interface":
            self._interface_declaration(node, first_meta)
            return
        if kind == "impl":
            self._impl_declaration(node, first_meta)
            return
        if kind == "effect_set":
            self._effect_set_declaration(node)
            return
        if kind not in {"alias", "definition", "function", "property", "theorem", "lemma", "constant"}:
            raise self.fail("unsupported", f"declaration '{kind}' requires the full frontend")
        modifiers = node["modifiers"]
        allowed_modifiers = {"public", "private", "internal"} | ({"const"} if kind in {"definition", "function"} else set())
        if (not isinstance(modifiers, list) or any(not isinstance(value, str) or value not in allowed_modifiers for value in modifiers)
                or len(modifiers) != len(set(modifiers))):
            raise self.fail("unsupported", "unsupported or repeated declaration modifiers")
        decreases_clauses: list[Node] = []
        constraint_clauses: list[Node] = []
        requires_clauses: list[Node] = []
        ensures_clauses: list[Node] = []
        effects_clauses: list[Node] = []
        if kind in {"definition", "function", "theorem", "lemma"}:
            self.no_roles(node, "cancel")
            has_params_or_generics = (
                kind in {"theorem", "lemma", "function"}
                or bool(self.nodes(node["parameters"]) or self.nodes(node["generics"]))
            )
            for contract in self.nodes(node["contracts"]):
                if contract["kind"] == "type_constraint":
                    constraint_clauses.append(contract)
                    continue
                if contract["kind"] == "effects":
                    if kind not in {"definition", "function"} or not has_params_or_generics:
                        raise self.fail(
                            "unsupported",
                            "effects clause is only supported on parameterized functions and definitions",
                            contract,
                        )
                    effects_clauses.append(contract)
                    continue
                self.node(contract, "contract")
                role = contract["role"]
                if role == "decreases":
                    decreases_clauses.append(contract)
                elif role == "requires" and has_params_or_generics:
                    requires_clauses.append(contract)
                elif role == "ensures" and has_params_or_generics:
                    ensures_clauses.append(contract)
                elif role == "restores" and kind in {"definition", "function"} and has_params_or_generics:
                    raise self.fail(
                        "unsupported",
                        "a deferred restores predicate requires a loan-end witness; "
                        "use ensures for a property established at function return",
                        contract,
                    )
                else:
                    raise self.fail(
                        "unsupported",
                        f"contract '{role}' requires the full frontend",
                        contract,
                    )
            if len(decreases_clauses) > 1:
                raise self.fail("type", "at most one decreases clause is permitted", decreases_clauses[1])
            if len(effects_clauses) > 1:
                raise self.fail("type", "at most one effects clause is permitted", effects_clauses[1])
            if kind in {"theorem", "lemma"} and not ensures_clauses:
                raise self.fail("protocol", "theorem requires at least one ensures clause", node)
        else:
            self.no_roles(node, "contracts", "cancel")
        name = self.name(node["name"])
        self._evict_builtin_if_shadowed(name)
        if (name in self.globals or name in self.records or name in self.unions
                or name in self.union_ctors or name in self.interfaces or name in self.effect_sets
                or name in {"Type", "_", "this"} or "." in name):
            raise self.fail("name", f"duplicate or reserved declaration '{name}'")
        public = self._record_visibility(name, modifiers, node)
        infer_effects = kind == "function" and not public and not effects_clauses and (
            "internal" not in modifiers or name in self.internal_symbols
        )
        summarize_definition = kind == "definition" and not effects_clauses
        raw_generics = [] if kind in {"constant", "property"} else self.nodes(node["generics"])
        generics, decl_regions = self._extract_regions(raw_generics)
        self.active_regions = set(decl_regions)
        parameters = [] if kind in {"alias", "constant", "property"} else self.nodes(node["parameters"])
        prev_sig_kind = self.in_callable_signature_kind
        self.in_callable_signature_kind = cast("str", kind)
        variables, environment = self.telescope(
            generics, parameters, {}, unit=kind not in {"alias", "constant", "property"},
            callback_contracts=kind in {"function", "definition"},
        )
        if kind in {"theorem", "lemma"} and self.out_param_names:
            raise self.fail("type", "proof declarations do not accept 'out' initialization parameters", node)
        if kind in {"theorem", "lemma"} and any(
            cast("int", v.value) in self.owned_parameters for v in variables[len(generics) :]
        ):
            raise self.fail("type", "proof declarations do not accept 'owned' consuming parameters", node)
        ref_param_names = self.mutable_locals | self.shared_ref_locals
        parsed_effects = (
            self._parse_effects_clause(effects_clauses[0], environment, ref_param_names)
            if effects_clauses
            else _ParsedEffects(set(), set(), set(), set(), set(), (), False)
        )
        declared_effect_reads, declared_effect_writes, declared_effect_calls = (
            parsed_effects.reads,
            parsed_effects.writes,
            parsed_effects.calls,
        )
        self.entry_env = dict(environment)
        self.final_ref_bindings = dict(environment)
        where_iface_constraints = self._interface_constraints(constraint_clauses, generics, environment)
        witness_vars, active_where_keys = self._bind_where_constraints(where_iface_constraints)
        body_invocations: set[_EffectInvocation] = set()
        try:
            is_recursive = False
            is_post_env_theorem = False
            post_env_obligations: list[tuple[_Term, _Term | None, Node]] = []
            post_env_binders: list[_Term] = []
            post_env_facts: list[_Term] = []
            post_state_images: list[tuple[_Term, _Term]] = []
            named_updates: dict[str, _Binding] = {}
            self_var: _Term | None = None
            induction: _NatInduction | None = None
            candidates: list[tuple[int, int]] = []
            req_bool_terms: list[_Term] = []
            call_requirements: list[_Term] = []
            req_vars: list[_Term] = []
            req_props: list[_Term] = []
            input_props: list[_Term] = []
            proof_ensures: list[tuple[Node, _Term]] = []
            generic_vars = variables[:len(generics)]
            param_vars = variables[len(generics):]
            variables = [*generic_vars, *param_vars, *witness_vars]
            entry_body_facts: list[_Term] = []
            body_node: Node = node
            aggregate_initializer: _Term | None = None
            if kind == "constant":
                evaluated, original = self.constant_value(node, environment)
                body, result = evaluated.term, evaluated.type
                if self._static_vector(result) is not None:
                    aggregate_initializer = original
                signature = self.wrap("pi", variables, result)
            elif kind == "property":
                result = self.type(self.node(node["type"]), environment)
                prev_ret = self.current_return_type
                self.current_return_type = result
                try:
                    body = self.check(self.node(node["value"]), result, environment)
                finally:
                    self.current_return_type = prev_ret
                signature = self.wrap("pi", variables, result)
            elif kind == "alias":
                body = self.type(self.node(node["type"]), environment)
                result = self.infer(body)
                signature = self.wrap("pi", variables, result)
            else:
                input_props = self._record_input_propositions(param_vars)
                if kind in {"theorem", "lemma"}:
                    req_props.extend(input_props)
                    saved_req_active = list(self.active_facts)
                    try:
                        for req_contract in requires_clauses:
                            req_val_node = self.node(req_contract["value"])
                            req_prop = self.asserted_proposition(req_val_node, environment)
                            req_props.append(req_prop)
                            if req_prop.kind == "app":
                                head_p, args_p = self.spine(req_prop)
                                if (
                                    head_p.kind == "const"
                                    and head_p.value == "Eq"
                                    and len(args_p) == 3
                                ):
                                    ty_w = self.whnf(args_p[0])
                                    if ty_w == _BOOL:
                                        rhs_w = self.whnf(args_p[2])
                                        if rhs_w.kind == "bool" and rhs_w.value == 1:
                                            req_bool_terms.append(args_p[1])
                                            self.active_facts.append(args_p[1])
                                    else:
                                        spec_p = self._int_spec(ty_w)
                                        if spec_p is not None:
                                            eq_b = _apps(_constant(f"int_eq_{spec_p.name}"), args_p[1], args_p[2])
                                            req_bool_terms.append(eq_b)
                                            self.active_facts.append(eq_b)
                                        elif ty_w == _NAT:
                                            eq_b = _apps(_constant("eq_nat"), args_p[1], args_p[2])
                                            req_bool_terms.append(eq_b)
                                            self.active_facts.append(eq_b)
                    finally:
                        self.active_facts = saved_req_active
                else:
                    req_vars.extend(self._bind_record_input_proofs(input_props, environment))
                    for req_idx, req_contract in enumerate(requires_clauses):
                        req_val_node = self.node(req_contract["value"])
                        saved_req_metas = self.snapshot_metas()
                        if (outlives_b := self._record_outlives_constraint_if_present(req_val_node)) is not None:
                            req_val = outlives_b
                        else:
                            req_val = None
                            if req_val_node["kind"] != "quantifier":
                                try:
                                    req_val = self.expression(req_val_node, environment)
                                except HoldFastError:
                                    self.restore_metas(saved_req_metas)
                                    req_val = None
                        if req_val is not None and self.whnf(req_val.type) == _BOOL:
                            req_bool_terms.append(req_val.term)
                            call_requirements.append(req_val.term)
                            eq_prop = _apps(_constant("Eq"), _BOOL, req_val.term, _term("bool", value=1))
                            req_var = self.fresh(eq_prop)
                            req_vars.append(req_var)
                            environment[f"__holdfast_req_{req_idx}"] = _Binding(req_var, eq_prop)
                        else:
                            self.restore_metas(saved_req_metas)
                            req_prop = self.proposition(req_val_node, environment)
                            call_requirements.append(req_prop)
                            req_var = self.fresh(req_prop)
                            req_vars.append(req_var)
                            environment[f"__holdfast_req_{req_idx}"] = _Binding(req_var, req_prop)
                            if req_prop.kind == "app":
                                head_p, args_p = self.spine(req_prop)
                                if (
                                    head_p.kind == "const"
                                    and head_p.value == "Eq"
                                    and len(args_p) == 3
                                    and self.whnf(args_p[0]) == _BOOL
                                ):
                                    rhs_w = self.whnf(args_p[2])
                                    if rhs_w.kind == "bool" and rhs_w.value == 1:
                                        req_bool_terms.append(args_p[1])
                checked_requirements = req_props[len(input_props):] if kind in {"theorem", "lemma"} else call_requirements
                self._lint_contracts(
                    "requires", list(zip(requires_clauses, checked_requirements, strict=True)),
                    type_facts=tuple(input_props),
                )
                if kind in {"theorem", "lemma"}:
                    if node["body"] is None:
                        raise self.fail("unsupported", "a theorem requires a complete explicit proof body", node)
                    body_node = self._proof_body(node)
                    if ref_param_names:
                        is_post_env_theorem = True
                        result = _apps(_constant("Eq"), _BOOL, _term("bool", value=1), _term("bool", value=1))
                    else:
                        saved_ens_m = self.snapshot_metas()
                        self.active_facts.extend(req_bool_terms)
                        try:
                            result = self.proposition(self.node(ensures_clauses[0]["value"]), environment)
                            proof_ensures.append((ensures_clauses[0], result))
                        except HoldFastError as err:
                            self.restore_metas(saved_ens_m)
                            if err.kind == "name":
                                is_post_env_theorem = True
                                result = _apps(_constant("Eq"), _BOOL, _term("bool", value=1), _term("bool", value=1))
                            else:
                                raise
                        finally:
                            for _ in req_bool_terms:
                                self.active_facts.pop()
                    for req_prop in reversed(req_props):
                        result = self.pi(req_prop, result)
                else:
                    res_node = self.node(node["result"])
                    self._prepare_callable_prophecy_context(parameters, param_vars, res_node)
                    self._prophecy_return_depth += 1
                    try:
                        result = self.type(res_node, environment)
                    finally:
                        self._prophecy_return_depth -= 1
                    raw_body = node["value"] if kind == "definition" else node["body"]
                    if raw_body is None:
                        raise self.fail("unsupported", "abstract callable signatures have no emitted implementation", node)
                    body_node = self.node(raw_body)
                    if kind == "definition":
                        body_node = definition_expression(body_node)
                measure_node = self._unwrap_group(self.node(decreases_clauses[0]["value"])) if decreases_clauses else None
                named = (environment.get(self.name(measure_node["name"]))
                         if measure_node is not None and measure_node["kind"] == "name" else None)
                if (measure_node is not None and kind in {"theorem", "lemma"} and not is_post_env_theorem
                        and not (named and named.term in param_vars and self._structural_family(named.type))):
                    saved_measure_facts = len(self.active_facts)
                    self.active_facts.extend(req_bool_terms)
                    try:
                        components = self.nodes(measure_node["values"]) if measure_node["kind"] == "tuple" else [measure_node]
                        if len(components) > 4:
                            raise self.fail("limit", "proof induction supports at most four natural measures", measure_node)
                        measures = tuple(self.check(component, _NAT, environment) for component in components)
                    finally:
                        del self.active_facts[saved_measure_facts:]
                    induction = _NatInduction(measures, tuple(self.fresh(_NAT) for _ in measures))
                elif measure_node is not None:
                    dec_val = measure_node
                    if dec_val["kind"] != "name":
                        raise self.fail("type", "decreases clause must name a structural parameter", dec_val)
                    dec_param_name = self.name(dec_val["name"])
                    matched_idx: int | None = None
                    for p_idx, p_node in enumerate(parameters):
                        if p_node["name"] is not None and self.name(p_node["name"]) == dec_param_name:
                            matched_idx = p_idx
                            break
                    if matched_idx is None:
                        if dec_param_name in environment or dec_param_name in self.globals:
                            raise self.fail(
                                "type",
                                f"decreases clause '{dec_param_name}' must name a value parameter",
                                dec_val,
                            )
                        raise self.fail("name", f"unknown parameter '{dec_param_name}' in decreases clause", dec_val)
                    p_var = param_vars[matched_idx]
                    domain = self.types[cast("int", p_var.value)]
                    if self.whnf(domain) != _NAT and not self._structural_family(domain):
                        raise self.fail(
                            "type",
                            f"decreases parameter '{dec_param_name}' must have type Nat or an unindexed inductive type",
                            dec_val,
                        )
                    candidates = [(matched_idx, cast("int", p_var.value))]
                else:
                    candidates = self._structural_candidates(param_vars)
                signature = self.wrap("pi", variables, result)
                recursive_type = induction.hypothesis(self, variables, result) if induction else signature
                self_var = self.fresh(recursive_type)
                self_binding = _Binding(self_var, recursive_type, len(generics))
                param_ids = tuple(cast("int", v.value) for v in [*generic_vars, *param_vars])
                if call_requirements:
                    self.var_preconditions[cast("int", self_var.value)] = [(param_ids, req) for req in call_requirements]
                    if clause_observer.get() is not None:
                        self.precondition_sites[self_var.value] = requires_clauses
                body_env = dict(environment)
                if name not in body_env:
                    body_env[name] = self_binding
                self.current_rec_var = self_var
                self.current_induction = induction
                self.current_rec_name = name
                self.current_rec_generics = list(generic_vars)
                self.current_rec_params = list(param_vars)
                self.current_rec_witnesses = list(witness_vars)
                self.current_rec_candidates = candidates
                self.smaller_vars = {p_var_id: set() for _, p_var_id in candidates}
                self.current_return_type = result
                entry_body_facts = [*req_bool_terms, *self._fact_bool_terms((), environment)]
                saved_body_facts = list(self.active_facts)
                self.active_facts.extend(entry_body_facts)
                self.used_domain_solver_in_proof = False
                self.final_theorem_facts = ()
                self.in_executable_function = kind == "function"
                self.runtime_writes.clear()
                self.runtime_reads.clear()
                self.unread_loan_sites.clear()
                self.unread_loan_applications.clear()
                self.result_bindings.clear()
                if kind in {"function", "definition"}:
                    self.body_effect_invocations = body_invocations
                prev_effect_calls = self.active_effect_calls
                prev_forbidden_rules = self.active_forbidden_rules
                if effects_clauses:
                    self.active_effect_calls = set(declared_effect_calls)
                    self.active_forbidden_rules = parsed_effects.forbid_rules
                    self.current_rec_effects = parsed_effects
                self.inferred_effect_calls = declared_effect_calls if infer_effects or summarize_definition else None
                if infer_effects or summarize_definition:
                    self.inferred_effect_parameters = {
                        cast("int", p.value) for p in param_vars
                        if cast("int", p.value) in self.parameter_names
                    }
                    self.definition_effects_closed = True
                try:
                    if is_post_env_theorem:
                        self.in_post_env_theorem = True
                        try:
                            req_fact_bindings = tuple(_Binding(self.fresh(rp), rp) for rp in req_props)
                            self.block(body_node, body_env, None, facts=req_fact_bindings)
                        finally:
                            self.in_post_env_theorem = False
                        post_env = dict(self.final_ref_bindings)
                        post_env_binders = [*variables, *(binding.term for binding in req_fact_bindings)]
                        post_env_facts = [
                            *self.active_facts,
                            *self.final_return_facts,
                            *self._fact_bool_terms(self.final_theorem_facts, post_env),
                        ]
                        self.post_env = dict(post_env)
                        try:
                            for ens_contract in ensures_clauses:
                                self.reset_budget()
                                ens_prop = self.proposition(self.node(ens_contract["value"]), post_env)
                                try:
                                    self._prove_proposition(
                                        ens_prop,
                                        post_env,
                                        self.final_theorem_facts,
                                        ens_contract,
                                        allow_refl=False,
                                        include_env=False,
                                    )
                                except HoldFastError:
                                    self.reset_budget()
                                    if not self._entailed_by_theorem_facts(ens_prop, post_env):
                                        raise self.fail(
                                            "type", "could not discharge theorem postcondition", ens_contract
                                        ) from None
                                self.reset_budget()
                                saved_ens_p = self.snapshot_metas()
                                ens_proof: _Term | None = None
                                try:
                                    ens_proof = self._prove_proposition(
                                        ens_prop,
                                        post_env,
                                        req_fact_bindings,
                                        ens_contract,
                                        allow_refl=True,
                                        include_env=False,
                                    )
                                except HoldFastError:
                                    self.restore_metas(saved_ens_p)
                                self.reset_budget()
                                post_env_obligations.append((ens_prop, ens_proof, ens_contract))
                        finally:
                            self.post_env = {}
                        body = _apps(_constant("Refl"), _BOOL, _term("bool", value=1))
                    elif induction is not None:
                        body = induction.step(self, body_node, result, body_env)
                    else:
                        body = self.check(body_node, result, body_env)
                        if self.in_executable_function and body_node["kind"] == "expression_body" and self.last_call_updates:
                            self.final_ref_bindings = dict(body_env)
                            self._consume_call_updates(self.final_ref_bindings, body_node)
                    if self._has_unapplied_rec_var(body, cast("int", self_var.value)):
                        raise self.fail("type", f"recursive reference to '{name}' must be a direct call", body_node)
                    is_recursive = self.current_rec_used
                    if is_recursive:
                        candidates = list(self.current_rec_candidates)
                        self.recursive_declarations.add(cast("list[int]", node["span"])[0])
                    elif decreases_clauses:
                        report(self, "HOLDFAST130", decreases_clauses[0],
                               "nonrecursive declaration does not need a decreases clause")
                    if kind in {"definition", "function"}:
                        if self._term_contains_restored_view(body):
                            raise self.fail(
                                "type",
                                "cannot return a view borrowed from a span that was already restored",
                                body_node,
                            )
                        if self.uninitialized_out_params:
                            uninit_name = min(self.uninitialized_out_params)
                            raise self.fail(
                                "type",
                                f"out parameter '{uninit_name}' is not initialized on all exit paths",
                                body_node,
                            )
                        if summarize_definition:
                            summarize_definition = self.definition_effects_closed
                        if infer_effects or summarize_definition:
                            declared_effect_reads, declared_effect_writes = self._memory_footprint(
                                parameters, ref_param_names, body_node, body,
                            )
                        elif effects_clauses:
                            self._verify_closed_effects(
                                effects_clauses[0],
                                parameters,
                                ref_param_names,
                                declared_effect_reads,
                                declared_effect_writes,
                                body_node,
                                body,
                                lint_public="public" in modifiers,
                                forbid_reads=parsed_effects.forbid_reads,
                                forbid_writes=parsed_effects.forbid_writes,
                            )
                        elif kind == "function" and (ref_param_names or self.readonly_in_params):
                            reads, writes = self._memory_footprint(parameters, ref_param_names, body_node, body)
                            if reads or writes:
                                self.static_effect_sites.append(body_node)
                        for pname in ref_param_names:
                            if pname in self.final_ref_bindings:
                                fin_b = self.final_ref_bindings[pname]
                                fin_head, fin_targs = self.spine(self.whnf(fin_b.type))
                                if (
                                    fin_head.kind == "const"
                                    and isinstance(fin_head.value, str)
                                    and fin_head.value in self.records_by_type
                                ):
                                    rinfo = self.records_by_type[fin_head.value]
                                    self._check_record_invariants(
                                        rinfo, fin_targs, fin_b.term, self.final_ref_bindings, body_node
                                    )
                        self._check_callable_loans(node, result_type=result)
                        if kind == "function":
                            lint_local_modes(self, body_node)
                            if "private" in modifiers:
                                lint_private_refs(
                                    self, node, parameters, body_node, self.runtime_writes | declared_effect_writes,
                                )
                finally:
                    self.active_effect_calls = prev_effect_calls
                    self.active_forbidden_rules = prev_forbidden_rules
                    self.inferred_effect_calls = None
                    self.inferred_effect_parameters = None
                    self.in_executable_function = False
                    self.body_effect_invocations = None
                    self.active_facts = saved_body_facts
                    self.current_rec_var = None
                    self.current_induction = None
                    self.current_rec_effects = None
                    self.current_rec_name = None
                    self.current_rec_generics = []
                    self.current_rec_params = []
                    self.current_rec_witnesses = []
                    self.current_rec_candidates = []
                    self.current_rec_used = False
                    self.smaller_vars = {}
                    self.current_return_type = None
            emitted = f"{self.emission_prefix}_d{len(self.output)}_{name}"
            if kind == "function":
                self.checked_resource_consumers.add(emitted)
                self.runtime_signatures[cast("list[int]", node["span"])[0]] = RuntimeSignature(
                    name,
                    tuple((pname, self._runtime_representation(environment[pname].type))
                          for parameter in parameters if parameter["name"] is not None
                          for pname in (self.name(parameter["name"]),)),
                    self._runtime_representation(result),
                )
            if kind in {"function", "definition", "property"}:
                phase_body = self.node(node["value"]) if kind == "property" else body_node
                self._classify_phase(emitted, phase_body, executable=kind == "function")
            if kind in {"definition", "function", "theorem", "lemma"}:
                self.callable_source_names[emitted] = name
                self.callable_effect_arities[emitted] = max(1, len(parameters))
                self.declaration_sites[emitted] = cast("list[int]", node["span"])[0]
                if kind in {"definition", "function"} and loans._is_scalar_value_type(node.get("result")):
                    self.scalar_callables.add(emitted)
                if effects_clauses or infer_effects or summarize_definition:
                    self._save_effect_invocations(emitted, body_invocations, param_vars,
                                                  parsed_effects.calls if effects_clauses else set())
                    self.callable_has_effects.add(emitted)
                    self.callable_effect_reads[emitted] = {
                        i for i, p in enumerate(parameters) if p["name"] and self.name(p["name"]) in declared_effect_reads
                    }
                    named_calls, callback_positions = self._split_effect_calls(declared_effect_calls, parameters, environment)
                    self.callable_callback_effects[emitted] = callback_positions
                    self.callable_effect_calls[emitted] = named_calls
                    self.callable_effect_writes[emitted] = {
                        i for i, p in enumerate(parameters) if p["name"] and self.name(p["name"]) in declared_effect_writes
                    }
                elif kind in {"definition", "function"}:
                    self.untracked_effect_functions.add(emitted)
            if kind in {"theorem", "lemma"} and is_post_env_theorem:
                if not post_env_obligations:
                    raise self.fail("type", "a theorem over mutated parameters requires an ensures clause", node)
                first_prop, first_proof, first_contract = post_env_obligations[0]
                bound_ids = {cast("int", v.value) for v in post_env_binders}
                if (
                    first_proof is not None
                    and self.free(first_prop) <= bound_ids
                    and self.free(first_proof) <= bound_ids
                ):
                    signature = self.wrap("pi", post_env_binders, first_prop)
                    definition = self.wrap("lam", post_env_binders, first_proof)
                    result = signature
                else:
                    signature, generalized = self._solver_statement(post_env_binders, first_prop, post_env_facts)
                    reason = "theorem over mutated parameters discharged by the untrusted solver"
                    if generalized:
                        reason = f"{reason}; generalized over elaboration-local state with its facts"
                    definition = self._emit_solver_trusted(emitted, signature, first_contract, reason, len(generics))
                    result = signature
            elif kind in {"theorem", "lemma"} and self.used_domain_solver_in_proof:
                definition = self._emit_solver_trusted(
                    emitted, signature, node, "theorem proof step discharged by the untrusted solver", len(generics)
                )
            elif induction is not None and self_var is not None:
                definition = induction.proof(self, variables, result, self_var, body)
            else:
                lam_body = self.wrap("lam", variables, body)
                if is_recursive and self_var is not None:
                    struct_p_idx, struct_var_id = candidates[0]
                    struct_arity_index = len(generics) + struct_p_idx
                    definition = _term(
                        "fix",
                        signature,
                        lam_body,
                        _term("nat", value=struct_var_id),
                        _term("nat", value=struct_arity_index),
                        value=self_var.value,
                    )
                else:
                    definition = lam_body
            self.site = node
            signature = self.complete(signature)
            definition = self.complete(definition)
            for index in range(first_meta, len(self.metas)):
                self.complete(_term("meta", value=index))
                self.complete(self.metas[index].type)
            if is_recursive and self_var is not None:
                self.fix_names[cast("int", self_var.value)] = emitted
            if definition.kind == "const" and str(definition.value).startswith("holdfast_solver_"):
                # The axiom carries the statement; the export's type is inferred from it.
                self.output.append(f"Definition {emitted} :=\n  {self.render(definition)}.")
            else:
                self.output.append(f"Definition {emitted} : {self.render(signature)} :=\n  {self.render(definition)}.")
            if aggregate_initializer is not None:
                self.output[-1] += (f"\nDefinition {emitted}_freeze : @eq {self.render(signature)} "
                                    f"{self.render(aggregate_initializer)} {emitted} := eq_refl.")
            binding = _Binding(_constant(emitted), signature, len(generics), constant=kind == "constant")
            self.globals[name] = binding
            if self.navigation is not None:
                self.navigation.declare(self.module_name, node["name"], str(kind), binding=emitted, emitted=emitted)
            # Generated references never become names in the source namespace.
            self.constants[emitted] = binding
            self.definitions[emitted] = definition
            if (kind == "definition" and len(generics) == 3 and len(parameters) == 2
                    and all(g["mode"] == "type" for g in generics)
                    and all(self._parameter_mode(cast("int", v.value)) is None and v.value not in self.ghost_parameters
                            for v in param_vars)
                    and self._maps_error(definition, variables)):
                self.error_mappers.add(emitted)
            if (kind == "function" and generics and not is_recursive
                    and self._forwards_verdicts(body, param_vars)):
                self.verdict_relays.add(emitted)
            sealed = kind == "function" and "const" not in modifiers
            if sealed:
                self.sealed_bodies.add(emitted)
                if not is_recursive:
                    self._record_returned_span_slices(emitted, variables, result, body)
            for post_idx, (post_prop, post_proof, post_contract) in enumerate(post_env_obligations[1:], start=1):
                self._emit_obligation(
                    f"{emitted}_ensures_{post_idx}",
                    post_env_binders,
                    post_prop,
                    post_proof,
                    post_contract,
                    "theorem over mutated parameters discharged by the untrusted solver",
                    len(generics),
                    post_env_facts,
                )
            if kind in {"definition", "function"}:
                self._record_callable_region_signature(
                    emitted, node, raw_generics, parameters, param_vars, self.node(node["result"])
                )
            self.in_callable_signature_kind = prev_sig_kind
            if where_iface_constraints:
                base_param_ids = tuple(cast("int", v.value) for v in [*generic_vars, *param_vars])
                self.callable_where_constraints[emitted] = (
                    base_param_ids,
                    tuple((wi.name, wt) for wi, wt, _ in where_iface_constraints),
                )
            if ref_param_names and kind in {"definition", "function"}:
                base_param_ids = tuple(cast("int", v.value) for v in [*generic_vars, *param_vars])
                all_var_ids = {cast("int", v.value) for v in [*generic_vars, *param_vars]}
                idx_to_term: dict[int, _Term] = {}
                for p_idx, p_node in enumerate(parameters):
                    if p_node["name"] is not None:
                        pname = self.name(p_node["name"])
                        if pname in ref_param_names and pname in self.final_ref_bindings:
                            fin_t = self.final_ref_bindings[pname].term
                            if self.free(fin_t) <= all_var_ids:
                                idx_to_term[p_idx] = fin_t
                exported_updates: dict[int, _Term] = {}
                for p_idx, fin_t in list(idx_to_term.items()):
                    pname = self.name(parameters[p_idx]["name"])
                    post_name = f"{emitted}_post_{pname}"
                    post_type = self.final_ref_bindings[pname].type
                    post_sig = self.wrap("pi", variables, post_type)
                    post_def = self.wrap("lam", variables, fin_t)
                    self.complete(post_sig)
                    self.complete(post_def)
                    # The kernel image of the callable's effect on this writable loan.
                    self.output.append(f"Definition {post_name} : {self.render(post_sig)} :=\n  {self.render(post_def)}.")
                    self.constants[post_name] = _Binding(_constant(post_name), post_sig, len(generics))
                    self.definitions[post_name] = post_def
                    post_call = _apps(_constant(post_name), *variables)
                    post_state_images.append((fin_t, post_call))
                    named_updates[pname] = _Binding(post_call, post_type)
                    if sealed:
                        self.sealed_bodies.add(post_name)
                        if not witness_vars:
                            exported_updates[p_idx] = post_call
                    if (
                        not witness_vars
                        and pname not in self.out_param_names
                        and self.whnf(post_type) == _app(_constant("Span"), _U8)
                    ):
                        idx_to_term[p_idx] = post_call
                if sealed:
                    self.sealed_updates[emitted] = (base_param_ids, exported_updates)
                if idx_to_term:
                    self.callable_ref_updates[emitted] = (base_param_ids, idx_to_term)
            if kind in {"theorem", "lemma"} and len(ensures_clauses) > 1 and not is_post_env_theorem:
                init_candidates = candidates if decreases_clauses else self._structural_candidates(param_vars)
                for ens_idx, ens_contract in enumerate(ensures_clauses[1:], start=1):
                    self.reset_budget()
                    extra_first_meta = len(self.metas)
                    self.active_facts.extend(req_bool_terms)
                    try:
                        extra_res = self.proposition(self.node(ens_contract["value"]), environment)
                        proof_ensures.append((ens_contract, extra_res))
                    finally:
                        for _ in req_bool_terms:
                            self.active_facts.pop()
                    for req_prop in reversed(req_props):
                        extra_res = self.pi(req_prop, extra_res)
                    extra_sig = self.wrap("pi", variables, extra_res)
                    extra_recursive_type = induction.hypothesis(self, variables, extra_res) if induction else extra_sig
                    extra_self_var = self.fresh(extra_recursive_type)
                    extra_self_binding = _Binding(extra_self_var, extra_recursive_type, len(generics))
                    extra_body_env = dict(environment)
                    if name not in extra_body_env:
                        extra_body_env[name] = extra_self_binding
                    self.current_rec_var = extra_self_var
                    self.current_induction = induction
                    self.current_rec_name = name
                    self.current_rec_generics = list(generic_vars)
                    self.current_rec_params = list(param_vars)
                    self.current_rec_witnesses = list(witness_vars)
                    self.current_rec_candidates = list(init_candidates)
                    self.smaller_vars = {p_var_id: set() for _, p_var_id in init_candidates}
                    self.current_return_type = extra_res
                    saved_extra_facts = list(self.active_facts)
                    self.active_facts.extend(entry_body_facts)
                    self.used_domain_solver_in_proof = cast("bool", False)
                    self.final_theorem_facts = ()
                    try:
                        extra_body = (induction.step(self, body_node, extra_res, extra_body_env) if induction
                                      else self.check(body_node, extra_res, extra_body_env))
                        if self._has_unapplied_rec_var(extra_body, cast("int", extra_self_var.value)):
                            raise self.fail("type", f"recursive reference to '{name}' must be a direct call", body_node)
                        extra_is_rec = self.current_rec_used
                        extra_cands = list(self.current_rec_candidates) if extra_is_rec else []
                    finally:
                        self.active_facts = saved_extra_facts
                        self.current_rec_var = None
                        self.current_induction = None
                        self.current_rec_name = None
                        self.current_rec_generics = []
                        self.current_rec_params = []
                        self.current_rec_witnesses = []
                        self.current_rec_candidates = []
                        self.current_rec_used = False
                        self.smaller_vars = {}
                        self.current_return_type = None
                    if self.used_domain_solver_in_proof:
                        extra_def = self._emit_solver_trusted(
                            f"{emitted}_ensures_{ens_idx}",
                            extra_sig,
                            ens_contract,
                            "theorem proof step discharged by the untrusted solver",
                            len(generics),
                        )
                    elif induction is not None:
                        extra_def = induction.proof(self, variables, extra_res, extra_self_var, extra_body)
                    else:
                        extra_lam = self.wrap("lam", variables, extra_body)
                        if extra_is_rec:
                            struct_p_idx, struct_var_id = extra_cands[0]
                            struct_arity_index = len(generics) + struct_p_idx
                            extra_def = _term(
                                "fix",
                                extra_sig,
                                extra_lam,
                                _term("nat", value=struct_var_id),
                                _term("nat", value=struct_arity_index),
                                value=extra_self_var.value,
                            )
                        else:
                            extra_def = extra_lam
                    self.site = ens_contract
                    self.complete(extra_sig)
                    self.complete(extra_def)
                    for index in range(extra_first_meta, len(self.metas)):
                        self.complete(_term("meta", value=index))
                        self.complete(self.metas[index].type)
                    extra_emitted = f"{emitted}_ensures_{ens_idx}"
                    if extra_is_rec:
                        self.fix_names[cast("int", extra_self_var.value)] = extra_emitted
                    self.output.append(
                        f"Definition {extra_emitted} : {self.render(extra_sig)} :=\n  {self.render(extra_def)}."
                    )
                    self.constants[extra_emitted] = _Binding(_constant(extra_emitted), extra_sig, len(generics))
                    self.definitions[extra_emitted] = extra_def
            if proof_ensures:
                self._lint_contracts(
                    "ensures", proof_ensures, type_facts=tuple(input_props),
                    entry_facts=tuple(zip(requires_clauses, req_props[len(input_props):], strict=True)),
                )
            if call_requirements and self_var is not None:
                self.callable_preconditions[emitted] = self.var_preconditions[cast("int", self_var.value)]
                if clause_observer.get() is not None:
                    self.precondition_sites[emitted] = requires_clauses
            span_u8 = _app(_constant("Span"), _U8)
            auto_restores_params: list[tuple[str, Node]] = []
            restored_properties: dict[str, frozenset[str]] = {}
            if kind in {"definition", "function"}:
                for p_node in parameters:
                    if p_node["name"] is not None:
                        pname = self.name(p_node["name"])
                        if pname in ref_param_names and pname in environment:
                            p_ty_w = self.whnf(environment[pname].type)
                            p_head, p_args = self.spine(p_ty_w)
                            if p_ty_w == span_u8 or (p_head == _constant("Slots") and len(p_args) == 2):
                                auto_restores_params.append((pname, p_node))
                                if pname != "result" and pname not in self.out_param_names:
                                    restored_properties[pname] = (
                                        _RESTORED_SPAN_PROPERTIES if p_ty_w == span_u8 else _RESTORED_SLOTS_PROPERTIES
                                    )
            if (ensures_clauses or auto_restores_params) and kind in {"definition", "function"}:
                post_env = dict(environment)
                for pname in ref_param_names:
                    if pname in self.final_ref_bindings:
                        post_env[pname] = self.final_ref_bindings[pname]
                call_term = _apps(_constant(emitted), *variables)
                post_env["result"] = _Binding(call_term, result)
                post_vars = [*variables, *req_vars]
                post_var_ids = {cast("int", v.value) for v in post_vars}
                post_req_facts = tuple(_Binding(rv, self.types[cast("int", rv.value)]) for rv in req_vars)
                saved_post_facts = list(self.active_facts)
                self.active_facts.extend(
                    [
                        *req_bool_terms,
                        *self.final_return_facts,
                        *self._fact_bool_terms((), self.entry_env),
                        *self._fact_bool_terms((), post_env),
                    ]
                )
                # Publish each post-state by name. Folding concrete terms in a
                # statement can rewrite an independent expression with the same
                # value, including the expected result or an unchanged input.
                self.post_env = {**post_env, **named_updates}
                unfold_updates = [(image, value) for value, image in post_state_images]
                try:
                    for next_rest_idx, (target_param_name, p_node) in enumerate(auto_restores_params):
                        self._emit_param_descriptor_restores(
                            emitted=emitted,
                            rest_idx=next_rest_idx,
                            target_param_name=target_param_name,
                            rest_site=p_node,
                            rest_name_site=p_node,
                            environment=environment,
                            ref_param_names=ref_param_names,
                            post_env=post_env,
                            post_vars=post_vars,
                            post_req_facts=post_req_facts if self.imported_postconditions else (),
                            post_var_ids=post_var_ids,
                            call_term=call_term,
                            result=result,
                            generics_count=len(generics),
                            post_state_images=post_state_images,
                        )
                    if effects_clauses and not declared_effect_writes and not declared_effect_calls:
                        lint_read_only_frames(self, ensures_clauses, parameters, environment)
                    sym_post_env = dict(environment)
                    sym_res_var = self.fresh(result)
                    sym_post_env["result"] = _Binding(sym_res_var, result)
                    sym_loan_pairs: list[tuple[int, int]] = []
                    for p_idx, p_node in enumerate(parameters):
                        if p_node["name"] is not None:
                            pname = self.name(p_node["name"])
                            if pname in ref_param_names:
                                p_dom = self.types[cast("int", param_vars[p_idx].value)]
                                sym_lvar = self.fresh(p_dom)
                                sym_post_env[pname] = _Binding(sym_lvar, p_dom)
                                sym_loan_pairs.append((p_idx, cast("int", sym_lvar.value)))
                    base_param_ids = tuple(cast("int", v.value) for v in [*generic_vars, *param_vars])
                    checked_ensures: list[tuple[Node, _Term]] = []
                    earlier: list[_Term] = []
                    symbolic_earlier: list[_Term] = []
                    for ens_idx, ens_contract in enumerate(ensures_clauses):
                        self.reset_budget()
                        ens_val_node = self.node(ens_contract["value"])
                        with self._clause_facts(earlier):
                            statement = self.asserted_proposition(ens_val_node, self.post_env)
                        ens_prop = self._replace_images(statement, unfold_updates)
                        ens_proof: _Term | None
                        try:
                            search = self.search_folds.get(body) if self.search_folds else None
                            ens_proof = search.prove(self, ens_prop, call_term) if search is not None else None
                            if ens_proof is None and ens_prop.kind == "pi" and result == _BOOL:
                                ens_proof = pair_proof(self, ens_prop, call_term, body, post_state_images)
                            goal = ens_prop
                            if ens_proof is None and self.imported_postconditions:
                                # Expose a forwarding call without opening the imported implementation.
                                callee, _ = self.spine(body)
                                if (callee.kind == "const" and callee.value in self.imported_postconditions
                                        and self.convertible(call_term, body)):
                                    goal = self._replace_images(ens_prop, [(call_term, body)])
                            if ens_proof is None:
                                ens_proof = self._prove_proposition(goal, post_env, post_req_facts, ens_contract)
                        except HoldFastError as error:
                            self.reset_budget()
                            peeled_prop = ens_prop
                            peeled_env = dict(post_env)
                            peeled_facts: list[_Term] = []
                            while self.whnf(peeled_prop).kind == "pi":
                                pw = self.whnf(peeled_prop)
                                pid = cast("int", pw.value)
                                if pid in self.nullary_parameters:
                                    break
                                pdom = pw.args[0]
                                pvar = self.fresh(pdom)
                                if pid in self.parameter_names:
                                    pname = self.parameter_names[pid]
                                    self.parameter_names[cast("int", pvar.value)] = pname
                                    self.bind_local(peeled_env, pname, _Binding(pvar, pdom))
                                if self._is_prop_type(pdom):
                                    peeled_facts.extend(
                                        self._fact_bool_terms((_Binding(pvar, pdom),), peeled_env)
                                    )
                                peeled_prop = self.substitute(pw.args[1], pid, pvar)
                            self.active_facts.extend(peeled_facts)
                            try:
                                proved_alt = self._prove_extracted_equality_with_domain_solver(
                                    peeled_prop, peeled_env
                                )
                            finally:
                                for _ in peeled_facts:
                                    self.active_facts.pop()
                            if not proved_alt:
                                self.reset_budget()
                                proved_alt = self._prove_bool_expr_with_domain_solver(ens_val_node, post_env)
                            if not proved_alt:
                                observe_clause(self, error, "postcondition", ens_contract, ens_prop, post_env,
                                               extra=(*earlier, *(f.type for f in post_req_facts)))
                                raise
                            ens_proof = None
                        self._emit_obligation(
                            f"{emitted}_ensures_{ens_idx}",
                            post_vars,
                            statement,
                            ens_proof,
                            ens_contract,
                            "postcondition discharged by the untrusted solver",
                            len(generics),
                            [*self.active_facts, *self._fact_bool_terms((), post_env)],
                            post_state_images,
                        )
                        earlier.extend(self._fact_bool_terms((_Binding(_term("unit"), ens_prop),), {}))
                        self.reset_budget()
                        saved_sym_m = self.snapshot_metas()
                        try:
                            with self._clause_facts(symbolic_earlier):
                                sym_eb = self.expression(ens_val_node, sym_post_env)
                            if self.whnf(sym_eb.type) == _BOOL:
                                checked_term = self.complete(sym_eb.term)
                                symbolic_earlier.append(checked_term)
                                self.callable_ensures.setdefault(emitted, []).append(
                                    (
                                        base_param_ids,
                                        tuple(sym_loan_pairs),
                                        cast("int", sym_res_var.value),
                                        checked_term,
                                    )
                                )
                                checked_ensures.append((ens_contract, checked_term))
                        except HoldFastError:
                            self.restore_metas(saved_sym_m)
                        if not sym_loan_pairs and (not checked_ensures or checked_ensures[-1][0] is not ens_contract):
                            checked_ensures.append((ens_contract, ens_prop))
                    if ensures_clauses:
                        self._lint_descriptor_contracts(
                            requires_clauses, ensures_clauses, restored_properties, ref_param_names,
                        )
                    if "result" not in ref_param_names:
                        self._lint_contracts(
                            "ensures", checked_ensures,
                            entry_facts=tuple(zip(requires_clauses, call_requirements, strict=True)),
                            type_inputs=(sym_res_var, *(binding.term for name, binding in sym_post_env.items()
                                                       if name in ref_param_names), *param_vars),
                            result_image=(call_term, sym_res_var) if not sym_loan_pairs else None,
                        )
                finally:
                    self.post_env = {}
                    self.active_facts = saved_post_facts
            declared_vars = (generic_vars + param_vars)[:len(generics) + len(parameters)]
            if any(generic.get("mode") == "ghost" for generic in generics) or any(
                var.value in self.ghost_parameters for var in declared_vars
            ):
                ghost_parameters(self, node, [*generics, *parameters], declared_vars, set().union(*(
                    self.free(term) for term in (
                        body, result, *req_props, *call_requirements,
                        *(self.types[cast("int", var.value)] for var in variables),
                    )
                )))
        finally:
            for wk in active_where_keys:
                self.active_interface_witnesses.pop(wk, None)
                self.active_interface_ensures.pop(wk, None)
            self.out_param_names.clear()
            self.uninitialized_out_params.clear()
            self.last_call_updates.clear()

    def _lint_descriptor_contracts(
        self: _Elaborator, requires: list[Node], ensures: list[Node],
        properties: dict[str, frozenset[str]], ref_params: set[str],
    ) -> None:
        shared: set[str] = set()
        stable_scalars: set[str] = set()
        span_byte = _app(_constant("Span"), _U8)
        for name, binding in self.entry_env.items():
            if name in ref_params or name in self.out_param_names:
                continue
            body_type = self.whnf(binding.type)
            if body_type in {_NAT, _BOOL, _CHAR} or self._int_spec(body_type) is not None:
                stable_scalars.add(name)
            if name in self.readonly_in_params:
                head, args = self.spine(body_type)
                if body_type == span_byte or (head == _constant("Slots") and len(args) == 2):
                    shared.add(name)
                    properties[name] = _RESTORED_SPAN_PROPERTIES if body_type == span_byte else _RESTORED_SLOTS_PROPERTIES
        DescriptorContractLints(self, properties, frozenset(stable_scalars), frozenset(shared)).lint(
            requires, ensures,
        )

    def _emit_param_descriptor_restores(
        self: _Elaborator,
        *,
        emitted: str,
        rest_idx: int,
        target_param_name: str,
        rest_site: Node,
        rest_name_site: Node,
        environment: dict[str, _Binding],
        ref_param_names: set[str],
        post_env: dict[str, _Binding],
        post_vars: list[_Term],
        post_req_facts: tuple[_Binding, ...],
        post_var_ids: set[int],
        call_term: _Term,
        result: _Term,
        generics_count: int,
        post_state_images: list[tuple[_Term, _Term]],
    ) -> None:
        span_u8 = _app(_constant("Span"), _U8)
        param_b = environment[target_param_name]
        param_ty_w = self.whnf(param_b.type)
        p_head, p_args = self.spine(param_ty_w)
        final = self.final_ref_bindings.get(target_param_name) if target_param_name in ref_param_names else None
        final_term = final.term if final is not None and self.free(final.term) <= post_var_ids else None
        restored = self.post_env[target_param_name].term if final_term is not None else None
        if final_term is None or final_term == param_b.term:
            if self.whnf(result) == param_ty_w:
                restored = call_term
            else:
                result_head, _ = self.spine(self.whnf(result))
                record = self.records_by_type.get(str(result_head.value)) if result_head.kind == "const" else None
                if record is not None:
                    candidates: list[_Term] = []
                    for field in record.fields:
                        projection = self._project_member(post_env["result"], field.name, rest_site, post_env)
                        if (self.whnf(projection.type) == param_ty_w
                                and self._root_span(self.specialize(projection.term)) == param_b.term):
                            candidates.append(projection.term)
                    if candidates:
                        restored = candidates[0] if len(candidates) == 1 else None
        if self._is_readonly_span(param_b.term):
            raise self.fail("type", f"restores parameter '{target_param_name}' cannot be a read-only 'in' borrow", rest_name_site)
        if restored is None:
            raise self.fail("type", f"cannot identify a unique restored descriptor for '{target_param_name}'; "
                            "specify its restoration predicate on the result explicitly", rest_site)
        unfold_updates = [(image, value) for value, image in post_state_images]
        if param_ty_w == span_u8:
            for field_tag, eq_ty in _RESTORED_SPAN_FIELDS:
                self.reset_budget()
                lhs_f = _apps(_constant(f"Span_{field_tag}"), _U8, restored)
                rhs_f = _apps(_constant(f"Span_{field_tag}"), _U8, param_b.term)
                rest_prop = _apps(_constant("Eq"), eq_ty, lhs_f, rhs_f)
                goal = self._replace_images(rest_prop, unfold_updates)
                rest_proof = self._prove_proposition(goal, post_env, post_req_facts, rest_site)
                self._emit_obligation(
                    f"{emitted}_restores_{rest_idx}_{field_tag}",
                    post_vars,
                    rest_prop,
                    rest_proof,
                    rest_site,
                    "descriptor preservation discharged by the untrusted solver",
                    generics_count,
                    list(self.active_facts),
                    post_state_images,
                )
        elif p_head == _constant("Slots") and len(p_args) == 2:
            elem_t, cap_t = p_args
            for field_tag, eq_ty in _RESTORED_SLOTS_FIELDS:
                self.reset_budget()
                if field_tag == "Capacity":
                    lhs_f = cap_t
                    rhs_f = cap_t
                else:
                    lhs_f = _apps(_constant(f"Slots_{field_tag}"), elem_t, cap_t, restored)
                    rhs_f = _apps(_constant(f"Slots_{field_tag}"), elem_t, cap_t, param_b.term)
                rest_prop = _apps(_constant("Eq"), eq_ty, lhs_f, rhs_f)
                goal = self._replace_images(rest_prop, unfold_updates)
                rest_proof = self._prove_proposition(goal, post_env, post_req_facts, rest_site)
                self._emit_obligation(
                    f"{emitted}_restores_{rest_idx}_{field_tag}",
                    post_vars,
                    rest_prop,
                    rest_proof,
                    rest_site,
                    "descriptor preservation discharged by the untrusted solver",
                    generics_count,
                    list(self.active_facts),
                    post_state_images,
                )
        else:
            raise self.fail(
                "type",
                f"restores parameter '{target_param_name}' must have type Span<byte> or Slots<T, capacity>",
                rest_name_site,
            )

    def render(self: _Elaborator, term: _Term) -> str:
        memo: dict[int, tuple[_Term, str]] = {}

        def go(node: _Term) -> str:
            if node.kind == "raw":
                return str(node.value)
            tid = id(node)
            cached = memo.get(tid)
            if cached is not None and cached[0] is node:
                return cached[1]
            self.tick()
            resolved = self.resolve(node)
            kind = resolved.kind
            if kind == "raw":
                out = str(resolved.value)
            elif kind == "sort":
                out = "Prop" if resolved.value == -1 else f"Type@{{holdfast_u{resolved.value}}}"
            elif kind == "var":
                out = f"holdfast_v{resolved.value}"
            elif kind == "const":
                name = cast("str", resolved.value)
                if name in _GALLINA:
                    out = _GALLINA[name]
                elif name in self.definitions or name in self.constants:
                    out = name
                else:
                    raise self.fail("protocol", "unmapped internal constant")
            elif kind == "nat":
                out = f"({resolved.value} : Corelib.Init.Datatypes.nat)"
            elif kind == "char":
                out = f"(holdfast_mk_char ({resolved.value} : Corelib.Init.Datatypes.nat))"
            elif kind == "int":
                spec = cast("_IntSpec", self._int_spec(resolved.args[0]))
                int_val = cast("int", resolved.value)
                unsigned = int_val & ((1 << spec.bits) - 1)
                bits_term = "holdfast_bnil"
                for nib_idx in range(0, spec.bits, 4):
                    nib = (unsigned >> nib_idx) & 0xF
                    bits_term = f"(holdfast_x{nib:x} {bits_term})"
                out = f"(@holdfast_mk_int ({spec.tag} : Corelib.Init.Datatypes.nat) {bits_term})"
            elif kind == "bool":
                out = "Corelib.Init.Datatypes.true" if resolved.value else "Corelib.Init.Datatypes.false"
            elif kind == "unit":
                out = "Corelib.Init.Datatypes.tt"
            elif kind == "static":
                value = resolved.args[1] if self.free(resolved) else self.whnf(resolved)
                out = go(value)
            elif kind == "let":
                domain, value, body = resolved.args
                out = f"(let holdfast_v{resolved.value} : {go(domain)} := {go(value)} in {go(body)})"
            elif kind == "fix":
                sig, lam_body, struct_var_term, _ = resolved.args
                binders: list[str] = []
                curr_lam = self.resolve(lam_body)
                curr_sig = self.resolve(sig)
                while curr_lam.kind == "lam" and curr_sig.kind == "pi":
                    domain = curr_lam.args[0]
                    binders.append(f"(holdfast_v{curr_lam.value} : {go(domain)})")
                    curr_lam = self.resolve(curr_lam.args[1])
                    curr_sig = self.resolve(curr_sig.args[1])
                binder_str = " ".join(binders)
                struct_name = f"holdfast_v{struct_var_term.value}"
                out = (
                    f"(fix holdfast_v{resolved.value} {binder_str} {{struct {struct_name}}} : "
                    f"{go(curr_sig)} := {go(curr_lam)})"
                )
            elif kind in {"pi", "lam"}:
                domain, body = resolved.args
                binder = f"holdfast_v{resolved.value} : {go(domain)}"
                out = (f"(forall ({binder}), {go(body)})" if kind == "pi"
                       else f"(fun ({binder}) => {go(body)})")
            elif kind == "app":
                head, arguments = self.spine(resolved)
                rendered_head = go(head)
                if (head.kind == "const" and head.value in {
                    "Span", "Span_Length", "Span_Tag", "Span_PermRead", "Span_CanRead", "Span_Read",
                } and self.resolve(arguments[0]) in _WORD_SPAN_ELEMENTS):
                    self.uses_word_span = True
                    rendered_head = f"holdfast_Word{head.value}"
                prefix = "(@" if (head.kind == "const" and not rendered_head.startswith("(")) else "("
                out = prefix + rendered_head + " " + " ".join(go(value) for value in arguments) + ")"
            elif kind == "prod":
                out = f"(@Corelib.Init.Datatypes.prod {go(resolved.args[0])} {go(resolved.args[1])})"
            elif kind == "pair":
                out = "(@Corelib.Init.Datatypes.pair " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind == "sigT":
                out = f"(@Corelib.Init.Specif.sigT {go(resolved.args[0])} {go(resolved.args[1])})"
            elif kind == "existT":
                out = "(@Corelib.Init.Specif.existT " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind in {"projT1", "projT2"}:
                out = f"(@Corelib.Init.Specif.{kind} " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind in {"ex", "ex_intro", "and", "conj"}:
                out = f"(@Corelib.Init.Logic.{kind} " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind == "sum":
                out = f"(@Corelib.Init.Datatypes.sum {go(resolved.args[0])} {go(resolved.args[1])})"
            elif kind in {"inl", "inr"}:
                out = f"(@Corelib.Init.Datatypes.{kind} " + " ".join(go(value) for value in resolved.args) + ")"
            elif kind == "if":
                _, condition, then_branch, else_branch = resolved.args
                out = f"(if {go(condition)} then {go(then_branch)} else {go(else_branch)})"
            elif kind == "bool_match":
                motive, scrutinee, true_branch, false_branch = resolved.args
                binder = f"holdfast_v{motive.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| Corelib.Init.Datatypes.true => {go(true_branch)} "
                       f"| Corelib.Init.Datatypes.false => {go(false_branch)} end)")
            elif kind == "unit_match":
                motive, scrutinee, body = resolved.args
                binder = f"holdfast_v{motive.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| Corelib.Init.Datatypes.tt => {go(body)} end)")
            elif kind == "pair_match":
                motive, scrutinee, branch = resolved.args
                inner = branch.args[1]
                binder = f"holdfast_v{motive.value}"
                left_binder = f"holdfast_v{branch.value}"
                right_binder = f"holdfast_v{inner.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| @Corelib.Init.Datatypes.pair _ _ {left_binder} {right_binder} => {go(inner.args[1])} end)")
            elif kind == "sigT_match":
                motive, scrutinee, branch = resolved.args
                inner = branch.args[1]
                binder = f"holdfast_v{motive.value}"
                fst_binder = f"holdfast_v{branch.value}"
                snd_binder = f"holdfast_v{inner.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| @Corelib.Init.Specif.existT _ _ {fst_binder} {snd_binder} => {go(inner.args[1])} end)")
            elif kind == "sum_match":
                motive, scrutinee, left_branch, right_branch = resolved.args
                binder = f"holdfast_v{motive.value}"
                left_binder = f"holdfast_v{left_branch.value}"
                right_binder = f"holdfast_v{right_branch.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| @Corelib.Init.Datatypes.inl _ _ {left_binder} => {go(left_branch.args[1])} "
                       f"| @Corelib.Init.Datatypes.inr _ _ {right_binder} => {go(right_branch.args[1])} end)")
            elif kind == "inductive_match":
                motive, scrutinee, *branches = resolved.args
                family = self.inductives_by_type[cast("str", resolved.value)]
                arms: list[str] = []
                for constructor, branch in zip(family.constructors, branches, strict=True):
                    names = ["_"] * len(family.generic_vars)
                    arm = branch
                    for _ in constructor.fields:
                        names.append(f"holdfast_v{arm.value}")
                        arm = arm.args[1]
                    arms.append(f"| @{constructor.ctor_const} {' '.join(names)} => {go(arm)}")
                out = (f"(match {go(scrutinee)} as holdfast_v{motive.value} return {go(motive.args[1])} with "
                       f"{' '.join(arms)} end)")
            elif kind == "nat_match":
                motive, scrutinee, zero_branch, succ_branch = resolved.args
                binder = f"holdfast_v{motive.value}"
                pred_binder = f"holdfast_v{succ_branch.value}"
                out = (f"(match {go(scrutinee)} as {binder} return {go(motive.args[1])} with "
                       f"| Corelib.Init.Datatypes.O => {go(zero_branch)} "
                       f"| Corelib.Init.Datatypes.S {pred_binder} => {go(succ_branch.args[1])} end)")
            elif kind == "nat_index_transport":
                out = "(@Corelib.Init.Logic.eq_rect Corelib.Init.Datatypes.nat " + " ".join(
                    go(value) for value in resolved.args
                ) + ")"
            else:
                raise self.fail("inference", "cannot emit an unresolved term")
            memo[tid] = (node, out)
            return out

        return go(term)

    def _split_and_conjuncts(self: _Elaborator, term: _Term) -> list[_Term]:
        w = self.whnf(term)
        head, args = self.spine(w)
        if head == _constant("&&") and len(args) == 2:
            return [*self._split_and_conjuncts(args[0]), *self._split_and_conjuncts(args[1])]
        return [term]

    def _entailed_by_theorem_facts(
        self: _Elaborator, ens_prop: _Term, _post_env: dict[str, _Binding]
    ) -> bool:
        if not self.final_theorem_facts:
            return False
        prop_eqs: list[tuple[_Term, _Term, _Term]] = []
        bool_conjuncts: list[_Term] = []
        for fact in self.final_theorem_facts:
            saved = self.snapshot_metas()
            if self._try_unify(fact.type, ens_prop):
                return True
            self.restore_metas(saved)
            f_ext = self._extract_equality(fact.type)
            if f_ext is not None:
                f_ty, f_u, f_v = f_ext
                if self.whnf(f_ty) == _BOOL and self.whnf(f_v) == _term("bool", value=1):
                    for c in self._split_and_conjuncts(f_u):
                        bool_conjuncts.append(c)
                        c_w = self.whnf(c)
                        c_h, c_args = self.spine(c_w)
                        if (
                            c_h.kind == "const"
                            and isinstance(c_h.value, str)
                            and (
                                c_h.value in {"eq_nat", "char_eq", "eq_bool"}
                                or c_h.value.startswith("int_eq_")
                            )
                            and len(c_args) == 2
                        ):
                            prop_eqs.append((_UNIT, c_args[0], c_args[1]))
                else:
                    prop_eqs.append((f_ty, f_u, f_v))

        def match_eq(lhs: _Term, rhs: _Term) -> bool:
            lhs_s = self._simplify_span_read_with_facts(lhs, self.active_facts)
            rhs_s = self._simplify_span_read_with_facts(rhs, self.active_facts)
            for _, u, v in prop_eqs:
                u_s = self._simplify_span_read_with_facts(u, self.active_facts)
                v_s = self._simplify_span_read_with_facts(v, self.active_facts)
                for a1, a2 in ((lhs, rhs), (lhs_s, rhs_s)):
                    for b1, b2 in ((u, v), (u_s, v_s)):
                        saved = self.snapshot_metas()
                        if (self._try_unify(a1, b1) and self._try_unify(a2, b2)) or (
                            self._try_unify(a1, b2) and self._try_unify(a2, b1)
                        ):
                            return True
                        self.restore_metas(saved)
            return False

        def match_bool_conjunct(conj: _Term) -> bool:
            for bc in bool_conjuncts:
                saved = self.snapshot_metas()
                if self._try_unify(conj, bc):
                    return True
                self.restore_metas(saved)
            c_w = self.whnf(conj)
            c_h, c_args = self.spine(c_w)
            return (
                c_h.kind == "const"
                and isinstance(c_h.value, str)
                and (
                    c_h.value in {"eq_nat", "char_eq", "eq_bool"}
                    or c_h.value.startswith("int_eq_")
                )
                and len(c_args) == 2
                and match_eq(c_args[0], c_args[1])
            )

        e_ext = self._extract_equality(ens_prop)
        if e_ext is not None:
            e_ty, e_u, e_v = e_ext
            if self.whnf(e_ty) == _BOOL and self.whnf(e_v) == _term("bool", value=1):
                conjs = self._split_and_conjuncts(e_u)
                if conjs and all(match_bool_conjunct(c) for c in conjs):
                    return True
            if match_eq(e_u, e_v):
                return True
        return False

    def _prove_extracted_equality_with_domain_solver(
        self: _Elaborator,
        prop: _Term,
        env: dict[str, _Binding],
        facts: tuple[_Binding, ...] = (),
    ) -> bool:
        extracted = self._extract_equality(prop)
        if extracted is None:
            return False
        eq_ty_w = self.whnf(extracted[0])
        if (
            eq_ty_w == _BOOL
            and self.whnf(extracted[2]) == _term("bool", value=1)
            and self._prove_bool_precondition(extracted[1], env)
        ):
            return True
        if eq_ty_w == _NAT or self._int_spec(eq_ty_w) is not None:
            spec = self._int_spec(eq_ty_w)
            bool_facts = self._expand_bool_facts(
                [*self.active_facts, *self._fact_bool_terms(facts, env)]
            )
            return self._prove_comparison("eq", spec, extracted[1], extracted[2], bool_facts)
        return False

    def _prove_bool_expr_with_domain_solver(
        self: _Elaborator, val_node: Node, env: dict[str, _Binding]
    ) -> bool:
        def _probe() -> bool:
            expr_b = self.expression(val_node, env)
            return self.whnf(expr_b.type) == _BOOL and self._prove_bool_precondition(expr_b.term, env)

        return self.speculative_probe(_probe)
