# SPDX-License-Identifier: Apache-2.0
"""Resolve imports and check module declarations, recursion, loans and resulting contracts."""

from dataclasses import dataclass
from typing import TYPE_CHECKING, cast

from toolchain import loans
from toolchain.ast import HoldFastError
from toolchain.borrow_origins import observe as observe_return_origins
from toolchain.elaborate_descriptor_lints import DescriptorContractLints
from toolchain.elaborate_effects import _ParsedEffects
from toolchain.elaborate_flow_lints import ghost_parameters, report
from toolchain.elaborate_holes import clause_observer, observe_clause
from toolchain.elaborate_pairs import pair_proof
from toolchain.elaborate_resource_lints import (
    lint_local_modes,
    lint_private_refs,
    lint_read_only_frames,
)
from toolchain.elaborate_types import (
    _BOOL,
    _CHAR,
    _NAT,
    _PROP,
    _U8,
    _USIZE,
    Node,
    RuntimeSignature,
    _app,
    _apps,
    _Binding,
    _constant,
    _Term,
    _term,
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
