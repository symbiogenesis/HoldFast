# SPDX-License-Identifier: Apache-2.0
"""Resolve effect clauses, classify phases and check runtime footprints."""

from dataclasses import dataclass
from typing import TYPE_CHECKING, cast

from toolchain.elaborate_resource_lints import (
    lint_effect_entries,
    lint_unused_effects,
)
from toolchain.elaborate_types import (
    Node,
    _Binding,
    _constant,
    _EffectRule,
    _EffectSetInfo,
    _Term,
    runtime_site,
)

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator


@dataclass(frozen=True)
class _ParsedEffects:
    reads: set[str]
    writes: set[str]
    calls: set[_Term]
    forbid_reads: set[str]
    forbid_writes: set[str]
    forbid_rules: tuple[_EffectRule, ...]
    has_positive: bool


class _EffectsMixin:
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
