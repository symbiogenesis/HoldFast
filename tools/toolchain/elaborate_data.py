# SPDX-License-Identifier: Apache-2.0
"""Check records, distinct types, member declarations and indexed unions."""

from typing import TYPE_CHECKING, cast

from toolchain import loans
from toolchain.ast import HoldFastError
from toolchain.elaborate_effects import _ParsedEffects
from toolchain.elaborate_types import (
    _BOOL,
    _NAT,
    _PROP,
    _SORT,
    _UNIT,
    Node,
    _apps,
    _Binding,
    _constant,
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

if TYPE_CHECKING:
    from toolchain.elaborate import _Elaborator
    from toolchain.elaborate_types import _EffectInvocation


class _DataMixin:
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
