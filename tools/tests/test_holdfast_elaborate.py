# SPDX-License-Identifier: Apache-2.0
"""Author expected located syntax roles and semantic/protocol neighbors independently
of both parsers and the production decoder.
"""

import copy
import hashlib
from collections.abc import Callable
from typing import cast
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import elaborate as language
from toolchain import elaborate_protocol
from toolchain import elaborate_types as terms
from toolchain.ast import HoldFastError
from toolchain.elaborate import elaborate, elaborate_package
from toolchain.elaborate_holes import OpenGoalsError
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.mathematical import inspect_source

type Node = dict[str, object]
type Form = Callable[[_Fixture], Node]
type Parameter = tuple[str | None, Form] | tuple[str | None, Form, bool]
type Generic = tuple[str, str, Form | None]

INDEPENDENT_CASES = True


class _Fixture:
    def __init__(self, module: str = "Independent") -> None:
        self.text = "// caf\u00e9: original UTF-8 bytes remain the provenance.\n"
        self.start = self.offset
        self.write("module ")
        self.module = self.name(module)
        self.write(";")
        self.declarations: list[Node] = []

    @property
    def offset(self) -> int:
        return len(self.text.encode("utf-8"))

    def write(self, text: str) -> None:
        self.text += text

    def name(self, text: str) -> Node:
        start = self.offset
        self.write(text)
        return {"text": text, "span": [start, self.offset]}

    def node(self, kind: str, start: int, **fields: object) -> Node:
        return {"kind": kind, "span": [start, self.offset], **fields}

    def forms(self, forms: tuple[Form, ...]) -> list[Node]:
        nodes: list[Node] = []
        for index, form in enumerate(forms):
            if index:
                self.write(", ")
            nodes.append(form(self))
        return nodes

    def parameters(self, parameters: tuple[Parameter, ...], *, kind: str = "parameter") -> list[Node]:
        nodes: list[Node] = []
        self.write("(")
        for index, parameter in enumerate(parameters):
            if len(parameter) == 3:
                name, value_type, static = parameter
            else:
                name, value_type = parameter
                static = False
            if index:
                self.write(", ")
            start = self.offset
            if static:
                self.write("const ")
            annotation = value_type(self)
            binding = None
            if name is not None:
                self.write(" ")
                binding = self.name(name)
            node = self.node(kind, start, name=binding, type=annotation, grade=None)
            if static:
                node["const"] = True
            nodes.append(node)
        self.write(")")
        return nodes

    def generics(self, generics: tuple[Generic, ...]) -> list[Node]:
        nodes: list[Node] = []
        if not generics:
            return nodes
        self.write("<")
        for index, (mode, spelling, value_type) in enumerate(generics):
            if index:
                self.write(", ")
            start = self.offset
            if mode == "ghost":
                ensure(value_type is not None, "ghost fixture needs its type")
                self.write("ghost ")
                annotation = cast("Form", value_type)(self)
                self.write(" ")
                name = self.name(spelling)
            else:
                name = self.name(spelling)
                annotation = None
                if value_type is not None:
                    self.write(" : ")
                    annotation = value_type(self)
            nodes.append(self.node("generic_parameter", start, mode=mode, name=name, type=annotation))
        self.write(">")
        return nodes

    def definition(self, name: str, result: Form, parameters: tuple[Parameter, ...], value: Form,
                   generics: tuple[Generic, ...] = (), contracts: tuple[Form, ...] = (), *, visibility: str = "public") -> None:
        self.write("\n")
        start = self.offset
        self.write(f"{visibility} definition ")
        annotation = result(self)
        self.write(" ")
        binding = self.name(name)
        generic_nodes = self.generics(generics)
        parameter_nodes = self.parameters(parameters)
        obligations: list[Node] = []
        for contract in contracts:
            self.write(" ")
            obligations.append(contract(self))
        self.write(" => ")
        body = value(self)
        self.write(";")
        self.declarations.append(self.node("definition", start, name=binding, result=annotation,
                                           generics=generic_nodes, parameters=parameter_nodes,
                                           contracts=obligations, value=body, modifiers=[visibility]))

    def theorem(self, name: str, parameters: tuple[Parameter, ...], proposition: Form,
                proof: Form | None, generics: tuple[Generic, ...] = (),
                contracts: tuple[Form, ...] = ()) -> None:
        self.write("\n")
        start = self.offset
        self.write("public lemma ")
        binding = self.name(name)
        generic_nodes = self.generics(generics)
        parameter_nodes = self.parameters(parameters)
        obligations: list[Node] = []
        for contract in contracts:
            self.write(" ")
            obligations.append(contract(self))
        self.write(" ")
        obligations.append(_contract("ensures", proposition)(self))
        body = None
        if proof is None:
            self.write(";")
        else:
            self.write(" proof ")
            saved_text = self.text
            block_start = self.offset
            self.write("{ ")
            probe_text = self.text
            probe_node = proof(self)
            if probe_node["kind"] == "block":
                self.text = saved_text
                body = proof(self)
            elif probe_node["kind"] in {"assert", "return", "match", "if", "proof"}:
                self.write(" }")
                body = self.node("block", block_start, statements=[probe_node])
            else:
                self.text = probe_text
                return_start = self.offset
                self.write("return ")
                value = proof(self)
                self.write(";")
                terminal = self.node("return", return_start, value=value)
                self.write(" }")
                body = self.node("block", block_start, statements=[terminal])
        self.declarations.append(self.node("lemma", start, name=binding, generics=generic_nodes,
                                           parameters=parameter_nodes, contracts=obligations, body=body,
                                           modifiers=["public"]))

    def function(self, name: str, result: Form, parameters: tuple[Parameter, ...], value: Form,
                 *, arrow: bool = True, block: bool = False, constant: bool = False, private: bool = False,
                 generics: tuple[Generic, ...] = (), contracts: tuple[Form, ...] = ()) -> None:
        self.write("\n")
        start = self.offset
        visibility = "private" if private else "public"
        self.write(f"{visibility} const " if constant else f"{visibility} ")
        annotation = result(self)
        self.write(" ")
        binding = self.name(name)
        generic_nodes = self.generics(generics)
        parameter_nodes = self.parameters(parameters)
        obligations: list[Node] = []
        for contract in contracts:
            self.write(" ")
            obligations.append(contract(self))
        self.write(" ")
        body_start = self.offset
        if block:
            body = value(self)
        elif arrow:
            self.write("=> ")
            returned = value(self)
            self.write(";")
            body = self.node("expression_body", body_start, value=returned)
        else:
            self.write("{ ")
            terminal_start = self.offset
            self.write("return ")
            returned = value(self)
            self.write(";")
            terminal = self.node("return", terminal_start, value=returned)
            self.write(" }")
            body = self.node("block", body_start, statements=[terminal])
        self.declarations.append(self.node("function", start, name=binding, result=annotation,
                                           generics=generic_nodes, parameters=parameter_nodes,
                                           contracts=obligations,
                                           body=body, cancel=None, modifiers=[visibility, "const"] if constant else [visibility]))

    def alias(self, name: str, value_type: Form, generics: tuple[Generic, ...] = ()) -> None:
        self.write("\n")
        start = self.offset
        self.write("public alias ")
        binding = self.name(name)
        generic_nodes = self.generics(generics)
        self.write(" = ")
        annotation = value_type(self)
        self.write(";")
        self.declarations.append(self.node("alias", start, name=binding, generics=generic_nodes,
                                           contracts=[], type=annotation, modifiers=["public"]))

    def constant(self, name: str, value_type: Form, value: Form) -> None:
        self.write("\n")
        start = self.offset
        self.write("public const ")
        annotation = value_type(self)
        self.write(" ")
        binding = self.name(name)
        self.write(" = ")
        initializer = value(self)
        self.write(";")
        self.declarations.append(self.node("constant", start, name=binding, type=annotation,
                                           value=initializer, modifiers=["public"]))

    def record(self, name: str, parameters: tuple[Parameter, ...],
               properties: tuple[tuple[str, Form, Form], ...] = (),
               generics: tuple[Generic, ...] = (),
               contracts: tuple[Form, ...] = (), *, private_properties: tuple[str, ...] = ()) -> None:
        self.write("\n")
        start = self.offset
        self.write("public record ")
        binding = self.name(name)
        generic_nodes = self.generics(generics)
        parameter_nodes = self.parameters(parameters)
        obligations: list[Node] = []
        for contract in contracts:
            self.write(" ")
            obligations.append(contract(self))
        member_nodes: list[Node] = []
        if properties:
            self.write(" {")
            for prop_name, prop_type, prop_value in properties:
                self.write(" ")
                prop_start = self.offset
                visibility = "private" if prop_name in private_properties else "public"
                self.write(f"{visibility} ")
                annotation = prop_type(self)
                self.write(" ")
                prop_binding = self.name(prop_name)
                self.write(" => ")
                body = prop_value(self)
                self.write(";")
                member_nodes.append(
                    self.node("property", prop_start, name=prop_binding, type=annotation,
                              contracts=[], value=body, modifiers=[visibility])
                )
            self.write(" }")
        else:
            self.write(";")
        self.declarations.append(
            self.node("record", start, name=binding, generics=generic_nodes,
                      parameters=parameter_nodes, contracts=obligations, declarations=member_nodes,
                      modifiers=["public"])
        )

    def union(self, name: str, constructors: tuple[tuple[str, tuple[Parameter, ...]], ...],
              generics: tuple[Generic, ...] = ()) -> None:
        self.write("\n")
        start = self.offset
        self.write("public union ")
        binding = self.name(name)
        generic_nodes = self.generics(generics)
        self.write(" {")
        ctor_nodes: list[Node] = []
        for ctor_name, ctor_params in constructors:
            self.write(" ")
            cstart = self.offset
            c_binding = self.name(ctor_name)
            p_nodes = self.parameters(ctor_params) if ctor_params else []
            self.write(";")
            ctor_nodes.append(
                self.node("constructor", cstart, name=c_binding, parameters=p_nodes,
                          result=None, contracts=[])
            )
        if constructors:
            self.write(" ")
        self.write("}")
        self.declarations.append(
            self.node("union", start, name=binding, generics=generic_nodes,
                      contracts=[], constructors=ctor_nodes, modifiers=["public"])
        )

    def property_decl(self, name: str, value_type: Form, value: Form) -> None:
        self.write("\n")
        start = self.offset
        self.write("public ")
        annotation = value_type(self)
        self.write(" ")
        binding = self.name(name)
        self.write(" => ")
        body = value(self)
        self.write(";")
        self.declarations.append(
            self.node("property", start, name=binding, type=annotation,
                      contracts=[], value=body, modifiers=["public"])
        )

    def response(self) -> tuple[bytes, Node]:
        source = self.text.encode("utf-8")
        return source, {"schema": 2, "source_sha256": hashlib.sha256(source).hexdigest(),
                        "ast": self.node("surface_file", self.start, name=self.module,
                                         declarations=self.declarations)}


def _type(name: str, *arguments: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        binding = fixture.name(name)
        args: list[Node] = []
        if arguments:
            fixture.write("<")
            args = fixture.forms(arguments)
            fixture.write(">")
        return fixture.node("type", start, name=binding, arguments=args)
    return form


def _variable(name: str, *generics: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        base = fixture.node("name", start, name=fixture.name(name))
        if generics:
            fixture.write("<")
            gen_nodes = fixture.forms(generics)
            fixture.write(">")
            return fixture.node("generic_application", start, value=base, arguments=gen_nodes)
        return base
    return form


def _natural(value: int) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(str(value))
        return fixture.node("nat", start, value=str(value), suffix="")
    return form


def _boolean(value: bool) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("true" if value else "false")
        return fixture.node("bool", start, value=value)
    return form


def _group(value: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("(")
        node = value(fixture)
        fixture.write(")")
        return fixture.node("group", start, value=node)
    return form


def _call(name: str | Form, *arguments: Form, generics: tuple[Form, ...] = (),
          labels: tuple[str | None, ...] | None = None, trailing: bool = False) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        callee = (_variable(name) if isinstance(name, str) else name)(fixture)
        if generics:
            fixture.write("<")
            generic_nodes = fixture.forms(generics)
            fixture.write(">")
            callee = fixture.node("generic_application", start, value=callee, arguments=generic_nodes)
        fixture.write("(")
        args: list[Node] = []
        if labels is not None:
            ensure(len(labels) == len(arguments), "each fixture argument needs a label role")
        for index, value in enumerate(arguments):
            if index:
                fixture.write(", ")
            argument_start = fixture.offset
            label = None if labels is None else labels[index]
            label_node = None
            if label is not None:
                label_node = fixture.name(label)
                fixture.write(": ")
            expression = value(fixture)
            args.append(fixture.node("argument", argument_start, label=label_node, value=expression))
        if arguments and trailing:
            fixture.write(",")
        fixture.write(")")
        return fixture.node("call", start, callee=callee, arguments=args)
    return form


def _unit() -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("()")
        return fixture.node("unit", start)
    return form


def _binary(operator: str, left: Form, right: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        first = left(fixture)
        fixture.write(" ")
        symbol = fixture.name(operator)
        fixture.write(" ")
        second = right(fixture)
        return fixture.node("binary", start, operator=symbol, left=first, right=second)
    return form


def _function_type(parameters: tuple[Parameter, ...], result: Form,
                   effects: tuple[Form, ...] = (), *, contracts: tuple[Form, ...] = (), mode: str = "Fn") -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(mode)
        params = fixture.parameters(parameters)
        fixture.write(" -> ")
        output = result(fixture)
        effect_nodes: list[Node] = []
        if effects:
            fixture.write(" ~> (")
            effect_nodes = fixture.forms(effects)
            fixture.write(")")
        clauses: list[Node] = []
        if contracts:
            fixture.write(" with { ")
            for clause in contracts:
                clauses.append(clause(fixture))
                fixture.write("; ")
            fixture.write("}")
        return fixture.node("function_type", start, mode=mode, generics=[], parameters=params,
                            result=output, captures=None, effects=effect_nodes, contracts=clauses)
    return form


def _lambda(parameters: tuple[Parameter, ...], body: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        params = fixture.parameters(parameters, kind="lambda_parameter")
        fixture.write(" => ")
        value = body(fixture)
        return fixture.node("lambda", start, parameters=params, body=value)
    return form


def _inferred_lambda(names: tuple[str, ...], body: Form, *, bare: bool = False,
                     trivia: bool = False) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        if not bare:
            fixture.write("(")
        if trivia:
            fixture.write("/* before /* nested */ binder */ ")
        params: list[Node] = []
        for index, spelling in enumerate(names):
            if index:
                fixture.write(", ")
            parameter_start = fixture.offset
            binding = fixture.name(spelling)
            params.append(fixture.node("lambda_parameter", parameter_start,
                                      name=binding, type=None, grade=None))
            if trivia:
                fixture.write(" /* after binder */ ")
        if not bare:
            fixture.write(")")
        fixture.write(" => ")
        if trivia:
            fixture.write("// before body\r\n ")
        value = body(fixture)
        return fixture.node("lambda", start, parameters=params, body=value)
    return form


def _let(name: str, value: Form, body: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("let ")
        binding = fixture.name(name)
        fixture.write(" = ")
        initial = value(fixture)
        local = fixture.node("let", start, name=binding, type=None, grade=None, value=initial)
        fixture.write(" in ")
        output = body(fixture)
        return fixture.node("let_expression", start, binding=local, body=output)
    return form


def _local_constant(name: str, value_type: Form, value: Form, body: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("{ ")
        constant_start = fixture.offset
        fixture.write("const ")
        annotation = value_type(fixture)
        fixture.write(" ")
        binding = fixture.name(name)
        fixture.write(" = ")
        initializer = value(fixture)
        fixture.write(";")
        constant = fixture.node("constant_local", constant_start, name=binding,
                                type=annotation, value=initializer)
        fixture.write(" return ")
        return_start = fixture.offset - len("return ")
        result = body(fixture)
        fixture.write(";")
        terminal = fixture.node("return", return_start, value=result)
        fixture.write(" }")
        return fixture.node("block", start, statements=[constant, terminal])
    return form


def _choice(condition: Form, then_branch: Form, else_branch: Form) -> Form:
    def branch(fixture: _Fixture, value: Form) -> Node:
        start = fixture.offset
        fixture.write("{ return ")
        return_start = start + 2
        expression = value(fixture)
        fixture.write(";")
        terminal = fixture.node("return", return_start, value=expression)
        fixture.write(" }")
        return fixture.node("block", start, statements=[terminal])

    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("{ ")
        if_start = fixture.offset
        fixture.write("if (")
        selected = condition(fixture)
        fixture.write(") ")
        then_node = branch(fixture, then_branch)
        fixture.write(" else ")
        else_node = branch(fixture, else_branch)
        conditional = fixture.node("if", if_start, condition=selected,
                                   **{"then": then_node, "else": else_node})
        fixture.write(" }")
        return fixture.node("block", start, statements=[conditional])
    return form


def _type_value(value_type: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("type ")
        value = value_type(fixture)
        return fixture.node("type_expression", start, type=value)
    return form


def _computed(value: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("type[")
        expression = value(fixture)
        fixture.write("]")
        return fixture.node("computed_type", start, value=expression)
    return form


def _tuple(*values: Form, types: bool = False) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("(")
        nodes = fixture.forms(values)
        fixture.write(")")
        return fixture.node("tuple_type" if types else "tuple", start,
                            **{"types" if types else "values": nodes})
    return form


def _hole(name: str = "?unfinished") -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        binding = fixture.name(name)
        return fixture.node("hole", start, name=binding)
    return form


def _assert(value: Form, by: Form | None = None, *, by_block: tuple[Form, ...] | None = None) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("assert ")
        val_node = value(fixture)
        by_node = None
        if by_block is not None:
            fixture.write(" by ")
            block_start = fixture.offset
            fixture.write("{ ")
            stmts: list[Node] = []
            for index, stmt in enumerate(by_block):
                if index:
                    fixture.write(" ")
                stmts.append(stmt(fixture))
            fixture.write(" }")
            by_node = fixture.node("block", block_start, statements=stmts)
        elif by is not None:
            fixture.write(" by ")
            by_node = by(fixture)
            fixture.write(";")
        else:
            fixture.write(";")
        return fixture.node("assert", start, value=val_node, by=by_node)
    return form


def _contract(role: str, value: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(role + " ")
        proposition = value(fixture)
        return fixture.node("contract", start, role=role, value=proposition)
    return form


def _type_constraint(parameter: str, *bounds: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("where ")
        name = fixture.name(parameter)
        fixture.write(" : ")
        return fixture.node("type_constraint", start, parameter=name, bounds=fixture.forms(bounds))
    return form


def _modified(modifier: str, value_type: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(("shared ref" if modifier == "shared_ref" else modifier) + " ")
        annotation = value_type(fixture)
        return fixture.node("modified_type", start, modifier=modifier, lifetime=None, type=annotation)
    return form


_NAT = _type("Nat")
_BOOL = _type("bool")
_T = _type("T")
_POLY: tuple[Generic, ...] = (("type", "T", None),)


def _identity(fixture: _Fixture) -> None:
    fixture.definition("Identity", _T, (("value", _T),), _variable("value"), _POLY)


def _refuses(fixture: _Fixture, kind: str, fragment: str = "") -> HoldFastError:
    source, response = fixture.response()
    try:
        elaborate(source, response)
    except HoldFastError as error:
        ensure(error.kind == kind, f"expected {kind}, got {error.kind}: {error.message}")
        ensure(fragment in error.message, f"expected {fragment!r} in {error.message!r}")
        ensure(error.line > 0 and error.column > 0, "semantic refusal lost its source position")
        return error
    raise AssertionError(f"accepted intended {kind} neighbor: {source!r}")


def _polymorphism_and_higher_order() -> None:
    fixture = _Fixture()
    _identity(fixture)
    fixture.definition("Apply", _type("U"),
                       (("f", _function_type((("x", _T),), _type("U"))), ("x", _T)),
                       _call("f", _variable("x")), (*_POLY, ("type", "U", None)))
    fixture.definition("Mixed", _tuple(_NAT, _BOOL, types=True), (),
                       _tuple(_call("Identity", _natural(7)),
                              _call("Identity", _boolean(True), generics=(_BOOL,))))
    fixture.definition("Higher", _NAT, (),
                       _call("Apply", _lambda((("x", _type("_")),),
                                             _binary("+", _variable("x"), _natural(1))), _natural(4)))
    fixture.definition("Placeholder", _BOOL, (),
                       _call("Identity", _boolean(True), generics=(_type("_"),)))
    fixture.definition("FirstClass", _NAT, (), _call("Apply", _variable("Identity"), _natural(8)))
    source, response = fixture.response()
    result = elaborate(source, response)
    ensure(result.module == "Independent", "elaboration lost its source module")
    ensure(result == elaborate(source, response), "identical input is nondeterministic")
    ensure(hashlib.sha256(source).hexdigest() in result.gallina, "emission omitted exact source identity")
    ensure("Corelib.Init.Nat.add" in result.gallina, "higher-order body omitted its addition")
    ensure("holdfast_d0_Identity" in result.gallina and "holdfast_d3_Higher" in result.gallina,
           "definitions lost their independent hygienic names")
    ensure("Axiom " not in result.gallina and "Admitted" not in result.gallina,
           "generic inference emitted an unchecked assumption")


def _generic_application_source_binding() -> None:
    call = _Fixture("GenericCall")
    _identity(call)
    call.definition("Value", _NAT, (), _call("Identity", _natural(7), generics=(_NAT,)))
    canonical_source, canonical_tree = call.response()
    ensure("holdfast_d0_Identity" in elaborate(canonical_source, canonical_tree).gallina,
           "specialized call lost its declaration")

    for marker in (b"= ", b"==", b"->"):
        source = canonical_source.replace(b"=>", marker, 1)
        tree = copy.deepcopy(canonical_tree)
        tree["source_sha256"] = hashlib.sha256(source).hexdigest()
        with raises(HoldFastError,
                    msg="a mathematical definition accepted a legacy or invented body marker") as raised:
            elaborate(source, tree)
        ensure(raised.exception.kind == "protocol", "a forged mathematical body marker reached semantics")

    generic_value = _variable("Identity", _NAT)
    values = []
    for body in (generic_value, _group(generic_value)):
        fixture = _Fixture("GenericValues")
        _identity(fixture)
        fixture.definition("Value", _function_type((("value", _NAT),), _NAT), (), body)
        gallina = elaborate(*fixture.response()).gallina
        ensure("holdfast_d0_Identity" in gallina, "generic function value lost its declaration")
        values.append(gallina.split("\n", 2)[2])
    ensure(values[0] == values[1], "grouping the generic function value changed interpreted terms")

    def retired_value(fixture: _Fixture) -> Node:
        start = fixture.offset
        value = _variable("Identity")(fixture)
        fixture.write("::<")
        argument = _NAT(fixture)
        fixture.write(">")
        return fixture.node("generic_application", start, value=value, arguments=[argument])

    retired = _Fixture("RetiredGenericValue")
    _identity(retired)
    retired.definition("Wrong", _function_type((("value", _NAT),), _NAT), (), retired_value)
    _refuses(retired, "protocol", "syntax delimiter or keyword differs from source")

    forged = _Fixture("ForgedGenericValue")
    _identity(forged)
    forged.definition("Wrong", _NAT, (), _binary("+", generic_value, _natural(1)))
    _refuses(forged, "protocol", "invalid following token")

    def application_with_suffix(suffix: str) -> tuple[_SurfaceSyntaxDecoder, Node, int]:
        fixture = _Fixture("GenericSuffix")
        application = generic_value(fixture)
        fixture.write(suffix)
        source = fixture.text.encode()
        return _SurfaceSyntaxDecoder(source), application, len(source)

    for token in ("(", ")", "[", "]", "}", ":", ";", ",", ".", "?", "==", "!=", "|", "^",
                  "&&", "||", "&", "=>", "<", "<=", ">=", "is", "as"):
        protocol, application, end = application_with_suffix(" /* café /* nested */ */\n" + token)
        protocol.visit(application, (0, end), 0)
    for token in ("??", "?.", "?hole", "..", "::<", "==>", "<==>", "&=", "|=", "^=", "ascent", "is2", ">", ""):
        protocol, application, end = application_with_suffix(" " + token)
        with raises(HoldFastError, msg=f"forged generic application accepted before {token!r}") as raised:
            protocol.visit(application, (0, end), 0)
        ensure(raised.exception.kind == "protocol" and "invalid following token" in raised.exception.message,
               "generic follower refusal changed category or cause")

    protocol, application, end = application_with_suffix("== 7")
    with raises(HoldFastError, msg="forged generic application split a '>=' token") as raised:
        protocol.visit(application, (0, end), 0)
    ensure(raised.exception.kind == "protocol" and "standalone '>'" in raised.exception.message,
           "fused generic close refusal changed category or cause")


def _canonical_named_call_terms() -> None:
    def candidate(named: bool) -> _Fixture:
        fixture = _Fixture("NamedCalls")
        _identity(fixture)
        fixture.definition("Apply", _type("U"),
                           (("function", _function_type((("input", _T),), _type("U"))),
                            ("value", _T)),
                           _call("function", _variable("value"),
                                 labels=("input",) if named else None),
                           (*_POLY, ("type", "U", None)))
        fixture.definition("Use", _NAT, (),
                           _call("Apply", _inferred_lambda(("implementation",),
                                  _binary("+", _variable("implementation"), _natural(1)), bare=True),
                                 _call("Identity", _natural(41),
                                       labels=("value",) if named else None),
                                 labels=(None, "value") if named else None,
                                 generics=(_NAT, _NAT), trailing=True))
        fixture.definition("Empty", _type("Unit"), (),
                           _call("Identity", _unit(), generics=(_type("Unit"),),
                                 labels=("value",) if named else None))
        vector = _type("Vec", _NAT, _type("count"))
        signature = _function_type((("count", _NAT), ("values", vector)), vector)
        fixture.alias("Reader", signature)
        fixture.definition("Preserve", _type("Reader"), (),
                           _inferred_lambda(("length", "storage"), _variable("storage")))
        fixture.definition("Keep", vector, (("count", _NAT), ("values", vector)), _variable("values"))
        singleton = _call("VCons", _natural(7), _call("VNil", generics=(_NAT,)))
        fixture.definition("Preserved", _type("Vec", _NAT, _natural(1)), (),
                           _call(_call("Preserve"), _natural(1), singleton,
                                 labels=("count", "values") if named else None))
        partial = _call("Keep", _natural(1), labels=("count",) if named else None)
        fixture.definition("Partial", _type("Vec", _NAT, _natural(1)), (),
                           _call(partial, singleton, labels=("values",) if named else None))
        fixture.definition("WithUnit", _tuple(_type("Unit"), _NAT, types=True), (),
                           _tuple(_unit(), _natural(7)))
        return fixture

    positional = elaborate(*candidate(False).response()).gallina.split("\n", 2)[2]
    source, response = candidate(True).response()
    named = elaborate(source, response).gallina
    ensure(named.split("\n", 2)[2] == positional,
           "argument labels changed dependent, generic, aliased, partial or Unit CIC terms")
    ensure(hashlib.sha256(source).hexdigest() in named, "labeled calls lost exact source provenance")
    ensure("Corelib.Init.Datatypes.unit" in named and "Corelib.Init.Datatypes.tt" in named,
           "canonical Unit type and value lost their existing interpretation")


def _required_static_constants() -> None:
    fixture = _Fixture("Constants")
    fixture.constant("Base", _NAT, _natural(21))
    fixture.definition("Twice", _NAT, (("value", _NAT),),
                       _let("copy", _variable("value"), _binary("+", _variable("copy"), _variable("copy"))))
    fixture.constant("Answer", _NAT, _call("Twice", _variable("Base"), labels=("value",)))
    fixture.constant("Accepted", _BOOL, _binary("<=", _variable("Answer"), _natural(42)))
    fixture.constant("Nothing", _type("Unit"), _unit())
    fixture.function("Local", _NAT, (),
                     _local_constant("Next", _NAT, _binary("+", _variable("Answer"), _natural(1)),
                                     _variable("Next")), block=True)
    fixture.constant("Length", _NAT, _natural(1))
    fixture.definition("One", _type("Vec", _NAT, _type("Length")), (),
                       _call("VCons", _natural(7), _call("VNil", generics=(_NAT,))))
    fixture.theorem("Computed", (), _binary("==", _variable("Answer"), _natural(42)),
                    _assert(_binary("==", _variable("Answer"), _natural(42))))
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Definition holdfast_d2_Answer : Corelib.Init.Datatypes.nat :=\n  (42 :" in emitted,
           "module constant was not emitted as its evaluated scalar value")
    ensure("Definition holdfast_d3_Accepted : Corelib.Init.Datatypes.bool :=\n  Corelib.Init.Datatypes.true." in emitted,
           "comparison constant did not evaluate to its independently expected Boolean")
    local = emitted.split("Definition holdfast_d5_Local", 1)[1].split("Definition", 1)[0]
    ensure("(43 : Corelib.Init.Datatypes.nat)" in local and "Corelib.Init.Nat.add" not in local,
           "local constant retained runtime arithmetic instead of its evaluated value")
    ensure("Corelib.Init.Datatypes.tt" in emitted and hashlib.sha256(source).hexdigest() in emitted,
           "Unit constant or exact source provenance was lost")


def _static_dependency_refusals() -> None:
    for role in ("parameter", "ordinary-let", "ignored", "dead-branch", "ghost"):
        fixture = _Fixture()
        fixture.definition("Ignore", _NAT, (("unused", _NAT),), _natural(0))
        initial = _variable("runtime")
        if role == "ignored":
            initial = _call("Ignore", initial)
        elif role == "dead-branch":
            initial = _call(_group(_lambda((), _choice(_boolean(False), initial, _natural(0)))))
        body = _local_constant("Chosen", _NAT, initial, _variable("Chosen"))
        if role == "ordinary-let":
            fixture.definition("Wrong", _NAT, (),
                               _let("runtime", _natural(3), _call(_group(_lambda((), body)))))
        elif role == "ghost":
            fixture.definition("Wrong", _NAT, (), _call(_group(_lambda((), body))),
                               (("ghost", "runtime", _NAT),))
        else:
            fixture.function("Wrong", _NAT, (("runtime", _NAT),), body, block=True)
        _refuses(fixture, "type", "nonstatic binding 'runtime'")
    for name in ("Missing", "Self"):
        fixture = _Fixture()
        fixture.constant("Self", _NAT, _variable(name))
        _refuses(fixture, "name")
    fixture = _Fixture()
    fixture.constant("WrongType", _NAT, _boolean(True))
    _refuses(fixture, "type")
    fixture = _Fixture()
    fixture.constant("Value", _NAT, _natural(1))
    fixture.definition("Wrong", _NAT, (), _call("Value"))
    _refuses(fixture, "type")
    fixture = _Fixture()
    fixture.constant("Pair", _tuple(_NAT, _BOOL, types=True), _tuple(_natural(1), _boolean(True)))
    _refuses(fixture, "unsupported", "a scalar or a length-indexed vector")
    fixture = _Fixture()
    fixture.constant("Overflow", _NAT, _binary("*", _natural(10 ** 200), _natural(10 ** 200)))
    _refuses(fixture, "limit", "elaborator evaluation limit")
    fixture = _Fixture()
    fixture.constant("Boundary", _NAT, _natural(10 ** 256 - 1))
    elaborate(*fixture.response())
    fixture.constant("Overflow", _NAT, _call("Succ", _variable("Boundary")))
    _refuses(fixture, "limit", "elaborator evaluation limit")
    fixture = _Fixture()
    fixture.definition("Work", _NAT, (("value", _NAT),), _binary("+", _variable("value"), _natural(1)))
    fixture.constant("Constant", _NAT, _call("Work", _natural(1)))
    with patch.object(language, "MAX_REDUCTIONS", 0):
        _refuses(fixture, "limit")


def _source_callable_arities() -> None:
    fixture = _Fixture()
    fixture.definition("Empty", _NAT, (), _natural(7))
    fixture.definition("Explicit", _NAT, (("token", _type("Unit")),), _natural(7))
    fixture.definition("UseEmpty", _NAT, (), _call("Empty"))
    fixture.definition("UseExplicit", _NAT, (), _call("Explicit", _unit(), labels=("token",)))
    fixture.definition("UseLambda", _NAT, (), _call(_group(_lambda((), _natural(7)))))
    elaborate(*fixture.response())
    for empty_declaration, explicit_argument in ((False, False), (True, True)):
        fixture = _Fixture()
        fixture.definition("Call", _NAT,
                           () if empty_declaration else (("token", _type("Unit")),), _natural(1))
        fixture.definition("Wrong", _NAT, (), _call("Call", *([_unit()] if explicit_argument else [])))
        _refuses(fixture, "type", "zero-parameter")
    for empty_interface in (False, True):
        fixture = _Fixture()
        signature = _function_type(() if empty_interface else (("published", _type("Unit")),), _NAT)
        implementation = _lambda((("actual", _type("Unit")),) if empty_interface else (), _natural(1))
        fixture.definition("Wrong", signature, (), implementation)
        _refuses(fixture, "type", "zero-parameter")
    for empty_interface in (False, True):
        fixture = _Fixture()
        source_signature = _function_type(((None, _type("Unit")),) if empty_interface else (), _NAT)
        interface = _function_type(() if empty_interface else ((None, _type("Unit")),), _NAT)
        fixture.definition("Apply", _NAT, (("function", interface),), _natural(0))
        fixture.definition("Wrong", _NAT, (("function", source_signature),),
                           _call("Apply", _variable("function")))
        _refuses(fixture, "type", "different source arities")
    fixture = _Fixture()
    fixture.definition("Wrong", _NAT,
                       (("function", _function_type(((None, _type("Unit")),), _NAT)),),
                       _call("function"))
    _refuses(fixture, "type", "zero-parameter")
    fixture = _Fixture()
    fixture.definition("Use", _NAT,
                       (("function", _function_type(((None, _type("Unit")),), _NAT)),),
                       _call("function", _unit()))
    elaborate(*fixture.response())


def _constant_source_protocol() -> None:
    fixture = _Fixture()
    fixture.constant("Answer", _NAT, _binary("+", _natural(20), _natural(22)))
    source, response = fixture.response()
    for mutation in ("name", "keyword", "type", "initializer", "equals", "terminator"):
        changed = copy.deepcopy(response)
        constant = cast("list[Node]", cast("Node", changed["ast"])["declarations"])[0]
        if mutation == "name":
            cast("Node", constant["name"])["text"] = "Other"
        elif mutation == "keyword":
            start, end = cast("list[int]", constant["span"])
            constant["span"] = [start + len("public const "), end]
        elif mutation == "type":
            constant["type"] = None
        elif mutation in {"initializer", "equals"}:
            initial = cast("Node", constant["value"])
            start, end = cast("list[int]", initial["span"])
            initial["span"] = [start - 2, end] if mutation == "equals" else [start, end - 1]
        else:
            start, end = cast("list[int]", constant["span"])
            constant["span"] = [start, end - 1]
        with raises(HoldFastError, msg=f"accepted constant {mutation} corruption") as raised:
            elaborate(source, changed)
        ensure(raised.exception.kind == "protocol", f"constant {mutation} forgery reached semantic evaluation")
    fixture = _Fixture()
    fixture.constant("First", _NAT, _natural(1))
    fixture.constant("Second", _NAT, _variable("First"))
    source, response = fixture.response()
    for omission in (False, True):
        changed = copy.deepcopy(response)
        root = cast("Node", changed["ast"])
        declarations = cast("list[Node]", root["declarations"])
        root["declarations"] = declarations[1:] if omission else list(reversed(declarations))
        with raises(HoldFastError, msg="accepted omitted or reordered module constants") as raised:
            elaborate(source, changed)
        ensure(raised.exception.kind == "protocol", "module constant order forgery reached dependency checking")
    fixture = _Fixture()
    fixture.function("Local", _NAT, (),
                     _local_constant("value", _NAT, _natural(1), _variable("value")), block=True)
    source, response = fixture.response()
    for omission in (False, True):
        changed = copy.deepcopy(response)
        declaration = cast("list[Node]", cast("Node", changed["ast"])["declarations"])[0]
        body = cast("Node", declaration["body"])
        statements = cast("list[Node]", body["statements"])
        body["statements"] = statements[1:] if omission else list(reversed(statements))
        with raises(HoldFastError, msg="accepted omitted or reordered local constant statements") as raised:
            elaborate(source, changed)
        ensure(raised.exception.kind == "protocol", "local constant order forgery reached static evaluation")


def _lexical_boundaries_and_hidden_bindings() -> None:
    def remove_space(fixture: _Fixture, pattern: bytes) -> tuple[bytes, Node]:
        source, response = fixture.response()
        offset = source.index(pattern) + pattern.index(b" ")
        source = source[:offset] + source[offset + 1:]

        def adjust(raw: object) -> None:
            if isinstance(raw, list):
                for child in raw:
                    adjust(child)
            elif isinstance(raw, dict):
                if "span" in raw:
                    raw["span"] = [position - (position > offset) for position in raw["span"]]
                for key, child in raw.items():
                    if key != "span":
                        adjust(child)
        adjust(response)
        response["source_sha256"] = hashlib.sha256(source).hexdigest()
        return source, response

    def refuse(source: bytes, response: Node) -> None:
        with raises(HoldFastError, msg="accepted source token splitting or hidden runtime binding") as raised:
            elaborate(source, response)
        ensure(raised.exception.kind == "protocol", "source omission or token splitting reached semantic evaluation")

    fixture = _Fixture("X")
    fixture.constant("Limit", _NAT, _natural(1))
    refuse(*remove_space(fixture, b"module X"))
    fixture = _Fixture()
    fixture.constant("Limit", _NAT, _natural(1))
    refuse(*remove_space(fixture, b"Nat Limit"))
    fixture = _Fixture()
    fixture.alias("Same", _T, _POLY)
    fixture.constant("Limit", _type("Same", _NAT), _natural(1))
    elaborate(*remove_space(fixture, b"> Limit"))

    def grouped_type(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("(")
        annotation = _NAT(fixture)
        fixture.write(")")
        return fixture.node("group_type", start, type=annotation)
    fixture = _Fixture()
    fixture.constant("Limit", grouped_type, _natural(1))
    elaborate(*remove_space(fixture, b") Limit"))

    def hidden_body(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("{ ")
        statements: list[Node] = []
        for spelling, initial in (("padding", _variable("Shadow")), ("Shadow", _variable("runtime"))):
            first = fixture.offset
            fixture.write("let ")
            name = fixture.name(spelling)
            fixture.write(" = ")
            value = initial(fixture)
            fixture.write(";")
            statements.append(fixture.node("let", first, name=name, type=None, grade=None, value=value))
            fixture.write(" ")
        statements.append(_local_constant("Chosen", _NAT, _variable("Shadow"), _variable("Chosen"))(fixture))
        fixture.write(" }")
        return fixture.node("block", start, statements=statements)
    fixture = _Fixture()
    fixture.constant("Shadow", _NAT, _natural(1))
    fixture.function("Wrong", _NAT, (("runtime", _NAT),), hidden_body, block=True)
    _refuses(fixture, "type", "nonstatic binding 'Shadow'")
    source, response = fixture.response()
    for widen_value, empty_grade in ((False, False), (True, False), (False, True)):
        changed = copy.deepcopy(response)
        declaration = cast("list[Node]", cast("Node", changed["ast"])["declarations"])[1]
        statements = cast("list[Node]", cast("Node", declaration["body"])["statements"])
        padding, hidden = statements[:2]
        cast("list[int]", padding["span"])[1] = cast("list[int]", hidden["span"])[1]
        if widen_value:
            cast("list[int]", cast("Node", padding["value"])["span"])[1] = cast("list[int]", hidden["span"])[1] - 1
        if empty_grade:
            padding["grade"] = []
        del statements[1]
        refuse(source, changed)
    fixture = _Fixture()
    fixture.constant("Shadow", _NAT, _natural(1))
    fixture.function("Wrong", _NAT, (("Shadow", _NAT),),
                     _local_constant("Chosen", _NAT, _variable("Shadow"), _variable("Chosen")), block=True)
    source, response = fixture.response()
    declaration = cast("list[Node]", cast("Node", response["ast"])["declarations"])[1]
    declaration["parameters"] = []
    refuse(source, response)

    fixture = _Fixture()
    fixture.definition("Identity", _NAT, (("value", _NAT),), _variable("value"))
    source, response = fixture.response()
    for malformed in ([], False, "", 0, {}):
        changed = copy.deepcopy(response)
        declaration = cast("list[Node]", cast("Node", changed["ast"])["declarations"])[0]
        cast("list[Node]", declaration["parameters"])[0]["grade"] = malformed
        refuse(source, changed)


def _named_call_refusals() -> None:
    for labels, fragment in ((("missing", "right"), "expected argument label 'left'"),
                              (("right", "left"), "expected argument label 'left'"),
                              (("left", "left"), "expected argument label 'right'"),
                              (("left", None), "positional arguments cannot follow")):
        fixture = _Fixture()
        fixture.definition("Choose", _NAT, (("left", _NAT), ("right", _NAT)), _variable("left"))
        fixture.definition("Wrong", _NAT, (),
                           _call("Choose", _natural(1), _natural(2), labels=labels))
        _refuses(fixture, "name", fragment)
    fixture = _Fixture()
    fixture.definition("Use", _NAT,
                       (("callback", _function_type(((None, _NAT),), _NAT)),),
                       _call("callback", _natural(1), labels=("implementation",)))
    _refuses(fixture, "name", "unnamed callable parameters")
    fixture = _Fixture()
    fixture.definition("Builtin", _NAT, (), _call("Succ", _natural(1), labels=("value",)))
    _refuses(fixture, "name", "unnamed callable parameters")
    for public_name in ("published", None):
        fixture = _Fixture()
        signature = _function_type(((public_name, _NAT),), _NAT)
        fixture.definition("Build", signature, (),
                           _inferred_lambda(("implementation",), _variable("implementation"), bare=True))
        fixture.definition("Wrong", _NAT, (),
                           _call(_call("Build"), _natural(1), labels=("implementation",)))
        _refuses(fixture, "name", "expected argument label" if public_name else "unnamed callable parameters")
    fixture = _Fixture()
    _identity(fixture)
    fixture.definition("Incomplete", _NAT, (),
                       _call("Identity", _boolean(True), generics=(_NAT,), labels=("value",)))
    _refuses(fixture, "type")
    fixture = _Fixture()
    vector = _type("Vec", _NAT, _type("count"))
    fixture.definition("Keep", vector, (("count", _NAT), ("values", vector)), _variable("values"))
    fixture.definition("WrongIndex", _type("Vec", _NAT, _natural(0)), (),
                       _call("Keep", _natural(1), _call("VNil", generics=(_NAT,)),
                             labels=("count", "values")))
    _refuses(fixture, "type")
    fixture = _Fixture()
    _identity(fixture)
    fixture.theorem("False", (),
                    _binary("==", _call("Identity", _natural(0), labels=("value",)), _natural(1)),
                    _assert(_binary("==", _call("Identity", _natural(0), labels=("value",)), _natural(1))))
    _refuses(fixture, "type")


def _named_argument_source_protocol() -> None:
    fixture = _Fixture()
    _identity(fixture)
    fixture.definition("Use", _NAT, (), _call("Identity", _natural(7), labels=("value",)))
    source, response = fixture.response()
    for mutation in ("label-text", "label-span", "drop-label", "hide-label", "legacy-expression",
                     "value-span", "argument-end", "call-end"):
        changed = copy.deepcopy(response)
        root = cast("Node", changed["ast"])
        declaration = cast("list[Node]", root["declarations"])[1]
        call = cast("Node", declaration["value"])
        arguments = cast("list[Node]", call["arguments"])
        argument = arguments[0]
        value = cast("Node", argument["value"])
        if mutation == "label-text":
            cast("Node", argument["label"])["text"] = "wrong"
        elif mutation == "label-span":
            span = cast("list[int]", cast("Node", argument["label"])["span"])
            cast("Node", argument["label"])["span"] = [span[0] + 1, span[1]]
        elif mutation in {"drop-label", "hide-label"}:
            argument["label"] = None
            if mutation == "hide-label":
                argument["span"] = value["span"]
        elif mutation == "legacy-expression":
            arguments[0] = value
        elif mutation == "value-span":
            value["span"] = argument["span"]
        else:
            node = argument if mutation == "argument-end" else call
            start, end = cast("list[int]", node["span"])
            node["span"] = [start, end - 1]
        with raises(HoldFastError, msg=f"accepted argument protocol corruption: {mutation}") as raised:
            elaborate(source, changed)
        ensure(raised.exception.kind == "protocol", f"argument {mutation} corruption reached semantics")
    fixture = _Fixture()
    fixture.definition("UnitValue", _type("Unit"), (), _natural(1))
    source, response = fixture.response()
    declaration = cast("list[Node]", cast("Node", response["ast"])["declarations"])[0]
    value = cast("Node", declaration["value"])
    value.pop("value")
    value.pop("suffix")
    value["kind"] = "unit"
    with raises(HoldFastError, msg="literal bytes reinterpreted as a Unit value") as raised:
        elaborate(source, response)
    ensure(raised.exception.kind == "protocol", "forged Unit value reached type checking")


def _concise_lambdas_and_expression_bodies() -> None:
    def candidate(concise: bool, bare: bool = False) -> _Fixture:
        fixture = _Fixture()
        fixture.definition("Apply", _type("U"),
                           (("f", _function_type((("x", _T),), _type("U"))), ("x", _T)),
                           _call("f", _variable("x")), (*_POLY, ("type", "U", None)))
        addition = _binary("+", _variable("x"), _natural(1))
        callback = (_inferred_lambda(("x",), addition, bare=bare) if concise
                    else _lambda((("x", _NAT),), addition))
        fixture.function("Increment", _NAT, (("value", _NAT),),
                         _call("Apply", callback, _variable("value")), arrow=concise)
        signature = _function_type((("left", _NAT), ("right", _NAT)), _NAT)
        addition = _binary("+", _variable("left"), _variable("right"))
        callback = (_inferred_lambda(("left", "right"), addition) if concise
                    else _lambda((("left", _NAT), ("right", _NAT)), addition))
        fixture.definition("Addition", signature, (), callback)
        vector = _type("Vec", _NAT, _type("n"))
        signature = _function_type((("n", _NAT), ("values", vector)), vector)
        callback = (_inferred_lambda(("n", "values"), _variable("values")) if concise
                    else _lambda((("n", _NAT), ("values", vector)), _variable("values")))
        fixture.definition("Preserve", signature, (), callback)
        return fixture

    expanded = elaborate(*candidate(False).response()).gallina.split("\n", 2)[2]
    for bare in (False, True):
        fixture = candidate(True, bare)
        source, response = fixture.response()
        emitted = elaborate(source, response).gallina
        ensure(emitted.split("\n", 2)[2] == expanded,
               "concise lambda/return body changed the existing checked terms")
        ensure(hashlib.sha256(source).hexdigest() in emitted, "concise syntax lost source provenance")

    unresolved = _Fixture()
    unresolved.definition("Unknown", _NAT, (),
                          _let("identity", _inferred_lambda(("value",), _variable("value")), _natural(0)))
    _refuses(unresolved, "inference")
    wrong = _Fixture()
    wrong.function("Wrong", _NAT, (), _boolean(True))
    _refuses(wrong, "type")
    annotated = _Fixture()
    annotated.definition("Identity", _function_type((("value", _NAT),), _NAT), (),
                         _lambda((("value", _NAT),), _variable("value")))
    source, response = annotated.response()
    root = cast("Node", response["ast"])
    declaration = cast("list[Node]", root["declarations"])[0]
    parameter = cast("list[Node]", cast("Node", declaration["value"])["parameters"])[0]
    parameter["type"] = None
    with raises(HoldFastError, msg="typed source accepted as an annotation-free lambda parameter") as raised:
        elaborate(source, response)
    ensure(raised.exception.kind == "protocol", "omitted annotation forgery reached type inference")

    for label in ("arrow", "terminator", "value"):
        fixture = _Fixture()
        fixture.function("Constant", _NAT, (), _natural(1))
        source, response = fixture.response()
        root = cast("Node", response["ast"])
        declaration = cast("list[Node]", root["declarations"])[0]
        body = cast("Node", declaration["body"])
        start, end = cast("list[int]", body["span"])
        if label == "arrow":
            body["span"] = [start + 1, end]
        elif label == "terminator":
            body["span"] = [start, end - 1]
        else:
            cast("Node", body["value"])["span"] = [start, start + 1]
        with raises(HoldFastError, msg=f"accepted expression-body {label} corruption") as raised:
            elaborate(source, response)
        ensure(raised.exception.kind == "protocol", f"body {label} forgery reached semantic checking")


def _ergonomic_source_token_coverage() -> None:
    def surrounding(value: Form, before: str, after: str) -> Form:
        def form(fixture: _Fixture) -> Node:
            fixture.write(before)
            node = value(fixture)
            fixture.write(after)
            return node
        return form

    for before, after, value in (("", " + 1", 0), ("0 + ", "", 1),
                                 ("/* ", " */ 1", 0), ("// ", "\n 1", 0),
                                 ("\u00a0", "", 1)):
        fixture = _Fixture()
        fixture.function("Forged", _NAT, (), surrounding(_natural(value), before, after))
        _refuses(fixture, "protocol")

    fixture = _Fixture()
    grouped = _group(_binary("+", _natural(0), _natural(1)))
    fixture.function("Grouped", _NAT, (),
                     surrounding(grouped, "/* before /* nested */ value */ ", " // after\r\n "))
    signature = _function_type((("left", _NAT), ("right", _NAT)), _NAT)
    fixture.definition("WithTrivia", signature, (),
                       _inferred_lambda(("left", "right"),
                                        _group(_binary("+", _variable("left"), _variable("right"))),
                                        trivia=True))
    emitted = elaborate(*fixture.response()).gallina
    ensure("Corelib.Init.Nat.add" in emitted, "valid grouped/trivia syntax was refused or changed")

    for typed_parameter in (0, 1):
        fixture = _Fixture()
        signature = (_function_type((("value", _NAT),), _NAT) if typed_parameter == 0
                     else _function_type((("first", _NAT), ("value", _NAT)), _NAT))
        parameters = ((("value", _BOOL),) if typed_parameter == 0
                      else (("first", _NAT), ("value", _BOOL)))
        fixture.definition("Annotation", signature, (), _lambda(parameters, _variable("value")))
        source, response = fixture.response()
        root = cast("Node", response["ast"])
        declaration = cast("list[Node]", root["declarations"])[0]
        parameter = cast("list[Node]", cast("Node", declaration["value"])["parameters"])[typed_parameter]
        parameter["type"] = None
        parameter["span"] = cast("Node", parameter["name"])["span"]
        with raises(HoldFastError,
                    msg="inferred lambda accepted an omitted annotation with a shrunk parameter span") as raised:
            elaborate(source, response)
        ensure(raised.exception.kind == "protocol", "shrunk parameter span erased an authored annotation")


def _dependent_vectors_and_indices() -> None:
    fixture = _Fixture("Dependent")
    vector = _type("Vec", _T, _type("n"))
    fixture.alias("Words", vector, (*_POLY, ("ghost", "n", _NAT)))
    fixture.definition("Copy", vector, (("items", vector),), _variable("items"),
                       (*_POLY, ("ghost", "n", _NAT)))
    fixture.definition("First", _NAT, (("items", _type("Vec", _NAT, _natural(1))),),
                       _call("At", _call("Copy", _variable("items")),
                             _call("FZero", generics=(_natural(0),))))
    fixture.definition("One", _type("Vec", _NAT, _natural(1)), (),
                       _call("VCons", _natural(9), _call("VNil", generics=(_NAT,))))
    fixture.definition("Aliased", _type("Words", _NAT, _natural(1)), (),
                       _call("One"))
    fixture.definition("DependentFunction",
                       _function_type((("n", _NAT), ("xs", _type("Vec", _NAT, _type("n")))),
                                      _type("Vec", _NAT, _type("n"))), (),
                       _lambda((("n", _NAT), ("xs", _type("Vec", _NAT, _type("n")))),
                               _variable("xs")))
    source, response = fixture.response()
    result = elaborate(source, response)
    ensure("Dependent" in result.gallina, "dependent module omitted")
    wrong = _Fixture()
    wrong.definition("Wrong", _type("Vec", _NAT, _natural(2)), (),
                     _call("VCons", _natural(9), _call("VNil", generics=(_NAT,))))
    _refuses(wrong, "type")
    wrong = _Fixture()
    wrong.definition("OutOfBounds", _NAT, (),
                     _call("At", _call("VNil", generics=(_NAT,)),
                           _call("FZero", generics=(_natural(0),))))
    _refuses(wrong, "type")


def _proof_values_and_false_neighbors() -> None:
    fixture = _Fixture("Proofs")
    _identity(fixture)
    x = _variable("x")
    fixture.theorem("Reflexive", (("x", _T),), _binary("==", x, x), _assert(_binary("==", x, x)), _POLY)
    fixture.theorem(
        "Composed",
        (("x", _NAT),),
        _binary("==", x, x),
        _assert(
            _binary("==", x, x),
            by_block=(
                _assert(_binary("==", x, _call("Identity", x))),
                _assert(_binary("==", _call("Identity", x), x)),
            ),
        ),
    )
    fixture.theorem(
        "Congruent",
        (("x", _NAT),),
        _binary("==", _binary("+", x, _natural(1)), _binary("+", x, _natural(1))),
        _assert(
            _binary("==", _binary("+", x, _natural(1)), _binary("+", x, _natural(1))),
            by=_call("Reflexive", x),
        ),
    )
    fixture.definition("ProofParameter", _computed(_call("Eq", x, x, generics=(_NAT,))),
                       (("x", _NAT), ("evidence", _computed(_call("Eq", x, x, generics=(_NAT,))))),
                       _variable("evidence"))
    proposition_generic: tuple[Generic, ...] = (("type", "P", _type("Prop")),)
    fixture.definition("KeepProof", _type("P"), (("evidence", _type("P")),),
                       _variable("evidence"), proposition_generic)
    fixture.theorem("ForwardProof", (("evidence", _type("P")),), _variable("P"),
                    _assert(_variable("P"), by=_call("KeepProof", _variable("evidence"))),
                    proposition_generic)
    fixture.theorem("WithRequires", (("x", _NAT),), _binary("==", x, _natural(0)),
                    _assert(_binary("==", x, _natural(0))),
                    contracts=(_contract("requires", _binary("==", x, _natural(0))),))
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Corelib.Init.Logic.eq" in emitted, "proof goal omitted propositional equality")
    ensure(
        "Corelib.Init.Logic.eq_refl" in emitted
        and "Corelib.Init.Logic.eq_sym" in emitted
        and "Corelib.Init.Logic.eq_trans" in emitted
        and "holdfast_Congr" in emitted,
        "assert and by-justifications omitted equality proof constructors",
    )
    for name, goal, proof, kind in (
            ("False", _binary("==", _natural(0), _natural(1)),
             _assert(_binary("==", _natural(0), _natural(1))), "type"),
            ("FalseByExpr", _binary("==", _natural(0), _natural(1)),
             _assert(_binary("==", _natural(0), _natural(1)), by=_natural(0)), "type"),
            ("FalseByBlock", _binary("==", _natural(0), _natural(0)),
             _assert(_binary("==", _natural(0), _natural(0)),
                     by_block=(_assert(_binary("==", _natural(1), _natural(1))),)), "type"),
            ("ObsoleteRefl", _binary("==", _natural(0), _natural(0)),
             _call("Refl", _natural(0)), "name"),
            ("NoProof", _binary("==", _natural(0), _natural(0)), None, "unsupported"),
            ("NotAProposition", _natural(0), _natural(0), "type")):
        wrong = _Fixture()
        wrong.theorem(name, (), goal, proof)
        _refuses(wrong, kind)


def _universes_and_scope() -> None:
    fixture = _Fixture("Universes")
    fixture.definition("Universe", _type("Type", _natural(1)), (), _type_value(_type("Type")))
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Type" in emitted, "type-valued definition lost its universe")
    wrong = _Fixture()
    wrong.definition("SelfTyped", _type("Type"), (), _type_value(_type("Type")))
    _refuses(wrong, "type")
    wrong = _Fixture()
    wrong.definition("Specialized", _T, (("value", _T),), _natural(1), _POLY)
    _refuses(wrong, "type")
    wrong = _Fixture()
    wrong.definition("UnboundIndex", _type("Vec", _NAT, _type("absent")), (),
                     _call("VNil", generics=(_NAT,)))
    _refuses(wrong, "name")


def _occurs_and_unresolved_inference() -> None:
    wrong = _Fixture()
    wrong.definition("SelfApplication", _NAT, (),
                     _let("unused", _lambda((("f", _type("_")),),
                                             _call("f", _variable("f"))), _natural(0)))
    _refuses(wrong, "type")
    wrong = _Fixture()
    wrong.definition("Ambiguous", _NAT, (),
                     _let("identity", _lambda((("x", _type("_")),), _variable("x")), _natural(0)))
    _refuses(wrong, "inference")
    wrong = _Fixture()
    _identity(wrong)
    wrong.definition("WrongDomain", _NAT, (),
                     _call("Identity", _boolean(True), generics=(_NAT,)))
    _refuses(wrong, "type")


def _definitional_conversion() -> None:
    fixture = _Fixture("Conversion")
    n = _variable("n")
    fixture.theorem("ZeroOnLeft", (("n", _NAT),),
                    _binary("==", _binary("+", _natural(0), n), n),
                    _assert(_binary("==", _binary("+", _natural(0), n), n)))
    identity = _group(_lambda((("value", _NAT),), _variable("value")))
    fixture.theorem("Beta", (("n", _NAT),), _binary("==", _call(identity, n), n),
                    _assert(_binary("==", _call(identity, n), n)))
    fixture.definition("ComputedLength", _type("Vec", _NAT,
                                               _group(_binary("+", _natural(0), _natural(1)))), (),
                       _call("VCons", _natural(4), _call("VNil", generics=(_NAT,))))
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Corelib.Init.Logic.eq_refl" in emitted, "definitional equality lost its proof constructor")
    # Nat.add recurses on its first operand, so variable n + 0 cannot convert to n in Vec lengths.
    # Equalizer proves the equality in Rocq with unchanged conversion and no arithmetic axioms.
    wrong = _Fixture()
    wrong.definition(
        "ZeroOnRightType",
        _type("Vec", _NAT, n),
        (("n", _NAT), ("xs", _type("Vec", _NAT, _group(_binary("+", n, _natural(0)))))),
        _variable("xs"),
    )
    _refuses(wrong, "type")
    wrong_arith = _Fixture()
    wrong_arith.theorem(
        "AddOneNotIdentity",
        (("n", _NAT),),
        _binary("==", _binary("+", n, _natural(1)), n),
        _assert(_binary("==", _binary("+", n, _natural(1)), n)),
    )
    _refuses(wrong_arith, "type")
    eq_fixture = _Fixture("EqualizerProof")
    eq_fixture.theorem(
        "ZeroOnRight",
        (("n", _NAT),),
        _binary("==", _binary("+", n, _natural(0)), n),
        _assert(_binary("==", _binary("+", n, _natural(0)), n)),
    )
    eq_source, eq_response = eq_fixture.response()
    eq_emitted = elaborate(eq_source, eq_response).gallina
    ensure(
        "holdfast_nat_add_0_r" in eq_emitted or "holdfast_npoly_sound" in eq_emitted,
        "ZeroOnRight must emit an explicit arithmetic proof term rather than bare eq_refl",
    )


def _products_and_lookup_computation() -> None:
    fixture = _Fixture("Elimination")
    fixture.definition("First", _NAT, (),
                       _member(_tuple(_natural(7), _boolean(True)), "Item1"))
    fixture.definition("Second", _BOOL, (),
                       _member(_tuple(_natural(7), _boolean(True)), "Item2"))
    fixture.definition("Third", _BOOL, (),
                       _member(_tuple(_natural(7), _natural(9), _boolean(False)), "Item3"))
    fixture.theorem("Projection", (),
                    _binary("==", _member(_tuple(_natural(7), _boolean(False)), "Item1"), _natural(7)),
                    _assert(_binary("==", _member(_tuple(_natural(7), _boolean(False)), "Item1"), _natural(7))))
    values = _call("VCons", _natural(7),
                   _call("VCons", _natural(9), _call("VNil", generics=(_NAT,))))
    fixture.theorem("LookupFirst", (),
                    _binary("==", _call("At", values, _call("FZero", generics=(_natural(1),))),
                            _natural(7)),
                    _assert(_binary("==", _call("At", values, _call("FZero", generics=(_natural(1),))),
                                    _natural(7))))
    fixture.theorem("LookupSecond", (),
                    _binary("==", _call("At", values,
                                        _call("FSucc", _call("FZero", generics=(_natural(0),)))),
                            _natural(9)),
                    _assert(_binary("==", _call("At", values,
                                                _call("FSucc", _call("FZero", generics=(_natural(0),)))),
                                    _natural(9))))
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Corelib.Init.Datatypes.fst" in emitted and "Corelib.Init.Datatypes.snd" in emitted,
           "product elimination omitted the selected ordinary projections")
    wrong = _Fixture()
    wrong.definition("NotAProduct", _NAT, (), _member(_natural(7), "Item1"))
    _refuses(wrong, "unsupported")
    wrong = _Fixture()
    wrong.definition("OutOfRange", _NAT, (), _member(_tuple(_natural(7), _boolean(True)), "Item3"))
    _refuses(wrong, "name")
    wrong = _Fixture()
    wrong.definition("LegacyFst", _NAT, (), _call("Fst", _tuple(_natural(7), _boolean(True))))
    _refuses(wrong, "name")
    wrong = _Fixture()
    wrong.theorem("WrongLookup", (),
                  _binary("==", _call("At", values, _call("FZero", generics=(_natural(1),))),
                          _natural(9)),
                  _assert(_binary("==", _call("At", values, _call("FZero", generics=(_natural(1),))),
                                  _natural(9))))
    _refuses(wrong, "type")


def _strict_protocol() -> None:
    fixture = _Fixture("Protocol")
    fixture.definition("Value", _NAT, (), _natural(1))
    source, response = fixture.response()
    with patch.object(elaborate_protocol, "sha256_bytes", wraps=elaborate_protocol.sha256_bytes) as digest:
        result = elaborate(source, response)
        digest.assert_called_once_with(source)
        ensure(result.source_sha256 == response["source_sha256"], "elaboration changed the checked source identity")
    for label, mutate in (
            ("unexpected response field", lambda raw: raw.update(extra=True)),
            ("Boolean schema", lambda raw: raw.update(schema=True)),
            ("stale source digest", lambda raw: raw.update(source_sha256="0" * 64)),
            ("schema one", lambda raw: raw.update(schema=1))):
        changed = copy.deepcopy(response)
        mutate(changed)
        try:
            elaborate(source, changed)
        except (TypeError, ValueError):
            pass
        except HoldFastError as error:
            ensure(error.kind == "protocol", f"{label} reached semantic checking")
        else:
            raise AssertionError(f"accepted {label}")
    for label in ("field", "literal", "Boolean span", "escaping span", "name"):
        changed = copy.deepcopy(response)
        root = cast("Node", changed["ast"])
        declaration = cast("list[Node]", root["declarations"])[0]
        value = cast("Node", declaration["value"])
        if label == "field":
            value["escape"] = "Axiom evil : False."
        elif label == "literal":
            value["value"] = "2"
        elif label == "Boolean span":
            value["span"] = [True, len(source)]
        elif label == "escaping span":
            value["span"] = [0, len(source)]
        else:
            cast("Node", declaration["name"])["text"] = "Injected."
        try:
            elaborate(source, changed)
        except (TypeError, ValueError):
            pass
        except HoldFastError as error:
            ensure(error.kind == "protocol", f"native {label} corruption reached semantics")
        else:
            raise AssertionError(f"accepted native {label} mutation")


def _malformed_role_containers() -> None:
    fixture = _Fixture("Roles")
    fixture.definition("Lambda", _function_type((("x", _NAT),), _NAT), (),
                       _lambda((("x", _NAT),), _variable("x")))
    source, response = fixture.response()
    mutations: list[tuple[str, Node]] = []
    for malformed in (None, {}, True, "declarations", [None]):
        changed = copy.deepcopy(response)
        cast("Node", changed["ast"])["declarations"] = malformed
        mutations.append(("declaration container", changed))
    for field in ("generics", "parameters", "result"):
        changed = copy.deepcopy(response)
        root = cast("Node", changed["ast"])
        declaration = cast("list[Node]", root["declarations"])[0]
        declaration[field] = None
        mutations.append((field, changed))
    changed = copy.deepcopy(response)
    root = cast("Node", changed["ast"])
    declaration = cast("list[Node]", root["declarations"])[0]
    value = cast("Node", declaration["value"])
    parameter = cast("list[Node]", value["parameters"])[0]
    parameter["kind"] = "generic_parameter"
    del parameter["grade"]
    parameter["mode"] = "ghost"
    mutations.append(("generic binder inside lambda parameters", changed))
    for label, changed in mutations:
        try:
            elaborate(source, changed)
        except (TypeError, ValueError):
            pass
        except HoldFastError as error:
            ensure(error.kind == "protocol", f"malformed {label} reached semantic checking")
        else:
            raise AssertionError(f"accepted malformed {label}")


def _contextual_holes() -> None:
    fixture = _Fixture("Open")
    fixture.definition("Components", _tuple(_NAT, _BOOL, types=True), (),
                       _tuple(_hole("?item"), _hole("?item")))
    x = _variable("n")
    prop = _binary("==", x, _natural(4))
    fixture.theorem("Bound", (("n", _NAT),), prop, _assert(prop, _hole("?bound")))
    fixture.definition("KnownOperand", _BOOL, (), _binary("==", _hole("?operand"), _natural(0)))
    source, tree = fixture.response()
    error = _refuses(fixture, "inference")
    ensure(isinstance(error, OpenGoalsError), "named holes lost the contextual refusal")
    goals = cast("OpenGoalsError", error).goals
    ensure([(goal.name, goal.expected) for goal in goals] == [
        ("?item", "Nat"), ("?item", "bool"), ("?bound", "Eq(Nat, n, 4)"), ("?operand", "Nat")],
        f"repeated names, product components or proof premise lost their own type: {goals}")
    lines = source.decode().splitlines()
    ensure(all(lines[goal.line - 1][goal.column - 1:].startswith(goal.name) for goal in goals)
           and goals[0].column != goals[1].column and "n: Nat" in goals[2].context,
           "named-hole locations or proof environment differ from the authored source")
    try:
        elaborate_package([(source, tree)])
    except HoldFastError as refused:
        ensure("?bound unresolved" in refused.message, "package build lost its goal details")
    else:
        raise AssertionError("a diagnostic placeholder escaped into a checked package")
    wrong = _Fixture()
    wrong.definition("Invalid", _NAT, (), _variable("missing"))
    wrong.definition("Later", _NAT, (), _hole("?later"))
    refused = _refuses(wrong, "name", "missing")
    ensure(isinstance(refused, OpenGoalsError) and refused.goals[0].expected is None,
           "a goal after a blocking error acquired an invented expected type")
    with patch("toolchain.elaborate_holes.MAX_GOAL_BYTES", 128):
        exhausted = _refuses(fixture, "limit", "diagnostic budget")
    ensure(isinstance(exhausted, OpenGoalsError) and exhausted.goals[-1].status == "limit"
           and exhausted.goals[-1].expected is None, "exhausted diagnostic rendering invented a judgment")
    many = _Fixture()
    for index in range(129):
        many.definition(f"Unknown{index}", _NAT, (), _hole())
    _refuses(many, "limit", "128 named-hole")


def _holes_unsupported_and_hygiene() -> None:
    wrong = _Fixture()
    wrong.definition("Unfinished", _NAT, (), _hole())
    _refuses(wrong, "inference")
    for role in ("requires", "ensures", "restores"):
        wrong = _Fixture()
        wrong.definition("Contract", _NAT, (), _natural(0),
                         contracts=(_contract(role, _boolean(True)),))
        _refuses(wrong, "unsupported")
    wrong = _Fixture()
    wrong.definition("Resource", _NAT, (("value", _modified("tracked", _NAT)),), _variable("value"))
    _refuses(wrong, "unsupported")
    wrong = _Fixture()
    effectful = _function_type((("value", _NAT),), _NAT, effects=(_type("Read"),))
    wrong.definition("Effects", _NAT, (("f", effectful),), _call("f", _natural(0)))
    _refuses(wrong, "unsupported")
    fixture = _Fixture("Gallina.Module")
    fixture.definition("Definition", _NAT, (("Check", _NAT),), _variable("Check"))
    source, response = fixture.response()
    result = elaborate(source, response)
    ensure("Module HoldFast_Gallina_Module." in result.gallina, "qualified module escaped hygiene")
    ensure("holdfast_d0_Definition" in result.gallina and "(Check :" not in result.gallina,
           "source names captured Gallina syntax")
    fixture = _Fixture("InternalNames")
    fixture.definition("holdfast_d1_Later", _NAT, (), _natural(1))
    fixture.definition("Later", _BOOL, (), _boolean(True))
    fixture.definition("Use", _NAT, (), _call("holdfast_d1_Later"))
    source, response = fixture.response()
    elaborate(source, response)

    wrong = _Fixture()
    wrong.definition("Value", _NAT, (), _natural(1))
    wrong.definition("Hidden", _NAT, (), _call("holdfast_d0_Value"))
    _refuses(wrong, "name")


def _source_limits() -> None:
    # The source-size guard must run before descending even a missing AST.
    with raises(HoldFastError, msg="oversized source accepted") as raised:
        elaborate(b" " * 65_537, {})
    ensure(raised.exception.kind == "limit", "oversized source reached protocol decoding")
    wrong = _Fixture()
    nested: Form = _natural(0)
    for _ in range(300):
        nested = _group(nested)
    wrong.definition("Deep", _NAT, (), nested)
    _refuses(wrong, "limit")


def _elaboration_budgets() -> None:
    fixture = _Fixture()
    fixture.theorem("Computed", (), _binary("==", _binary("+", _natural(1), _natural(1)), _natural(2)),
                    _assert(_binary("==", _binary("+", _natural(1), _natural(1)), _natural(2))))
    source, response = fixture.response()
    elaborate(source, response)
    for owner in ("MAX_WORK", "MAX_REDUCTIONS", "MAX_OUTPUT_BYTES"):
        with patch.object(language, owner, 0):
            _refuses(fixture, "limit")


def _pat_wild() -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("_")
        return fixture.node("wildcard_pattern", start)
    return form


def _pat_bind(name: str) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        return fixture.node("binding_pattern", start, name=fixture.name(name))
    return form


def _pat_unit() -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("()")
        return fixture.node("unit_pattern", start)
    return form


def _pat_group(inner: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("(")
        node = inner(fixture)
        fixture.write(")")
        return fixture.node("group_pattern", start, pattern=node)
    return form


def _pat_tuple(*patterns: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("(")
        nodes = fixture.forms(patterns)
        fixture.write(")")
        return fixture.node("tuple_pattern", start, patterns=nodes)
    return form


def _pat_bool(value: bool) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("true" if value else "false")
        return fixture.node("bool_pattern", start, value=value)
    return form


def _pat_nat(value: int, suffix: str = "") -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(f"{value}{suffix}")
        return fixture.node("nat_pattern", start, value=str(value), suffix=suffix)
    return form


def _pat_ctor(name: str, *arguments: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        ctor = fixture.name(name)
        if arguments:
            fixture.write("(")
            nodes = fixture.forms(arguments)
            fixture.write(")")
        else:
            nodes = []
        return fixture.node("constructor_pattern", start, name=ctor, arguments=nodes)
    return form


def _let_pattern(pattern: Form, value: Form, body: Form, *, block: bool = False) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        if block:
            fixture.write("{ ")
            local_start = fixture.offset
            fixture.write("let ")
            pat_node = pattern(fixture)
            fixture.write(" = ")
            val_node = value(fixture)
            fixture.write(";")
            local_node = fixture.node("let_pattern", local_start, pattern=pat_node, value=val_node)
            fixture.write(" ")
            ret_start = fixture.offset
            fixture.write("return ")
            out_node = body(fixture)
            fixture.write(";")
            ret_node = fixture.node("return", ret_start, value=out_node)
            fixture.write(" }")
            return fixture.node("block", start, statements=[local_node, ret_node])
        fixture.write("let ")
        pat_node = pattern(fixture)
        fixture.write(" = ")
        val_node = value(fixture)
        local_node = fixture.node("let_pattern", start, pattern=pat_node, value=val_node)
        fixture.write(" in ")
        out_node = body(fixture)
        return fixture.node("let_expression", start, binding=local_node, body=out_node)
    return form


def _match_expr(value: Form, arms: tuple[tuple[Form, Form], ...],
                motive: tuple[str, Form] | None = None, *, trailing: bool = False) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("match (")
        scrutinee = value(fixture)
        fixture.write(")")
        motive_node = None
        if motive is not None:
            fixture.write(" ")
            motive_start = fixture.offset
            fixture.write("as ")
            binder = fixture.name(motive[0])
            fixture.write(" : ")
            motive_type = motive[1](fixture)
            motive_node = fixture.node("match_motive", motive_start, name=binder, type=motive_type)
        fixture.write(" {")
        case_nodes: list[Node] = []
        for index, (pat, body) in enumerate(arms):
            if index:
                fixture.write(",")
            fixture.write(" ")
            case_start = fixture.offset
            pat_node = pat(fixture)
            fixture.write(" => ")
            body_node = body(fixture)
            case_nodes.append(fixture.node("expression_case", case_start, pattern=pat_node, value=body_node))
        if arms and trailing:
            fixture.write(",")
        if arms:
            fixture.write(" ")
        fixture.write("}")
        return fixture.node("match_expression", start, value=scrutinee, motive=motive_node, cases=case_nodes)
    return form


def _match_stmt(value: Form, arms: tuple[tuple[Form, Form], ...],
                motive: tuple[str, Form] | None = None, *, assert_arms: bool = False) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("{ ")
        match_start = fixture.offset
        fixture.write("match (")
        scrutinee = value(fixture)
        fixture.write(")")
        motive_node = None
        if motive is not None:
            fixture.write(" ")
            motive_start = fixture.offset
            fixture.write("as ")
            binder = fixture.name(motive[0])
            fixture.write(" : ")
            motive_type = motive[1](fixture)
            motive_node = fixture.node("match_motive", motive_start, name=binder, type=motive_type)
        fixture.write(" {")
        case_nodes: list[Node] = []
        for pat, body in arms:
            fixture.write(" ")
            case_start = fixture.offset
            pat_node = pat(fixture)
            fixture.write(" => ")
            if assert_arms:
                stmt_node = body(fixture)
                case_nodes.append(fixture.node("case", case_start, pattern=pat_node, statements=[stmt_node]))
            else:
                ret_start = fixture.offset
                fixture.write("return ")
                body_node = body(fixture)
                fixture.write(";")
                ret_node = fixture.node("return", ret_start, value=body_node)
                case_nodes.append(fixture.node("case", case_start, pattern=pat_node, statements=[ret_node]))
        if arms:
            fixture.write(" ")
        fixture.write("}")
        match_node = fixture.node("match", match_start, value=scrutinee, motive=motive_node, cases=case_nodes)
        fixture.write(" }")
        return fixture.node("block", start, statements=[match_node])
    return form


def _pattern_matching_and_destructuring() -> None:
    fixture = _Fixture("Patterns")
    fixture.definition(
        "Swap", _tuple(_type("U"), _T, types=True),
        (("pair", _tuple(_T, _type("U"), types=True)),),
        _let_pattern(_pat_tuple(_pat_bind("left"), _pat_bind("right")),
                     _variable("pair"),
                     _tuple(_variable("right"), _variable("left"))),
        (*_POLY, ("type", "U", None)),
    )
    fixture.function(
        "NestedSum", _NAT,
        (("triple", _tuple(_NAT, _NAT, _NAT, types=True)), ("token", _type("Unit"))),
        _let_pattern(
            _pat_unit(), _variable("token"),
            _let_pattern(
                _pat_group(_pat_tuple(_pat_bind("a"), _pat_wild(), _pat_bind("c"))),
                _variable("triple"),
                _binary("+", _variable("a"), _variable("c")),
                block=True,
            ),
            block=True,
        ),
        block=True,
    )
    fixture.definition(
        "Predecessor", _NAT, (("value", _NAT),),
        _match_expr(
            _variable("value"),
            ((_pat_nat(0), _natural(0)),
             (_pat_ctor("Succ", _pat_bind("previous")), _variable("previous"))),
            trailing=True,
        ),
    )
    fixture.definition(
        "ClassifyNat", _NAT, (("value", _NAT),),
        _match_expr(
            _variable("value"),
            ((_pat_nat(0), _natural(10)),
             (_pat_nat(1), _natural(20)),
             (_pat_ctor("Succ", _pat_ctor("Succ", _pat_bind("rest"))), _variable("rest"))),
        ),
    )
    fixture.function(
        "ClassifyPair", _NAT, (("item", _tuple(_BOOL, _NAT, types=True)),),
        _match_stmt(
            _variable("item"),
            ((_pat_tuple(_pat_bool(True), _pat_nat(0)), _natural(1)),
             (_pat_tuple(_pat_bool(True), _pat_ctor("Succ", _pat_bind("k"))),
              _binary("+", _variable("k"), _natural(2))),
             (_pat_tuple(_pat_bool(False), _pat_wild()), _natural(0))),
        ),
        block=True,
    )
    fixture.constant(
        "StaticMatched", _NAT,
        _call("ClassifyNat", _call("NestedSum", _tuple(_natural(1), _natural(9), _natural(1)), _unit())),
    )
    fixture.theorem(
        "PredecessorStep", (("value", _NAT),),
        _binary("==", _call("Predecessor", _call("Succ", _variable("value"))), _variable("value")),
        _assert(_binary("==", _call("Predecessor", _call("Succ", _variable("value"))), _variable("value"))),
    )
    fixture.theorem(
        "StaticMatchedValue", (),
        _binary("==", _variable("StaticMatched"), _natural(0)),
        _assert(_binary("==", _variable("StaticMatched"), _natural(0))),
    )
    fixture.definition(
        "Not", _BOOL, (("flag", _BOOL),),
        _match_expr(
            _variable("flag"),
            ((_pat_bool(True), _boolean(False)),
             (_pat_bool(False), _boolean(True))),
        ),
    )
    fixture.theorem(
        "BoolInvolution", (("flag", _BOOL),),
        _binary("==", _call("Not", _call("Not", _variable("flag"))), _variable("flag")),
        _match_stmt(
            _variable("flag"),
            ((_pat_bool(True),
              _assert(_binary("==", _call("Not", _call("Not", _boolean(True))), _boolean(True)))),
             (_pat_bool(False),
              _assert(_binary("==", _call("Not", _call("Not", _boolean(False))), _boolean(False))))),
            assert_arms=True,
        ),
    )
    fixture.theorem(
        "UnitEta", (("token", _type("Unit")),),
        _binary("==", _variable("token"), _unit()),
        _match_stmt(
            _variable("token"),
            ((_pat_unit(), _assert(_binary("==", _unit(), _unit()))),),
            motive=("current", _computed(_call("Eq", _variable("current"), _unit()))),
            assert_arms=True,
        ),
    )
    fixture.theorem(
        "PairEta", (("pair", _tuple(_T, _type("U"), types=True)),),
        _binary("==", _variable("pair"),
                _tuple(_member(_variable("pair"), "Item1"), _member(_variable("pair"), "Item2"))),
        _match_stmt(
            _variable("pair"),
            ((_pat_tuple(_pat_bind("left"), _pat_bind("right")),
              _assert(_binary("==", _tuple(_variable("left"), _variable("right")),
                              _tuple(_member(_tuple(_variable("left"), _variable("right")), "Item1"),
                                     _member(_tuple(_variable("left"), _variable("right")), "Item2"))))),),
            motive=("whole", _computed(_call("Eq", _variable("whole"),
                                             _tuple(_member(_variable("whole"), "Item1"),
                                                    _member(_variable("whole"), "Item2"))))),
            assert_arms=True,
        ),
        (*_POLY, ("type", "U", None)),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Corelib.Init.Datatypes.O =>" in emitted and "Corelib.Init.Datatypes.S " in emitted,
           "Nat match lost its constructor branches")
    ensure("@Corelib.Init.Datatypes.pair _ _" in emitted,
           "product match lost its pair elimination branch")


def _pattern_matching_refusals_and_protocol() -> None:
    for ending in (b",)", b" /*\r\n*/)", b" // last\r)"):
        forged = _Fixture("Layout")
        node = _pat_tuple(_pat_bind("x"), _pat_bind("y"))(forged)
        spelling = forged.text.encode()[:-1] + ending
        cast("list[int]", node["span"])[1] = len(spelling)
        with raises(HoldFastError, msg="accepted a forged tuple pattern layout") as failure:
            _SurfaceSyntaxDecoder(spelling).visit(node, (0, len(spelling)))
        ensure(failure.exception.kind == "protocol" and "trailing comma" in failure.exception.message,
               "tuple pattern escaped the layout check")

    for singleton in (_tuple(_NAT, types=True), _tuple(_natural(1)), _pat_tuple(_pat_bind("x"))):
        forged = _Fixture("Singleton")
        node = singleton(forged)
        source_bytes = forged.text.encode()
        for ending in (b")", b",)"):
            spelling = source_bytes[:-1] + ending
            cast("list[int]", node["span"])[1] = len(spelling)
            with raises(HoldFastError, msg="accepted a forged singleton tuple") as failure:
                _SurfaceSyntaxDecoder(spelling).visit(node, (0, len(spelling)))
            ensure(failure.exception.kind == "protocol" and "at least two" in failure.exception.message,
                   "singleton escaped the tuple arity check")

    for selected in (True, False):
        missing = _Fixture("BooleanCoverage")
        missing.definition("Only", _NAT, (("flag", _BOOL),),
                           _match_expr(_variable("flag"), ((_pat_bool(selected), _natural(0)),)))
        _refuses(missing, "type", f"missing pattern case '{str(not selected).lower()}'")

    for name, body, kind, fragment in (
        ("NonExhaustiveZero", _match_expr(_variable("value"), ((_pat_nat(0), _natural(0)),)),
         "type", "missing pattern case 'Succ(_)'"),
        ("NonExhaustiveOne", _match_expr(_variable("value"),
                                         ((_pat_nat(0), _natural(0)), (_pat_nat(1), _natural(1)))),
         "type", "non-exhaustive"),
        ("NonExhaustiveSucc", _match_expr(_variable("value"),
                                          ((_pat_ctor("Succ", _pat_bind("k")), _variable("k")),)),
         "type", "missing pattern case '0'"),
        ("EmptyMatch", _match_expr(_variable("value"), ()), "type", "non-exhaustive"),
        ("RefutableLocal", _let_pattern(_pat_ctor("Succ", _pat_bind("k")), _variable("value"), _variable("k")),
         "type", "irrefutable"),
        ("RefutableTupleLocal", _let_pattern(_pat_tuple(_pat_nat(0), _pat_bind("k")),
                                             _tuple(_variable("value"), _variable("value")), _variable("k")),
         "type", "irrefutable"),
        ("DuplicateTupleBinder", _let_pattern(_pat_tuple(_pat_bind("x"), _pat_bind("x")),
                                              _tuple(_variable("value"), _variable("value")), _variable("x")),
         "name", "duplicate"),
        ("DuplicateMatchBinder", _match_expr(_tuple(_variable("value"), _variable("value")),
                                             ((_pat_tuple(_pat_bind("x"), _pat_bind("x")), _variable("x")),)),
         "name", "duplicate"),
        ("UnknownConstructor", _match_expr(_variable("value"), ((_pat_ctor("Missing", _pat_bind("k")), _variable("k")),)),
         "name", "unknown constructor"),
        ("IndexedConstructor", _match_expr(_variable("value"), ((_pat_ctor("VNil"), _natural(0)),)),
         "unsupported", "indexed elimination"),
        ("WrongSuccArity", _match_expr(_variable("value"),
                                       ((_pat_nat(0), _natural(0)),
                                        (_pat_ctor("Succ", _pat_bind("a"), _pat_bind("b")), _variable("a")))),
         "type", "expects 1"),
        ("WrongPatternType", _match_expr(_variable("value"),
                                         ((_pat_bool(True), _natural(1)), (_pat_bool(False), _natural(0)))),
         "type", ""),
        ("NotAProductScrutinee", _let_pattern(_pat_tuple(_pat_bind("a"), _pat_bind("b")),
                                              _variable("value"), _variable("a")),
         "type", "product"),
        ("PatternBoundLimit", _match_expr(_variable("value"),
                                          ((_pat_nat(65), _natural(1)), (_pat_wild(), _natural(0)))),
         "limit", "structural bound"),
    ):
        wrong = _Fixture("PatternRefusals")
        wrong.definition(name, _NAT, (("value", _NAT),), body)
        _refuses(wrong, kind, fragment)

    fixture = _Fixture("PatternProtocol")
    fixture.definition(
        "Valid", _NAT, (("pair", _tuple(_NAT, _NAT, types=True)),),
        _let_pattern(_pat_tuple(_pat_bind("a"), _pat_bind("b")), _variable("pair"),
                     _match_expr(_variable("a"),
                                 ((_pat_nat(0), _variable("b")),
                                  (_pat_ctor("Succ", _pat_bind("k")), _variable("k"))))),
    )
    source, response = fixture.response()
    elaborate(source, response)

    tampered = copy.deepcopy(response)
    declaration = cast("list[Node]", cast("Node", tampered["ast"])["declarations"])[0]
    let_expr = cast("Node", declaration["value"])
    let_pat = cast("Node", let_expr["binding"])
    tuple_pat = cast("Node", let_pat["pattern"])
    first_bind = cast("list[Node]", tuple_pat["patterns"])[0]
    cast("Node", first_bind["name"])["text"] = "_"
    with raises(HoldFastError, msg="accepted binding_pattern with wildcard text") as raised:
        elaborate(source, tampered)
    ensure(raised.exception.kind == "protocol", "wildcard inside binding_pattern reached semantics")


def _string_literal(spelling: str) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(spelling)
        return fixture.node("string", start, value=spelling)
    return form


def _frozen_static_tables() -> None:
    fixture = _Fixture("FrozenTables")
    row = _type("Vec", _NAT, _natural(2))
    table = _type("Vec", row, _natural(1))
    fixture.definition("Row", row, (), _string_literal('"é"'))
    fixture.constant("Table", table, _call("VCons", _call("Row"), _call("VNil", generics=(row,))))
    fixture.function("Local", row, (),
                     _local_constant("Entry", row, _call("Row"), _variable("Entry")), block=True)
    gallina = elaborate(*fixture.response()).gallina
    value, witness = gallina.split("Definition holdfast_d1_Table :", 1)[1].split("Definition holdfast_d1_Table_freeze", 1)
    ensure("holdfast_d0_Row" not in value and "(195 :" in value and "(169 :" in value,
           "nested table retained a call or lost the UTF-8 octets")
    ensure("holdfast_d0_Row" in witness.split(":= eq_refl.", 1)[0] and "holdfast_freeze_check_" in witness,
           "conversion checks lost the originally interpreted row or the local freeze")

    for size in (31, 32):
        fixture = _Fixture()
        row = _type("Vec", _NAT, _natural(size))
        fixture.constant("Row", row, _string_literal('"' + "a" * size + '"'))
        fixture.constant("Rows", _type("Vec", row, _natural(2)),
                         _call("VCons", _variable("Row"),
                               _call("VCons", _variable("Row"), _call("VNil", generics=(row,)))))
        if size == 31:
            elaborate(*fixture.response())
        else:
            _refuses(fixture, "limit", "exceeds 64 vector slots")

    fixture = _Fixture()
    unrepresented = _type("Span", _type("byte"))
    fixture.constant("Empty", _type("Vec", unrepresented, _natural(0)), _call("VNil", generics=(unrepresented,)))
    _refuses(fixture, "unsupported", "a scalar or a length-indexed vector")

    fixture = _Fixture()
    fixture.definition("Erased", _NAT, (), _variable("hidden"), (("ghost", "hidden", _NAT),))
    fixture.constant("Table", _type("Vec", _NAT, _natural(1)),
                     _call("VCons", _call("Erased", generics=(_natural(3),)), _call("VNil", generics=(_NAT,))))
    _refuses(fixture, "type", "erased parameter")

    fixture = _Fixture()
    fixture.function("Other", _NAT, (), _natural(5))
    fixture.function("Dynamic", _NAT, (), _call("Other"), contracts=(_effects_clause(_call("calls", _variable("Other"))),))
    fixture.function("Wrapper", _NAT, (), _call("Dynamic"))
    fixture.function("Plain", _NAT, (), _call("Other"))
    fixture.definition("Apply", _T, (("f", _function_type((("v", _T),), _T)), ("x", _T)),
                       _call("f", _variable("x")), _POLY)
    fixture.function("Inc", _NAT, (("n", _NAT),), _binary("+", _variable("n"), _natural(1)),
                     contracts=(_effects_clause(_variable("none")),))
    for operand in (_call("Dynamic"), _call("Wrapper"),
                    _call(_group(_if_expr(_boolean(True), _variable("Other"), _variable("Dynamic"))))):
        bad = copy.deepcopy(fixture)
        bad.constant("Table", _type("Vec", _NAT, _natural(1)),
                     _call("VCons", operand, _call("VNil", generics=(_NAT,))))
        _refuses(bad, "type", "empty effect footprint")
    for contracts in ((), (_effects_clause(_call("reads", _variable("this"))),)):
        method = _Fixture("ReceiverRead")
        _record_with_members(method, "Counter", (("Value", _NAT),),
                             (_record_fn_member("Read", _NAT, (), _variable("Value"), contracts=contracts),))
        method.constant("Entry", _NAT, _call(_member(_call("Counter", _natural(3)), "Read")))
        _refuses(method, "type", "empty effect footprint")
    fixture.constant("Result", _NAT, _call("Apply", _variable("Inc"), _call("Plain")))
    fixture.constant("Choice", _NAT, _call(_group(_if_expr(_boolean(True), _variable("Other"), _variable("Plain")))))
    accepted = elaborate(*fixture.response()).gallina
    ensure("(6 :" in accepted.split("_Result :", 1)[1] and "(5 :" in accepted.split("_Choice :", 1)[1],
           "a pure higher-order specialization or public helper lost its static result")


def _interpolated_literal(*parts: str | Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        holes = []
        for part in parts:
            if isinstance(part, str):
                fixture.write(part)
            else:
                holes.append(part(fixture))
        return fixture.node("interpolated_string", start, value=fixture.text.encode()[start:].decode(), holes=holes)
    return form


def _member(receiver: Form, member_name: str) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        value = receiver(fixture)
        fixture.write(".")
        name = fixture.name(member_name)
        return fixture.node("member", start, value=value, name=name)
    return form


def _ref_arg(inner: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        operator = fixture.name("ref")
        fixture.write(" ")
        value = inner(fixture)
        return fixture.node("unary", start, operator=operator, value=value)
    return form


def _raw_strings_and_checked_formatting() -> None:
    fixture = _Fixture("CheckedFormatting")
    raw_multiline = '"""\n    [demo-hdr]\n    """'
    fixture.definition("HeaderTag", _type("Vec", _NAT, _natural(10)), (), _string_literal(raw_multiline))
    fixture.constant("HeaderBytes", _NAT, _member(_call("HeaderTag"), "ByteLength"))
    fixture.definition(
        "FormatPacket",
        _type("TextBuilder", _natural(36)),
        (("id", _NAT), ("ok", _BOOL)),
        _call(
            _member(
                _call(
                    _member(_call(_member(_variable("TextBuilder", _natural(36)), "Empty")), "Write"),
                    _interpolated_literal('$"hdr={', _call("HeaderTag"), '} "'),
                ),
                "Write",
            ),
            _interpolated_literal('$"id=0x{', _variable("id"), ":x4} ok={", _variable("ok"), '}"'),
        ),
    )
    fixture.theorem(
        "DedentedLength",
        (),
        _binary("==", _variable("HeaderBytes"), _natural(10)),
        _assert(_binary("==", _variable("HeaderBytes"), _natural(10))),
    )
    fixture.theorem(
        "PacketWrites32",
        (),
        _binary("==", _member(_call("FormatPacket", _natural(42), _boolean(True)), "Written"), _natural(32)),
        _assert(_binary("==", _member(_call("FormatPacket", _natural(42), _boolean(True)), "Written"), _natural(32))),
    )
    fixture.definition(
        "Scale",
        _NAT,
        (("factor", _NAT), ("value", _NAT)),
        _binary("*", _variable("factor"), _variable("value")),
    )
    fixture.record("Holder", (("b", _NAT),))
    fixture.definition(
        "FormatComputed",
        _type("TextBuilder", _natural(48)),
        (("b", _type("TextBuilder", _natural(48))), ("holder", _type("Holder")), ("id", _NAT), ("ok", _BOOL)),
        _call(
            _member(_variable("b"), "Write"),
            _interpolated_literal(
                '$"next=0x{', _binary("+", _variable("id"), _natural(1)), ":x4} scaled=0x{",
                _call("Scale", _natural(2), _member(_variable("holder"), "b"), labels=("factor", "value")),
                ":x4} cond={", _if_expr(_variable("ok"), _boolean(True), _boolean(False)), '}"'
            ),
        ),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("holdfast_TextBuilder" in emitted and "holdfast_FormatStep" in emitted,
           "elaborated Gallina lost TextBuilder or FormatStep definitions")

    standalone = _Fixture("StandaloneInterpolated")
    standalone.definition("Wrong", _type("Vec", _NAT, _natural(3)), (), _interpolated_literal('$"abc"'))
    _refuses(standalone, "type", ".Write(")

    wrong_arity = _Fixture("WrongArity")
    wrong_arity.definition(
        "Wrong",
        _type("TextBuilder", _natural(16)),
        (("b", _type("TextBuilder", _natural(16))),),
        _call(_member(_variable("b"), "Write"), _variable("b"), _interpolated_literal('$"ok"')),
    )
    _refuses(wrong_arity, "type", "TextBuilder.Write requires")

    alias_read = _Fixture("AliasRead")
    alias_read.definition(
        "Wrong",
        _type("TextBuilder", _natural(16)),
        (("b", _type("TextBuilder", _natural(16))),),
        _call(
            _member(_variable("b"), "Write"),
            _interpolated_literal('$"n={', _binary("+", _member(_variable("b"), "Written"), _natural(1)), ':x4}"'),
        ),
    )
    _refuses(alias_read, "type", "alias")

    snapshot = _Fixture("FormatSnapshot")
    count = _member(_variable("b"), "Written")
    snapshot.function(
        "WriteLength",
        _type("TextBuilder", _natural(16)),
        (("b", _type("TextBuilder", _natural(16))),),
        _block_stmts(
            _let_stmt("writtenBeforeFormat", count),
            _return_stmt(_call(
                _member(_variable("b"), "Write"),
                _interpolated_literal('$"n={', _variable("writtenBeforeFormat"), ':x4}"'),
            )),
        ),
        block=True,
    )
    ensure("holdfast_Written" in elaborate(*snapshot.response()).gallina,
           "a previously evaluated count still conflicts with the formatting loan")

    count_conflict = _Fixture("FormatSnapshotHint")
    count_conflict.definition(
        "WriteLength",
        _type("TextBuilder", _natural(16)),
        (("b", _type("TextBuilder", _natural(16))),),
        _call(_member(_variable("b"), "Write"), _interpolated_literal('$"n={', _member(_variable("b"), "Written"), ':x4}"')),
    )
    _refuses(count_conflict, "type", "exclusive 'ref' target loan starts at line")
    _refuses(count_conflict, "type", 'let writtenBeforeFormat = b.Written in b.Write($"n={writtenBeforeFormat:x4}")')

    target_type = _type("TextBuilder", _natural(16))
    parameters = (("b", target_type), ("writtenBeforeFormat", _NAT))
    collision = _Fixture("FormatSnapshotCapture")
    original = _call(_member(_variable("b"), "Write"),
                     _interpolated_literal('$"n={', count, ':x4}"'))
    collision.function("Write", target_type, parameters, original)
    error = _refuses(collision, "type", "let writtenBeforeFormat2 = b.Written")
    conflicting_line = collision.text.splitlines()[error.line - 1]
    ensure(conflicting_line[error.column - 1:].startswith("b.Written:x4}"), "format conflict did not select the later read")
    fixed = _Fixture("FormatSnapshotCapture")
    fixed_call = _call(_member(_variable("b"), "Write"),
                       _interpolated_literal('$"n={', _variable("writtenBeforeFormat2"), ':x4}"'))
    fixed.function("Write", target_type, parameters, _group(_let("writtenBeforeFormat2", count, fixed_call)))
    fixed_source, fixed_ast = fixed.response()
    ensure(error.message.split("Snapshot the count before borrowing: ")[1] in fixed_source.decode(),
           "the displayed repair differs from the checked source")
    explicit = _Fixture("FormatSnapshotCapture")
    explicit.function("Write", target_type, parameters,
                      _block_stmts(_let_stmt("writtenBeforeFormat2", count), _return_stmt(fixed_call)), block=True)
    ensure(elaborate(fixed_source, fixed_ast).gallina.split("\n", 2)[2] == elaborate(*explicit.response()).gallina.split("\n", 2)[2],
           "suggested snapshot changed the explicitly staged calculation")

    multiple = _Fixture("TwoConflictingReads")
    multiple.function("Write", target_type, parameters, _call(
        _member(_variable("b"), "Write"),
        _interpolated_literal('$"{', count, ":x4} {", count, ':x4}"'),
    ))
    ensure("Snapshot the count" not in _refuses(multiple, "type", "cannot alias").message,
           "a partial fix was suggested for a template with two conflicting reads")

    bad_hole_syntax = _Fixture("BadHoleSyntax")
    bad_hole_syntax.definition(
        "Wrong",
        _type("TextBuilder", _natural(16)),
        (("b", _type("TextBuilder", _natural(16))), ("id", _NAT)),
        _call(
            _member(_variable("b"), "Write"),
            _interpolated_literal('$"n={id + :x4}"'),
        ),
    )
    _refuses(bad_hole_syntax, "protocol", "hole")


def _if_expr(condition: Form, then_branch: Form, else_branch: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("if (")
        cond_node = condition(fixture)
        fixture.write(") ")
        then_node = then_branch(fixture)
        fixture.write(" else ")
        else_node = else_branch(fixture)
        return fixture.node("if_expression", start, condition=cond_node, **{"then": then_node, "else": else_node})
    return form


def _with_expr(value: Form, updates: tuple[tuple[str, Form], ...]) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        val_node = value(fixture)
        fixture.write(" with { ")
        update_nodes: list[Node] = []
        for index, (fname, fval) in enumerate(updates):
            if index:
                fixture.write(", ")
            ustart = fixture.offset
            name_node = fixture.name(fname)
            fixture.write(" = ")
            fval_node = fval(fixture)
            update_nodes.append(fixture.node("field_update", ustart, name=name_node, value=fval_node))
        fixture.write(" }")
        return fixture.node("with_expression", start, value=val_node, updates=update_nodes)
    return form


def _is_expr(value: Form, pattern: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        val_node = value(fixture)
        fixture.write(" is ")
        pat_node = pattern(fixture)
        return fixture.node("is", start, value=val_node, pattern=pat_node)
    return form


def _pat_labeled(label: str, pattern: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        lbl_node = fixture.name(label)
        fixture.write(": ")
        pat_node = pattern(fixture)
        return fixture.node("labeled_pattern", start, label=lbl_node, pattern=pat_node)
    return form


def _pattern_conjunctions() -> None:
    match = _is_expr(_variable("value"), _pat_ctor("Succ", _pat_bind("n")))
    guard = _binary("&&", match, _binary(">", _variable("n"), _natural(1)))
    params = (("value", _NAT),)
    fixture = _Fixture("PatternConjunction")
    fixture.function(
        "Pick", _NAT, params, _block_stmts(
            _var_stmt("answer", _natural(0)),
            _if_stmt(guard, _block_stmts(_assign_stmt(_variable("answer"), "=", _variable("n")))),
            _return_stmt(_variable("answer")),
        ), block=True,
    )
    fixture.definition("Guard", _BOOL, params, guard)
    fixture.definition("PickExpression", _NAT, params, _if_expr(guard, _variable("n"), _natural(0)))
    fixture.function(
        "PickLoop", _NAT, params, _block_stmts(
            _var_stmt("answer", _natural(0)),
            _foreach_range("i", _natural(0), _natural(1), (
                _if_stmt(guard, _block_stmts(_assign_stmt(_variable("answer"), "=", _variable("n")))),
            )),
            _return_stmt(_variable("answer")),
        ), block=True,
    )
    fixture.union("Option", (("None", ()), ("Some", (("Value", _T),))), generics=_POLY)
    opt = _type("Option", _BOOL)
    propagated = _binary("&&", match, _binary("==", _propagate(_variable("other")),
                                               _binary(">", _variable("n"), _natural(0))))
    fixture.function(
        "GuardOptional", opt, (*params, ("other", opt)), _block_stmts(
            _let_stmt("passed", propagated), _return_stmt(_call("Some", _variable("passed"))),
        ), block=True,
    )
    for index, (value, flag, expected) in enumerate((
        (0, _variable("None", _BOOL), _call("Some", _boolean(False))),
        (2, _variable("None", _BOOL), _group(_variable("None", _BOOL))),
        (3, _call("Some", _boolean(True)), _call("Some", _boolean(True))),
    )):
        equality = _binary("==", _call("GuardOptional", _natural(value), flag), expected)
        fixture.theorem(f"Propagate{index}", (), equality, _assert(equality))
    for value, result in ((4, 3), (2, 0), (0, 0)):
        for name in ("Pick", "PickExpression", "PickLoop", "Guard"):
            expected = _boolean(result != 0) if name == "Guard" else _natural(result)
            equality = _binary("==", _call(name, _natural(value)), expected)
            fixture.theorem(f"{name}At{value}", (), equality, _assert(equality))
    elaborate(*fixture.response())
    for name, body in (
        ("ElseEscape", _if_expr(guard, _natural(0), _variable("n"))),
        ("LeftEscape", _if_expr(_binary("&&", _binary(">", _variable("n"), _natural(0)), match),
                                _natural(1), _natural(0))),
        ("OrEscape", _if_expr(_binary("||", match, _binary(">", _variable("n"), _natural(0))),
                              _natural(1), _natural(0))),
    ):
        invalid = _Fixture(name)
        invalid.definition("Wrong", _NAT, params, body)
        _refuses(invalid, "name", "n")
    missing = _Fixture("MissingGuardedOutput")
    missing.function("Wrong", _type("Unit"), (*params, ("dst", _modified("out", _NAT))), _block_stmts(
        _if_stmt(guard, _block_stmts(_assign_stmt(_variable("dst"), "=", _variable("n")))), _return_stmt(),
    ), block=True)
    _refuses(missing, "type", "initialized")


def _pattern_guard_mutation() -> None:
    def fixture_with_touch() -> _Fixture:
        fixture = _Fixture("BorrowedPatternState")
        fixture.function("Touch", _BOOL, (("dst", _modified("ref", _NAT)),), _block_stmts(
            _assign_stmt(_variable("dst"), "=", _natural(1)), _return_stmt(_boolean(True)),
        ), block=True)
        return fixture

    pattern = _is_expr(_variable("value"), _pat_ctor("Succ", _pat_bind("n")))
    guard = _binary("&&", pattern, _call("Touch", _ref_arg(_variable("dst"))))
    fixture = fixture_with_touch()
    fixture.function("Set", _type("Unit"), (("value", _NAT), ("dst", _modified("ref", _NAT))), _block_stmts(
        _if_stmt(guard, _block_stmts(_return_stmt()), _block_stmts(_return_stmt())),
    ), block=True)
    fixture.function("Observe", _NAT, (("value", _NAT),), _block_stmts(
        _var_stmt("dst", _natural(0)), _expr_stmt(_call("Set", _variable("value"), _ref_arg(_variable("dst")))),
        _return_stmt(_variable("dst")),
    ), block=True)
    for value, expected in ((0, 0), (2, 1)):
        claim = _binary("==", _call("Observe", _natural(value)), _natural(expected))
        fixture.theorem(f"ObserveAt{value}", (), claim, _assert(claim))
    elaborate(*fixture.response())
    for value_expression in (guard, _if_expr(guard, _variable("n"), _natural(0))):
        invalid = fixture_with_touch()
        invalid.function("Wrong", _NAT, (("value", _NAT),), _block_stmts(
            _var_stmt("dst", _natural(0)), _let_stmt("ignored", value_expression), _return_stmt(_variable("dst")),
        ), block=True)
        _refuses(invalid, "unsupported", "mutable loan update")


def _let_else_block(pattern: Form, value: Form, otherwise: Form, body: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("{ ")
        le_start = fixture.offset
        fixture.write("let ")
        pat_node = pattern(fixture)
        fixture.write(" = ")
        val_node = value(fixture)
        fixture.write(" else ")
        else_start = fixture.offset
        fixture.write("{ ")
        else_ret_start = fixture.offset
        fixture.write("return ")
        else_val = otherwise(fixture)
        fixture.write(";")
        else_ret = fixture.node("return", else_ret_start, value=else_val)
        fixture.write(" }")
        else_blk = fixture.node("block", else_start, statements=[else_ret])
        le_node = fixture.node("let_else", le_start, pattern=pat_node, value=val_node, **{"else": else_blk})
        fixture.write(" ")
        ret_start = fixture.offset
        fixture.write("return ")
        out_val = body(fixture)
        fixture.write(";")
        ret_node = fixture.node("return", ret_start, value=out_val)
        fixture.write(" }")
        return fixture.node("block", start, statements=[le_node, ret_node])
    return form


def _records_properties_updates_guards_and_expressions() -> None:
    fixture = _Fixture("Ergonomics")
    fixture.record(
        "Counter",
        (("Value", _NAT), ("Limit", _NAT)),
        properties=(
            ("AtLimit", _BOOL, _binary(">=", _member(_variable("this"), "Value"), _member(_variable("this"), "Limit"))),
            ("Remaining", _NAT, _call(_member(_variable("Nat"), "SaturatingSub"),
                                      _member(_variable("this"), "Limit"), _member(_variable("this"), "Value"))),
        ),
    )
    fixture.property_decl("DefaultStep", _NAT, _natural(1))
    fixture.definition(
        "Advance",
        _type("Counter"),
        (("counter", _type("Counter")), ("step", _NAT)),
        _if_expr(
            _member(_variable("counter"), "AtLimit"),
            _variable("counter"),
            _with_expr(
                _variable("counter"),
                (("Value", _binary("+", _member(_variable("counter"), "Value"), _variable("step"))),),
            ),
        ),
    )
    fixture.definition(
        "Unpack",
        _NAT,
        (("counter", _type("Counter")),),
        _match_expr(
            _variable("counter"),
            ((
                _pat_ctor(
                    "Counter",
                    _pat_labeled("Value", _pat_bind("current")),
                    _pat_labeled("Limit", _pat_bind("maximum")),
                ),
                _if_expr(
                    _binary("<=", _variable("current"), _variable("maximum")),
                    _binary("-", _variable("maximum"), _variable("current")),
                    _natural(0),
                ),
            ),),
        ),
    )
    fixture.function(
        "StepIfPositive",
        _NAT,
        (("value", _NAT), ("counter", _type("Counter"))),
        _let_else_block(
            _pat_ctor("Succ", _pat_bind("previous")),
            _variable("value"),
            _member(_variable("counter"), "Value"),
            _if_expr(
                _is_expr(_variable("previous"), _pat_ctor("Succ", _pat_bind("inner"))),
                _binary(
                    "+",
                    _binary("+", _member(_variable("counter"), "Value"), _variable("inner")),
                    _member(_variable("counter"), "Limit"),
                ),
                _binary("+", _member(_variable("counter"), "Value"), _member(_variable("counter"), "Limit")),
            ),
        ),
        block=True,
    )
    sample = _call("Counter", _natural(2), _natural(5), labels=("Value", "Limit"))
    fixture.theorem(
        "AdvanceCheck",
        (),
        _binary(
            "==",
            _member(_call("Advance", sample, _variable("DefaultStep")), "Value"),
            _natural(3),
        ),
        _assert(
            _binary(
                "==",
                _member(_call("Advance", sample, _variable("DefaultStep")), "Value"),
                _natural(3),
            )
        ),
    )
    fixture.theorem(
        "UnpackCheck",
        (),
        _binary("==", _call("Unpack", sample), _member(sample, "Remaining")),
        _assert(_binary("==", _call("Unpack", sample), _member(sample, "Remaining"))),
    )
    fixture.theorem(
        "GuardCheck",
        (),
        _binary(
            "==",
            _call("StepIfPositive", _natural(2), _call("Counter", _natural(10), _natural(5))),
            _natural(15),
        ),
        _assert(
            _binary(
                "==",
                _call("StepIfPositive", _natural(2), _call("Counter", _natural(10), _natural(5))),
                _natural(15),
            )
        ),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("holdfast_d0_Counter" in emitted and "holdfast_d5_Counter_Remaining" in emitted,
           "elaborated Gallina omitted record or property definitions")

    for name, result_type, body, kind, fragment in (
        ("IfNonBool", _NAT, _if_expr(_natural(1), _natural(1), _natural(0)), "type", ""),
        ("IfBranchMismatch", _NAT, _if_expr(_boolean(True), _natural(1), _boolean(False)), "type", ""),
        ("WithNonRecord", _NAT, _with_expr(_natural(1), (("Value", _natural(2)),)), "type", "record"),
        ("UnknownLabelPattern", _NAT, _match_expr(
            _variable("counter"),
            ((_pat_ctor("Counter", _pat_labeled("Missing", _pat_bind("x")), _pat_labeled("Limit", _pat_bind("y"))),
              _variable("x")),)), "name", "expected pattern field label"),
        ("OutOfOrderLabelPattern", _NAT, _match_expr(
            _variable("counter"),
            ((_pat_ctor("Counter", _pat_labeled("Limit", _pat_bind("y")), _pat_labeled("Value", _pat_bind("x"))),
              _variable("x")),)), "name", "expected pattern field label"),
        ("PositionalAfterLabelPattern", _NAT, _match_expr(
            _variable("counter"),
            ((_pat_ctor("Counter", _pat_labeled("Value", _pat_bind("x")), _pat_bind("y")),
              _variable("x")),)), "name", "positional pattern"),
        ("UnnamedConstructorLabelPattern", _NAT, _match_expr(
            _natural(1),
            ((_pat_nat(0), _natural(0)),
             (_pat_ctor("Succ", _pat_labeled("value", _pat_bind("k"))), _variable("k"))),), "name", "does not accept labeled pattern arguments"),
        ("WithUnknownField", _type("Counter"), _with_expr(_variable("counter"), (("Missing", _natural(1)),)), "name", "no field"),
        ("WithOutOfOrder", _type("Counter"), _with_expr(
            _variable("counter"),
            (("Limit", _natural(1)), ("Value", _natural(2))),
        ), "name", "declaration order"),
        ("WithDuplicateField", _type("Counter"), _with_expr(
            _variable("counter"),
            (("Value", _natural(1)), ("Value", _natural(2))),
        ), "name", "duplicate field"),
        ("WithTypeMismatch", _type("Counter"), _with_expr(_variable("counter"), (("Value", _boolean(True)),)), "type", ""),
        ("UnknownProperty", _NAT, _member(_variable("counter"), "Missing"), "name", "no field or property"),
    ):
        wrong = _Fixture("ErgonomicsRefusals")
        wrong.record("Counter", (("Value", _NAT), ("Limit", _NAT)))
        wrong.definition(name, result_type, (("counter", _type("Counter")),), body)
        _refuses(wrong, kind, fragment)


def _union_declarations_and_elimination() -> None:
    fixture = _Fixture("Unions")
    fixture.union(
        "Option",
        (("None", ()), ("Some", (("Value", _T),))),
        generics=_POLY,
    )
    fixture.union(
        "Status",
        (
            ("Idle", ()),
            ("Busy", (("Step", _NAT),)),
            ("Split", (("Left", _NAT), ("Right", _NAT))),
        ),
    )
    fixture.union("Single", (("Only", (("Item", _NAT),)),))
    fixture.definition(
        "UnwrapOr",
        _T,
        (("item", _type("Option", _T)), ("fallback", _T)),
        _match_expr(
            _variable("item"),
            (
                (_pat_ctor("None"), _variable("fallback")),
                (_pat_ctor("Some", _pat_labeled("Value", _pat_bind("inner"))), _variable("inner")),
            ),
        ),
        generics=_POLY,
    )
    fixture.definition(
        "MeasureStatus",
        _NAT,
        (("status", _type("Status")),),
        _match_expr(
            _variable("status"),
            (
                (_pat_ctor("Idle"), _natural(0)),
                (_pat_ctor("Busy", _pat_labeled("Step", _pat_bind("step"))), _variable("step")),
                (
                    _pat_ctor(
                        "Split",
                        _pat_labeled("Left", _pat_bind("left")),
                        _pat_labeled("Right", _pat_bind("right")),
                    ),
                    _binary("+", _variable("left"), _variable("right")),
                ),
            ),
        ),
    )
    fixture.definition(
        "UnwrapSingle",
        _NAT,
        (("single", _type("Single")),),
        _match_expr(_variable("single"), ((_pat_ctor("Only", _pat_bind("v")), _variable("v")),)),
    )
    fixture.function(
        "UnwrapGuarded",
        _NAT,
        (("item", _type("Option", _NAT)), ("fallback", _NAT)),
        _let_else_block(
            _pat_ctor("Some", _pat_labeled("Value", _pat_bind("current"))),
            _variable("item"),
            _variable("fallback"),
            _if_expr(
                _is_expr(_variable("item"), _pat_ctor("Some", _pat_bind("inner"))),
                _binary("+", _variable("current"), _variable("inner")),
                _variable("fallback"),
            ),
        ),
        block=True,
    )
    fixture.constant(
        "StaticSplit",
        _NAT,
        _call("MeasureStatus", _call("Split", _natural(3), _natural(4), labels=("Left", "Right"))),
    )
    fixture.theorem(
        "UnwrapSome",
        (("value", _NAT), ("fallback", _NAT)),
        _binary("==", _call("UnwrapOr", _call("Some", _variable("value"), labels=("Value",)), _variable("fallback")), _variable("value")),
        _assert(_binary("==", _call("UnwrapOr", _call("Some", _variable("value"), labels=("Value",)), _variable("fallback")), _variable("value"))),
    )
    fixture.theorem(
        "SplitProof",
        (),
        _binary("==", _variable("StaticSplit"), _natural(7)),
        _assert(_binary("==", _variable("StaticSplit"), _natural(7))),
    )
    fixture.theorem(
        "SingleProof",
        (("n", _NAT),),
        _binary("==", _call("UnwrapSingle", _call("Only", _variable("n"))), _variable("n")),
        _assert(_binary("==", _call("UnwrapSingle", _call("Only", _variable("n"))), _variable("n"))),
    )
    fixture.theorem(
        "OptionRoundTrip",
        (("item", _type("Option", _NAT)),),
        _binary(
            "==",
            _match_expr(
                _variable("item"),
                (
                    (_pat_ctor("None"), _variable("None", _NAT)),
                    (_pat_ctor("Some", _pat_bind("v")), _call("Some", _variable("v"), generics=(_NAT,))),
                ),
            ),
            _variable("item"),
        ),
        _match_stmt(
            _variable("item"),
            (
                (
                    _pat_ctor("None"),
                    _assert(
                        _binary(
                            "==",
                            _match_expr(
                                _variable("None", _NAT),
                                (
                                    (_pat_ctor("None"), _variable("None", _NAT)),
                                    (_pat_ctor("Some", _pat_bind("v")), _call("Some", _variable("v"), generics=(_NAT,))),
                                ),
                            ),
                            _variable("None", _NAT),
                        )
                    ),
                ),
                (
                    _pat_ctor("Some", _pat_bind("v")),
                    _assert(
                        _binary(
                            "==",
                            _match_expr(
                                _call("Some", _variable("v"), generics=(_NAT,)),
                                (
                                    (_pat_ctor("None"), _variable("None", _NAT)),
                                    (_pat_ctor("Some", _pat_bind("inner")), _call("Some", _variable("inner"), generics=(_NAT,))),
                                ),
                            ),
                            _call("Some", _variable("v"), generics=(_NAT,)),
                        )
                    ),
                ),
            ),
            assert_arms=True,
        ),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("@Corelib.Init.Datatypes.sum" in emitted and "@Corelib.Init.Datatypes.inl" in emitted
           and "@Corelib.Init.Datatypes.inr" in emitted,
           "elaborated Gallina omitted sum type or injection constructors for union")

    for name, body, kind, fragment in (
        ("NonExhaustiveUnion", _match_expr(_variable("item"), ((_pat_ctor("None"), _natural(0)),)),
         "type", "missing pattern case 'Some(_)'"),
        ("NullaryUnionCtorCall", _match_expr(_call("None", generics=(_NAT,)), ((_pat_ctor("None"), _natural(0)), (_pat_ctor("Some", _pat_bind("v")), _variable("v")))), "type", "written bare"),
        ("UppercaseUnknownCtorPattern", _match_expr(_variable("item"), ((_pat_ctor("UnknownUpper"), _natural(0)),)), "name", "unknown constructor"),
        ("RefutableUnionLet", _let_pattern(_pat_ctor("Some", _pat_bind("v")), _variable("item"), _variable("v")), "type", "irrefutable"),
        ("WrongUnionArity", _match_expr(
            _variable("item"),
            ((_pat_ctor("None"), _natural(0)),
             (_pat_ctor("Some", _pat_bind("a"), _pat_bind("b")), _variable("a"))),
        ), "type", "expects 1"),
        ("UnknownUnionLabel", _match_expr(
            _variable("item"),
            ((_pat_ctor("None"), _natural(0)),
             (_pat_ctor("Some", _pat_labeled("Missing", _pat_bind("a"))), _variable("a"))),
        ), "name", "expected pattern field label"),
        ("UnionWithUpdate", _with_expr(_variable("item"), (("Value", _natural(1)),)), "type", "record"),
    ):
        wrong = _Fixture("UnionRefusals")
        wrong.union("Option", (("None", ()), ("Some", (("Value", _T),))), generics=_POLY)
        wrong.definition(name, _NAT, (("item", _type("Option", _NAT)),), body)
        _refuses(wrong, kind, fragment)

    dup_ctor = _Fixture("DupCtor")
    dup_ctor.union("Bad", (("Case", ()), ("Case", (("Value", _NAT),))))
    _refuses(dup_ctor, "name", "duplicate")


def _propagate(value: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        val_node = value(fixture)
        fixture.write("?")
        return fixture.node("propagate", start, value=val_node)
    return form


def _exists(parameters: tuple[Parameter, ...], body: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("exists ")
        param_nodes = fixture.parameters(parameters)
        fixture.write(" => ")
        val_node = body(fixture)
        return fixture.node("quantifier", start, quantifier="exists", parameters=param_nodes, value=val_node)
    return form


def _structural_recursion_and_decreases() -> None:
    fixture = _Fixture("Recursion")
    fixture.definition(
        "AddRec",
        _NAT,
        (("left", _NAT), ("right", _NAT)),
        _match_expr(
            _variable("left"),
            (
                (_pat_nat(0), _variable("right")),
                (_pat_ctor("Succ", _pat_bind("k")), _call("Succ", _call("AddRec", _variable("k"), _variable("right")))),
            ),
        ),
        contracts=(_contract("decreases", _variable("left")),),
    )
    fixture.definition(
        "DoubleRec",
        _NAT,
        (("n", _NAT),),
        _match_expr(
            _variable("n"),
            (
                (_pat_nat(0), _natural(0)),
                (_pat_ctor("Succ", _pat_bind("k")), _call("Succ", _call("Succ", _call("DoubleRec", _variable("k"))))),
            ),
        ),
    )
    fixture.theorem(
        "AddRecCheck",
        (),
        _binary("==", _call("AddRec", _natural(2), _natural(3)), _natural(5)),
        _assert(_binary("==", _call("AddRec", _natural(2), _natural(3)), _natural(5))),
    )
    fixture.theorem(
        "DoubleRecCheck",
        (),
        _binary("==", _call("DoubleRec", _natural(3)), _natural(6)),
        _assert(_binary("==", _call("DoubleRec", _natural(3)), _natural(6))),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("(fix holdfast_v" in emitted and "{struct holdfast_v" in emitted,
           "elaborated Gallina omitted structural fixpoint for recursive definition")

    non_dec = _Fixture("NonDecreasing")
    non_dec.definition("Bad", _NAT, (("n", _NAT),), _call("Bad", _variable("n")))
    _refuses(non_dec, "type", "structurally smaller")

    wrong_dec = _Fixture("WrongDecreases")
    wrong_dec.definition(
        "Bad",
        _NAT,
        (("a", _NAT), ("b", _NAT)),
        _match_expr(
            _variable("b"),
            (
                (_pat_nat(0), _natural(0)),
                (_pat_ctor("Succ", _pat_bind("k")), _call("Bad", _variable("a"), _variable("k"))),
            ),
        ),
        contracts=(_contract("decreases", _variable("a")),),
    )
    _refuses(wrong_dec, "type", "structurally smaller")

    non_nat_dec = _Fixture("NonNatDecreases")
    non_nat_dec.definition(
        "Bad",
        _NAT,
        (("flag", _BOOL),),
        _natural(0),
        contracts=(_contract("decreases", _variable("flag")),),
    )
    _refuses(non_nat_dec, "type", "must have type Nat")

    unk_dec = _Fixture("UnknownDecreases")
    unk_dec.definition(
        "Bad",
        _NAT,
        (("n", _NAT),),
        _natural(0),
        contracts=(_contract("decreases", _variable("missing")),),
    )
    _refuses(unk_dec, "name", "unknown parameter")

    unapplied = _Fixture("UnappliedSelf")
    unapplied.definition("Use", _NAT, (("f", _function_type(((None, _NAT),), _NAT)),), _call("f", _natural(0)))
    unapplied.definition(
        "Bad",
        _NAT,
        (("n", _NAT),),
        _match_expr(
            _variable("n"),
            (
                (_pat_nat(0), _natural(0)),
                (_pat_ctor("Succ", _pat_bind("k")), _call("Use", _variable("Bad"))),
            ),
        ),
    )
    _refuses(unapplied, "type", "direct call")


def _inductive_proofs_and_equational_rewriting() -> None:
    fixture = _Fixture("InductiveProofs")
    fixture.theorem(
        "AddZeroRight",
        (("n", _NAT),),
        _binary("==", _binary("+", _variable("n"), _natural(0)), _variable("n")),
        _match_stmt(
            _variable("n"),
            (
                (_pat_nat(0), _assert(_binary("==", _binary("+", _natural(0), _natural(0)), _natural(0)))),
                (
                    _pat_ctor("Succ", _pat_bind("k")),
                    _assert(
                        _binary("==", _binary("+", _call("Succ", _variable("k")), _natural(0)), _call("Succ", _variable("k"))),
                        by=_call("AddZeroRight", _variable("k")),
                    ),
                ),
            ),
            assert_arms=True,
        ),
    )
    fixture.theorem(
        "AddSuccRight",
        (("a", _NAT), ("b", _NAT)),
        _binary("==", _binary("+", _variable("a"), _call("Succ", _variable("b"))), _call("Succ", _binary("+", _variable("a"), _variable("b")))),
        _match_stmt(
            _variable("a"),
            (
                (
                    _pat_nat(0),
                    _assert(
                        _binary(
                            "==",
                            _binary("+", _natural(0), _call("Succ", _variable("b"))),
                            _call("Succ", _binary("+", _natural(0), _variable("b"))),
                        )
                    ),
                ),
                (
                    _pat_ctor("Succ", _pat_bind("k")),
                    _assert(
                        _binary(
                            "==",
                            _binary("+", _call("Succ", _variable("k")), _call("Succ", _variable("b"))),
                            _call("Succ", _binary("+", _call("Succ", _variable("k")), _variable("b"))),
                        ),
                        by=_call("AddSuccRight", _variable("k"), _variable("b")),
                    ),
                ),
            ),
            assert_arms=True,
        ),
    )
    fixture.theorem(
        "AddComm",
        (("a", _NAT), ("b", _NAT)),
        _binary("==", _binary("+", _variable("a"), _variable("b")), _binary("+", _variable("b"), _variable("a"))),
        _match_stmt(
            _variable("a"),
            (
                (
                    _pat_nat(0),
                    _assert(
                        _binary("==", _binary("+", _natural(0), _variable("b")), _binary("+", _variable("b"), _natural(0))),
                        by=_call("AddZeroRight", _variable("b")),
                    ),
                ),
                (
                    _pat_ctor("Succ", _pat_bind("k")),
                    _assert(
                        _binary(
                            "==",
                            _binary("+", _call("Succ", _variable("k")), _variable("b")),
                            _binary("+", _variable("b"), _call("Succ", _variable("k"))),
                        ),
                        by_block=(
                            _assert(
                                _binary(
                                    "==",
                                    _call("Succ", _binary("+", _variable("k"), _variable("b"))),
                                    _call("Succ", _binary("+", _variable("b"), _variable("k"))),
                                ),
                                by=_call("AddComm", _variable("k"), _variable("b")),
                            ),
                            _assert(
                                _binary(
                                    "==",
                                    _binary("+", _variable("b"), _call("Succ", _variable("k"))),
                                    _call("Succ", _binary("+", _variable("b"), _variable("k"))),
                                ),
                                by=_call("AddSuccRight", _variable("b"), _variable("k")),
                            ),
                        ),
                    ),
                ),
            ),
            assert_arms=True,
        ),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Definition holdfast_d0_AddZeroRight" in emitted and "Definition holdfast_d2_AddComm" in emitted
           and "@holdfast_Congr" in emitted and "@Corelib.Init.Logic.eq_sym" in emitted,
           "elaborated inductive proofs omitted congruence or symmetry combinators")

    circular = _Fixture("CircularProof")
    circular.theorem(
        "Bad",
        (("n", _NAT),),
        _binary("==", _variable("n"), _natural(0)),
        _assert(_binary("==", _variable("n"), _natural(0)), by=_call("Bad", _variable("n"))),
    )
    _refuses(circular, "type", "structurally smaller")


def _dependent_records_and_existential_propositions() -> None:
    fixture = _Fixture("DependentRecordsAndExistentials")
    fixture.record(
        "BoundedIndex",
        (("Limit", _NAT), ("Index", _type("Fin", _variable("Limit")))),
        properties=(("Capacity", _NAT, _member(_variable("this"), "Limit")),),
    )
    fixture.union(
        "PackedVec",
        (
            ("Empty", ()),
            ("NonEmpty", (("Length", _NAT), ("Items", _type("Vec", _T, _variable("Length"))))),
        ),
        generics=_POLY,
    )
    fixture.definition(
        "ZeroBounded",
        _type("BoundedIndex"),
        (),
        _call("BoundedIndex", _natural(1), _call("FZero", generics=(_natural(0),)), labels=("Limit", "Index")),
    )
    fixture.definition(
        "ReadBounded",
        _NAT,
        (("b", _type("BoundedIndex")), ("values", _type("Vec", _NAT, _member(_variable("b"), "Limit")))),
        _call("At", _variable("values"), _member(_variable("b"), "Index")),
    )
    fixture.definition(
        "RebindBounded",
        _type("BoundedIndex"),
        (("b", _type("BoundedIndex")),),
        _with_expr(_variable("b"), (("Limit", _natural(1)), ("Index", _call("FZero", generics=(_natural(0),))))),
    )
    fixture.definition(
        "PackedLength",
        _NAT,
        (("packed", _type("PackedVec", _NAT)),),
        _match_expr(
            _variable("packed"),
            (
                (_pat_ctor("Empty"), _natural(0)),
                (_pat_ctor("NonEmpty", _pat_labeled("Length", _pat_bind("n")), _pat_labeled("Items", _pat_wild())), _variable("n")),
            ),
        ),
    )
    fixture.theorem(
        "ZeroBoundedCapacity",
        (),
        _binary("==", _member(_call("ZeroBounded"), "Capacity"), _natural(1)),
        _assert(_binary("==", _member(_call("ZeroBounded"), "Capacity"), _natural(1))),
    )
    fixture.theorem(
        "PackedNonEmptyLength",
        (),
        _binary(
            "==",
            _call("PackedLength", _call("NonEmpty", _natural(1), _call("VCons", _natural(9), _call("VNil", generics=(_NAT,))))),
            _natural(1),
        ),
        _assert(
            _binary(
                "==",
                _call("PackedLength", _call("NonEmpty", _natural(1), _call("VCons", _natural(9), _call("VNil", generics=(_NAT,))))),
                _natural(1),
            )
        ),
    )
    fixture.theorem(
        "ExistsEqual",
        (("n", _NAT),),
        _exists((("m", _NAT),), _binary("==", _variable("m"), _variable("n"))),
        _assert(_exists((("m", _NAT),), _binary("==", _variable("m"), _variable("n"))), by=_variable("n")),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("@Corelib.Init.Specif.sigT" in emitted and "@Corelib.Init.Specif.existT" in emitted
           and "@Corelib.Init.Specif.projT1" in emitted and "@Corelib.Init.Specif.projT2" in emitted
           and "@Corelib.Init.Logic.ex" in emitted and "@Corelib.Init.Logic.ex_intro" in emitted,
           "elaborated Gallina omitted sigT/existT/projT or ex/ex_intro combinators")

    partial_upd = _Fixture("PartialDependentUpdate")
    partial_upd.record("BoundedIndex", (("Limit", _NAT), ("Index", _type("Fin", _variable("Limit")))))
    partial_upd.definition(
        "Wrong",
        _type("BoundedIndex"),
        (("b", _type("BoundedIndex")),),
        _with_expr(_variable("b"), (("Limit", _natural(2)),)),
    )
    _refuses(partial_upd, "type", "depends on")

    bad_ex = _Fixture("BadExistentialWitness")
    bad_ex.theorem(
        "Wrong",
        (),
        _exists((("m", _NAT),), _binary("==", _variable("m"), _natural(1))),
        _assert(_exists((("m", _NAT),), _binary("==", _variable("m"), _natural(1))), by=_natural(0)),
    )
    _refuses(bad_ex, "type")


def _early_return_propagation() -> None:
    fixture = _Fixture("Propagation")
    fixture.union("Option", (("None", ()), ("Some", (("Value", _T),))), generics=_POLY)
    fixture.union(
        "Result",
        (("Err", (("Error", _type("E")),)), ("Ok", (("Value", _T),))),
        generics=(*_POLY, ("type", "E", None)),
    )
    fixture.definition(
        "AddOptions",
        _type("Option", _NAT),
        (("left", _type("Option", _NAT)), ("right", _type("Option", _NAT))),
        _call("Some", _binary("+", _propagate(_variable("left")), _propagate(_variable("right")))),
    )
    fixture.function(
        "AddResults",
        _type("Result", _NAT, _BOOL),
        (("left", _type("Result", _NAT, _BOOL)), ("right", _type("Result", _NAT, _BOOL))),
        _call("Ok", _binary("+", _propagate(_variable("left")), _propagate(_variable("right")))),
        arrow=False,
    )
    fixture.theorem(
        "AddOptionsSome",
        (),
        _binary(
            "==",
            _call("AddOptions", _call("Some", _natural(3)), _call("Some", _natural(4))),
            _call("Some", _natural(7)),
        ),
        _assert(
            _binary(
                "==",
                _call("AddOptions", _call("Some", _natural(3)), _call("Some", _natural(4))),
                _call("Some", _natural(7)),
            )
        ),
    )
    fixture.theorem(
        "AddOptionsNone",
        (),
        _binary(
            "==",
            _call("AddOptions", _variable("None", _NAT), _call("Some", _natural(4))),
            _group(_variable("None", _NAT)),
        ),
        _assert(
            _binary(
                "==",
                _call("AddOptions", _variable("None", _NAT), _call("Some", _natural(4))),
                _variable("None", _NAT),
            )
        ),
    )
    fixture.theorem(
        "AddResultsErr",
        (),
        _binary(
            "==",
            _call("AddResults", _call("Err", _boolean(True), generics=(_NAT, _BOOL)), _call("Ok", _natural(4), generics=(_NAT, _BOOL))),
            _call("Err", _boolean(True), generics=(_NAT, _BOOL)),
        ),
        _assert(
            _binary(
                "==",
                _call("AddResults", _call("Err", _boolean(True), generics=(_NAT, _BOOL)), _call("Ok", _natural(4), generics=(_NAT, _BOOL))),
                _call("Err", _boolean(True), generics=(_NAT, _BOOL)),
            )
        ),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Definition holdfast_d6_AddOptions" in emitted and "Definition holdfast_d7_AddResults" in emitted,
           "elaborated Gallina omitted propagated callable definitions")

    bad_op = _Fixture("PropagateNonUnion")
    bad_op.union("Option", (("None", ()), ("Some", (("Value", _T),))), generics=_POLY)
    bad_op.definition("Wrong", _type("Option", _NAT), (("n", _NAT),), _call("Some", _propagate(_variable("n"))))
    _refuses(bad_op, "type", "Option")

    bad_ret = _Fixture("PropagateIncompatibleReturn")
    bad_ret.union("Option", (("None", ()), ("Some", (("Value", _T),))), generics=_POLY)
    bad_ret.definition("Wrong", _NAT, (("x", _type("Option", _NAT)),), _propagate(_variable("x")))
    _refuses(bad_ret, "type", "enclosing callable")

    foreign = _Fixture("ForeignPropagation")
    foreign.union("Widget", (("Err", (("Error", _NAT),)), ("Ok", (("Value", _NAT),))))
    foreign.definition("Wrong", _type("Widget"), (("w", _type("Widget")),),
                       _call("Ok", _propagate(_variable("w"))))
    _refuses(foreign, "type", "standard Option or Result")

    shadow = _Fixture("ShadowedArithmeticResult")
    shadow.alias("SumResult", _type("Result", _type("u32"), _type("ArithmeticError")))
    shadow.record("Result", (("Code", _NAT),))
    shadow.function("Probe", _type("SumResult"), (),
                    _call(_member(_variable("u32"), "CheckedAdd"), _int_lit("1", "u32"), _int_lit("2", "u32")))
    elaborate(*shadow.response())


def _short_circuit_propagation() -> None:
    fixture = _Fixture("ShortCircuitPropagation")
    fixture.union("Option", (("None", ()), ("Some", (("Value", _T),))), generics=_POLY)
    fixture.union(
        "Result", (("Err", (("Error", _type("E")),)), ("Ok", (("Value", _T),))),
        generics=(*_POLY, ("type", "E", None)),
    )
    for union_name, constructor, failure, result_type in (
        ("Option", "Some", _variable("None", _BOOL), _type("Option", _BOOL)),
        ("Result", "Ok", _call("Err", _natural(7), generics=(_BOOL, _NAT)), _type("Result", _BOOL, _NAT)),
    ):
        for op_name, operator in (("And", "&&"), ("Or", "||")):
            name = union_name + op_name
            fixture.function(
                name, result_type, (("left", _BOOL), ("right", result_type)),
                _block_stmts(
                    _let_stmt("value", _binary(operator, _variable("left"), _propagate(_variable("right")))),
                    _return_stmt(_call(constructor, _variable("value"))),
                ), block=True,
            )
            for left in (False, True):
                for right in (None, False, True):
                    argument = failure if right is None else _call(constructor, _boolean(right))
                    if (operator == "&&" and not left) or (operator == "||" and left):
                        expected = _call(constructor, _boolean(left))
                    else:
                        expected = _group(failure) if right is None else _call(constructor, _boolean(right))
                    claim = _binary("==", _call(name, _boolean(left), argument), expected)
                    fixture.theorem(f"{name}{left}{right}", (), claim, _assert(claim))
        nested_name = union_name + "Nested"
        fixture.definition(
            nested_name, result_type,
            (("left", result_type), ("middle", result_type), ("right", result_type)),
            _call(constructor, _unary_op("!", _binary(
                "&&", _propagate(_variable("left")),
                _binary("||", _propagate(_variable("middle")), _propagate(_variable("right"))),
            ))),
        )
        for index, (left, middle, right, expected) in enumerate((
            (False, None, None, True),
            (True, True, None, False),
            (True, False, None, None),
            (None, True, True, None),
            (True, False, False, True),
        )):
            arguments = tuple(failure if value is None else _call(constructor, _boolean(value))
                              for value in (left, middle, right))
            outcome = _group(failure) if expected is None else _call(constructor, _boolean(expected))
            claim = _binary("==", _call(nested_name, *arguments), outcome)
            fixture.theorem(f"{nested_name}{index}", (), claim, _assert(claim))
    source, response = fixture.response()
    elaborate(source, response)


def _propagation_evaluation_order() -> None:
    def base(module: str) -> _Fixture:
        fixture = _Fixture(module)
        fixture.union("Option", (("None", ()), ("Some", (("Value", _T),))), generics=_POLY)
        fixture.record("Pair", (("First", _BOOL), ("Second", _BOOL)))
        fixture.function(
            "Tick", _BOOL, (("x", _modified("ref", _NAT)), ("flag", _BOOL)),
            _block_stmts(
                _assign_stmt(_variable("x"), "=", _binary("+", _variable("x"), _natural(1))),
                _return_stmt(_variable("flag")),
            ), block=True,
        )
        fixture.definition("Combine", _type("Option", _BOOL),
                           (("first", _BOOL), ("second", _BOOL)), _call("Some", _variable("second")))
        fixture.function(
            "Bump", _type("Option", _BOOL), (("x", _modified("ref", _NAT)),),
            _block_stmts(_expr_stmt(_call("Tick", _ref_arg(_variable("x")), _boolean(True))),
                         _return_stmt(_call("Some", _boolean(True)))), block=True,
        )
        return fixture

    tick = _call("Tick", _ref_arg(_variable("x")), _boolean(True))
    absent = _propagate(_variable("None", _BOOL))
    vec = _call("VCons", _boolean(True), _call("VNil", generics=(_BOOL,)))
    for name, expression in (
        ("EarlierArgument", _call("Combine", tick,
                                  _binary("&&", _binary("==", _variable("x"), _natural(1)), absent))),
        ("EarlierBinaryOperand", _call("Some", _binary("==", tick, absent))),
        ("EarlierTupleElement", _call("Some", _member(_tuple(tick, absent), "Item1"))),
        ("EarlierRecordBase", _call("Some", _member(
            _with_expr(_call("Pair", tick, _boolean(False)), (("Second", absent),)), "Second"))),
        ("EarlierIndexBase", _call("Some", _index_expr(vec, _propagate(_call("Some", _natural(0)))))),
        ("LaterMutation", _call("Combine", _binary("==", _variable("x"), _natural(0)),
                                _propagate(_call("Bump", _ref_arg(_variable("x")))))),
    ):
        fixture = base(name)
        fixture.function(
            "Probe", _type("Option", _BOOL), (),
            _block_stmts(_var_stmt("x", _natural(0)), _return_stmt(expression)), block=True,
        )
        _refuses(fixture, "unsupported", "explicit earlier local")

    fixture = base("ExplicitPropagationOrder")
    fixture.function(
        "Sequenced", _type("Option", _BOOL), (),
        _block_stmts(
            _var_stmt("x", _natural(0)),
            _let_stmt("first", tick),
            _return_stmt(_call("Combine", _variable("first"),
                               _binary("&&", _binary("==", _variable("x"), _natural(1)), absent))),
        ), block=True,
    )
    fixture.function(
        "GuardOnce", _type("Option", _BOOL), (),
        _block_stmts(
            _var_stmt("x", _natural(0)),
            _let_stmt("value", _binary("&&", _call("Tick", _ref_arg(_variable("x")), _boolean(False)), absent)),
            _return_stmt(_call("Some", _binary("&&", _binary("==", _variable("x"), _natural(1)),
                                               _unary_op("!", _variable("value"))))),
        ), block=True,
    )
    fixture.definition("PureOperands", _type("Option", _NAT), (("value", _type("Option", _NAT)),),
                       _call("Some", _binary("+", _natural(3), _propagate(_variable("value")))))
    for name, expected in (("Sequenced", _group(_variable("None", _BOOL))),
                           ("GuardOnce", _call("Some", _boolean(True)))):
        claim = _binary("==", _call(name), expected)
        fixture.theorem(name + "Correct", (), claim, _assert(claim))
    claim = _binary("==", _call("PureOperands", _call("Some", _natural(4))), _call("Some", _natural(7)))
    fixture.theorem("PureOperandsCorrect", (), claim, _assert(claim))
    source, response = fixture.response()
    elaborate(source, response)

    out = base("GuardedPropagationBeforeOutInitialization")
    out.function(
        "Bad", _type("Option", _BOOL),
        (("flag", _BOOL), ("right", _type("Option", _BOOL)), ("dst", _modified("out", _NAT))),
        _block_stmts(
            _let_stmt("value", _binary("&&", _variable("flag"), _propagate(_variable("right")))),
            _assign_stmt(_variable("dst"), "=", _natural(1)),
            _return_stmt(_call("Some", _variable("value"))),
        ), block=True,
    )
    _refuses(out, "type", "return the completed value in the success case")

    lifted = _Fixture("GuardedPropagationWhileInvariantLifted")
    lifted.union("Option", (("None", ()), ("Some", (("Value", _T),))), generics=_POLY)
    lifted.record("Bounds", (("Low", _NAT), ("High", _NAT)), contracts=(
        _invariant_contract(_binary("<=", _variable("Low"), _variable("High")), "Ordered"),
    ))
    lifted.function(
        "Bad", _type("Option", _BOOL), (("flag", _BOOL), ("right", _type("Option", _BOOL))),
        _block_stmts(
            _var_stmt("bounds", _call("Bounds", _natural(0), _natural(1))),
            _open_lifts((_ref_arg(_variable("bounds")),), ("Ordered",), (
                _let_stmt("value", _call("Some", _binary("&&", _variable("flag"),
                                                         _propagate(_variable("right")))),
                          _type("Option", _BOOL)),
            )),
            _return_stmt(_call("Some", _boolean(True))),
        ), block=True,
    )
    _refuses(lifted, "type", "while a record invariant is lifted")


def _int_lit(value: str, suffix: str = "") -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(value + suffix)
        return fixture.node("nat", start, value=value, suffix=suffix)
    return form


def _unary_op(operator: str, inner: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        op_node = fixture.name(operator)
        val_node = inner(fixture)
        return fixture.node("unary", start, operator=op_node, value=val_node)
    return form


def _represented_integers_and_conversions() -> None:
    fixture = _Fixture("Numerics")

    # Constants and literal forms (decimal, hex, binary, _ separators, contextual, negative min)
    fixture.constant("ByteMax", _type("byte"), _member(_variable("byte"), "Max"))
    fixture.constant("U8Bits", _NAT, _member(_variable("u8"), "Bits"))
    fixture.constant("I32Min", _type("i32"), _member(_variable("i32"), "Min"))
    fixture.constant("I32MinLit", _type("i32"), _unary_op("-", _int_lit("2147483648", "i32")))
    fixture.constant("I8MinContextual", _type("i8"), _unary_op("-", _int_lit("128")))
    fixture.constant("HexMask", _type("u16"), _int_lit("0xFF_00", "u16"))
    fixture.constant("BinFlags", _type("u8"), _int_lit("0b1010_0101", "u8"))
    fixture.constant("I32Max", _type("i32"), _member(_variable("i32"), "Max"))

    # Precondition-checked arithmetic and bitwise operations
    fixture.definition(
        "AddBounded",
        _type("u32"),
        (("a", _type("u32")), ("b", _type("u32"))),
        _binary("+", _variable("a"), _variable("b")),
        contracts=(
            _contract("requires", _binary("<=", _variable("a"), _int_lit("1000", "u32"))),
            _contract("requires", _binary("<=", _variable("b"), _int_lit("2000", "u32"))),
        ),
    )
    fixture.definition(
        "CallAddBounded",
        _type("u32"),
        (("x", _type("u32")),),
        _call("AddBounded", _variable("x"), _int_lit("500", "u32")),
        contracts=(_contract("requires", _binary("<=", _variable("x"), _int_lit("400", "u32"))),),
    )
    fixture.definition(
        "SafeSignedDiv",
        _type("i32"),
        (("a", _type("i32")), ("d", _type("i32"))),
        _binary("/", _variable("a"), _variable("d")),
        contracts=(
            _contract("requires", _binary(">", _variable("a"), _member(_variable("i32"), "Min"))),
            _contract("requires", _binary(">", _variable("d"), _int_lit("0", "i32"))),
        ),
    )
    fixture.definition(
        "BranchCheckedInc",
        _type("u8"),
        (("x", _type("u8")),),
        _if_expr(
            _binary("<", _variable("x"), _int_lit("255", "u8")),
            _binary("+", _variable("x"), _int_lit("1", "u8")),
            _variable("x"),
        ),
    )
    fixture.definition(
        "MaskedAddAndShift",
        _type("u8"),
        (("x", _type("u8")), ("s", _type("usize"))),
        _call(
            _member(
                _binary("+", _binary("&", _variable("x"), _int_lit("0x0F", "u8")), _int_lit("1", "u8")),
                "ShiftLeft",
            ),
            _binary("&", _variable("s"), _int_lit("3", "usize")),
        ),
    )
    fixture.definition(
        "WidenedBytePlusOne",
        _type("u16"),
        (("b", _type("byte")),),
        _binary("+", _call(_member(_variable("u16"), "From"), _variable("b")), _int_lit("1", "u16")),
    )

    # Total Wrapping*, Saturating*, Checked* operations and ? propagation
    fixture.function(
        "CheckedLinear",
        _type("Result", _type("u8"), _type("ArithmeticError")),
        (("x", _type("u8")), ("scale", _type("u8")), ("offset", _type("u8"))),
        _call(
            "Ok",
            _propagate(
                _call(
                    _member(
                        _propagate(_call(_member(_variable("x"), "CheckedMul"), _variable("scale"))),
                        "CheckedAdd",
                    ),
                    _variable("offset"),
                )
            ),
            generics=(_type("u8"), _type("ArithmeticError")),
        ),
        arrow=False,
    )

    # Theorems verifying reduction of concrete operations, conversions, and error variants
    fixture.theorem(
        "MinLiteralAgreement",
        (),
        _binary("==", _variable("I32Min"), _variable("I32MinLit")),
        _assert(_binary("==", _variable("I32Min"), _variable("I32MinLit"))),
    )
    fixture.theorem(
        "WrappingAddCheck",
        (),
        _binary(
            "==",
            _call(_member(_int_lit("255", "u8"), "WrappingAdd"), _int_lit("1", "u8")),
            _int_lit("0", "u8"),
        ),
        _assert(
            _binary(
                "==",
                _call(_member(_int_lit("255", "u8"), "WrappingAdd"), _int_lit("1", "u8")),
                _int_lit("0", "u8"),
            )
        ),
    )
    fixture.theorem(
        "SaturatingAddCheck",
        (),
        _binary(
            "==",
            _call(_member(_int_lit("250", "u8"), "SaturatingAdd"), _int_lit("10", "u8")),
            _int_lit("255", "u8"),
        ),
        _assert(
            _binary(
                "==",
                _call(_member(_int_lit("250", "u8"), "SaturatingAdd"), _int_lit("10", "u8")),
                _int_lit("255", "u8"),
            )
        ),
    )
    fixture.theorem(
        "SaturatingNegCheck",
        (),
        _binary(
            "==",
            _call(_member(_variable("I8MinContextual"), "SaturatingNeg")),
            _int_lit("127", "i8"),
        ),
        _assert(
            _binary(
                "==",
                _call(_member(_variable("I8MinContextual"), "SaturatingNeg")),
                _int_lit("127", "i8"),
            )
        ),
    )
    fixture.theorem(
        "CheckedLinearOkCheck",
        (),
        _binary(
            "==",
            _call("CheckedLinear", _int_lit("10", "u8"), _int_lit("20", "u8"), _int_lit("5", "u8")),
            _call("Ok", _int_lit("205", "u8"), generics=(_type("u8"), _type("ArithmeticError"))),
        ),
        _assert(
            _binary(
                "==",
                _call("CheckedLinear", _int_lit("10", "u8"), _int_lit("20", "u8"), _int_lit("5", "u8")),
                _call("Ok", _int_lit("205", "u8"), generics=(_type("u8"), _type("ArithmeticError"))),
            )
        ),
    )
    fixture.theorem(
        "CheckedLinearOverflowCheck",
        (),
        _binary(
            "==",
            _call("CheckedLinear", _int_lit("20", "u8"), _int_lit("20", "u8"), _int_lit("5", "u8")),
            _call("Err", _variable("Overflow"), generics=(_type("u8"), _type("ArithmeticError"))),
        ),
        _assert(
            _binary(
                "==",
                _call("CheckedLinear", _int_lit("20", "u8"), _int_lit("20", "u8"), _int_lit("5", "u8")),
                _call("Err", _variable("Overflow"), generics=(_type("u8"), _type("ArithmeticError"))),
            )
        ),
    )
    fixture.theorem(
        "CheckedDivZeroCheck",
        (),
        _binary(
            "==",
            _call(_member(_int_lit("10", "u8"), "CheckedDiv"), _int_lit("0", "u8")),
            _call("Err", _variable("ZeroDivisor"), generics=(_type("u8"), _type("ArithmeticError"))),
        ),
        _assert(
            _binary(
                "==",
                _call(_member(_int_lit("10", "u8"), "CheckedDiv"), _int_lit("0", "u8")),
                _call("Err", _variable("ZeroDivisor"), generics=(_type("u8"), _type("ArithmeticError"))),
            )
        ),
    )
    fixture.theorem(
        "NatConversionCheck",
        (),
        _binary("==", _call("Nat", _int_lit("42", "u8")), _natural(42)),
        _assert(_binary("==", _call("Nat", _int_lit("42", "u8")), _natural(42))),
    )
    fixture.theorem(
        "FromConversionCheck",
        (),
        _binary(
            "==",
            _call(_member(_variable("i32"), "From"), _int_lit("200", "u8")),
            _int_lit("200", "i32"),
        ),
        _assert(
            _binary(
                "==",
                _call(_member(_variable("i32"), "From"), _int_lit("200", "u8")),
                _int_lit("200", "i32"),
            )
        ),
    )
    fixture.theorem(
        "TryFromOkCheck",
        (),
        _binary(
            "==",
            _call(_member(_variable("u8"), "TryFrom"), _int_lit("200", "u16")),
            _call("Ok", _int_lit("200", "u8"), generics=(_type("u8"), _type("ConversionError"))),
        ),
        _assert(
            _binary(
                "==",
                _call(_member(_variable("u8"), "TryFrom"), _int_lit("200", "u16")),
                _call("Ok", _int_lit("200", "u8"), generics=(_type("u8"), _type("ConversionError"))),
            )
        ),
    )
    fixture.theorem(
        "TryFromErrCheck",
        (),
        _binary(
            "==",
            _call(_member(_variable("u8"), "TryFrom"), _int_lit("300", "u16")),
            _call("Err", _variable("OutOfRange"), generics=(_type("u8"), _type("ConversionError"))),
        ),
        _assert(
            _binary(
                "==",
                _call(_member(_variable("u8"), "TryFrom"), _int_lit("300", "u16")),
                _call("Err", _variable("OutOfRange"), generics=(_type("u8"), _type("ConversionError"))),
            )
        ),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Inductive holdfast_int" in emitted and "holdfast_int_chk_mul" in emitted,
           "elaborated Gallina omitted fixed-width integer definitions")

    # Negative tests: out-of-range literals, unproved preconditions, and invalid conversions
    for name, param_types, ret_type, body, kind, fragment in (
        ("LiteralOutOfRange", (), _type("u8"), _int_lit("256", "u8"), "type", "out of range"),
        ("ContextualOutOfRange", (), _type("u8"), _int_lit("256"), "type", "out of range"),
        ("NegativeUnsigned", (), _type("u8"), _unary_op("-", _int_lit("1", "u8")), "type", "unsigned"),
        ("SignedNegMinOverflow", (), _type("i8"), _unary_op("-", _member(_variable("i8"), "Min")), "type", "overflow"),
        ("ConcreteAddOverflow", (), _type("u8"), _binary("+", _int_lit("255", "u8"), _int_lit("1", "u8")), "type", "overflow"),
        ("ConcreteSubUnderflow", (), _type("u8"), _binary("-", _int_lit("0", "u8"), _int_lit("1", "u8")), "type", "overflow"),
        ("ConcreteDivZero", (), _type("u8"), _binary("/", _int_lit("10", "u8"), _int_lit("0", "u8")), "type", "nonzero divisor"),
        ("ConcreteSignedDivOverflow", (), _type("i8"), _binary("/", _member(_variable("i8"), "Min"), _unary_op("-", _int_lit("1", "i8"))), "type", "overflow"),
        ("ConcreteShiftOutOfRange", (), _type("u8"), _call(_member(_int_lit("1", "u8"), "ShiftLeft"), _int_lit("8", "usize")), "type", "shift count"),
        ("ConcreteWrappingShiftOutOfRange", (), _type("u8"), _call(_member(_int_lit("1", "u8"), "WrappingShiftLeft"), _int_lit("8", "usize")), "type", "shift count"),
        ("UnprovedSymbolicAdd", (("a", _type("u8")), ("b", _type("u8"))), _type("u8"), _binary("+", _variable("a"), _variable("b")), "type", "overflow"),
        ("UnprovedSymbolicDiv", (("a", _type("u8")), ("d", _type("u8"))), _type("u8"), _binary("/", _variable("a"), _variable("d")), "type", "nonzero divisor"),
        ("SignedToNat", (("x", _type("i32")),), _NAT, _call("Nat", _variable("x")), "type", "unsigned"),
        ("NarrowingFrom", (("x", _type("u16")),), _type("u8"), _call(_member(_variable("u8"), "From"), _variable("x")), "type", "TryFrom"),
        ("SignChangingFrom", (("x", _type("i32")),), _type("u32"), _call(_member(_variable("u32"), "From"), _variable("x")), "type", "TryFrom"),
        ("UsizeToU32From", (("x", _type("usize")),), _type("u32"), _call(_member(_variable("u32"), "From"), _variable("x")), "type", "TryFrom"),
        ("BitwiseOnNat", (("a", _NAT), ("b", _NAT)), _NAT, _binary("&", _variable("a"), _variable("b")), "type", "fixed-width integer"),
    ):
        wrong = _Fixture(f"NumericsRefusal_{name}")
        wrong.definition(name, ret_type, param_types, body)
        _refuses(wrong, kind, fragment)

    no_import = _Fixture("UnimportedAlias")
    no_import.definition("UseInt", _type("int"), (("x", _type("int")),), _variable("x"))
    _refuses(no_import, "name", "int")


def _invariant_contract(value: Form, clause_name: str | None = None) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("invariant ")
        name_node = None
        if clause_name is not None:
            name_node = fixture.name(clause_name)
            fixture.write(": ")
        val_node = value(fixture)
        if name_node is not None:
            return fixture.node("contract", start, role="invariant", name=name_node, value=val_node)
        return fixture.node("contract", start, role="invariant", value=val_node)
    return form


def _signed_offset_cancellation() -> None:
    x = _variable("x")
    for amount in (30, 100):
        step = _int_lit(str(amount), "i8")
        shifted = _group(_binary("+", _binary("+", x, step), step))
        for lhs, rhs in ((shifted, x), (x, shifted)):
            case = _Fixture("SignedOffset")
            case.function(
                "Diff", _type("i8"), (("x", _type("i8")),), _binary("-", lhs, rhs),
                contracts=(_contract("requires", _binary("<=", x, _unary_op("-", _int_lit("73", "i8")))),),
            )
            if amount == 100:
                _refuses(case, "type", "subtraction on 'i8' may overflow")
            else:
                elaborate(*case.response())


def _block_stmts(*statements: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("{ ")
        stmt_nodes: list[Node] = []
        for index, stmt in enumerate(statements):
            if index:
                fixture.write(" ")
            stmt_nodes.append(stmt(fixture))
        fixture.write(" }")
        return fixture.node("block", start, statements=stmt_nodes)
    return form


def _return_stmt(value: Form | None = None) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("return")
        val_node = None
        if value is not None:
            fixture.write(" ")
            val_node = value(fixture)
        fixture.write(";")
        return fixture.node("return", start, value=val_node)
    return form


def _let_stmt(name: str, value: Form, value_type: Form | None = None) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("let ")
        type_node = None
        if value_type is not None:
            type_node = value_type(fixture)
            fixture.write(" ")
        binding = fixture.name(name)
        fixture.write(" = ")
        val_node = value(fixture)
        fixture.write(";")
        return fixture.node("let", start, name=binding, type=type_node, grade=None, value=val_node)
    return form


def _var_stmt(name: str, value: Form, value_type: Form | None = None) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("var ")
        type_node = None
        if value_type is not None:
            type_node = value_type(fixture)
            fixture.write(" ")
        binding = fixture.name(name)
        fixture.write(" = ")
        val_node = value(fixture)
        fixture.write(";")
        return fixture.node("var", start, name=binding, type=type_node, grade=None, value=val_node)
    return form


def _assign_stmt(target: Form, operator: str, value: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        tgt_node = target(fixture)
        fixture.write(" ")
        op_node = fixture.name(operator)
        fixture.write(" ")
        val_node = value(fixture)
        fixture.write(";")
        return fixture.node("assignment", start, target=tgt_node, operator=op_node, value=val_node)
    return form


def _expr_stmt(value: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        val_node = value(fixture)
        fixture.write(";")
        return fixture.node("expression_statement", start, value=val_node)
    return form


def _if_stmt(condition: Form, then_blk: Form, else_blk: Form | None = None) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("if (")
        cond_node = condition(fixture)
        fixture.write(") ")
        then_node = then_blk(fixture)
        else_node = None
        if else_blk is not None:
            fixture.write(" else ")
            else_node = else_blk(fixture)
        return fixture.node("if", start, condition=cond_node, **{"then": then_node, "else": else_node})
    return form


def _break_stmt() -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("break;")
        return fixture.node("break", start)
    return form


def _continue_stmt() -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("continue;")
        return fixture.node("continue", start)
    return form


def _foreach_range(var_name: str, start_expr: Form, end_expr: Form,
                   body_stmts: tuple[Form, ...], contracts: tuple[Form, ...] = ()) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("foreach (let ")
        name_node = fixture.name(var_name)
        fixture.write(" in ")
        rstart = fixture.offset
        s_node = start_expr(fixture)
        fixture.write("..")
        e_node = end_expr(fixture)
        range_node: Node = {"kind": "range", "span": [rstart, fixture.offset], "start": s_node, "end": e_node}
        fixture.write(")")
        contract_nodes: list[Node] = []
        for contract in contracts:
            fixture.write(" ")
            contract_nodes.append(contract(fixture))
        fixture.write(" ")
        body_node = _block_stmts(*body_stmts)(fixture)
        return fixture.node("foreach", start, name=name_node, range=range_node,
                            contracts=contract_nodes, body=body_node)
    return form


def _foreach_coll(mode: str, var_name: str, collection: Form, body_stmts: tuple[Form, ...],
                  *, item_type: Form | None = None, contracts: tuple[Form, ...] = ()) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("foreach (")
        fixture.write("let " if mode == "value" else f"{mode} ")
        type_node = None
        if item_type is not None:
            type_node = item_type(fixture)
            fixture.write(" ")
        name_node = fixture.name(var_name)
        fixture.write(" in ")
        coll_node = collection(fixture)
        fixture.write(")")
        contract_nodes: list[Node] = []
        for contract in contracts:
            fixture.write(" ")
            contract_nodes.append(contract(fixture))
        fixture.write(" ")
        body_node = _block_stmts(*body_stmts)(fixture)
        return fixture.node("foreach_collection", start, mode=mode, type=type_node,
                            name=name_node, collection=coll_node,
                            contracts=contract_nodes, body=body_node)
    return form


def _open_lifts(resources: tuple[Form, ...], lifts: tuple[str, ...],
                body_stmts: tuple[Form, ...]) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("open (")
        res_nodes = fixture.forms(resources)
        fixture.write(") lifts ")
        lift_nodes: list[Node] = []
        for index, lift_name in enumerate(lifts):
            if index:
                fixture.write(", ")
            lift_nodes.append(fixture.name(lift_name))
        fixture.write(" ")
        body_node = _block_stmts(*body_stmts)(fixture)
        return fixture.node("open_invariant", start, resources=res_nodes, lifts=lift_nodes, body=body_node)
    return form


def _task_scope(resources: tuple[Form, ...], body_stmts: tuple[Form, ...]) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("scope (")
        res_nodes = fixture.forms(resources)
        fixture.write(") ")
        body_node = _block_stmts(*body_stmts)(fixture)
        return fixture.node("scope", start, resources=res_nodes, body=body_node)
    return form


def _pure_sequences_and_model_reasoning() -> None:
    fixture = _Fixture("Sequences")
    fixture.definition(
        "BuildSeq",
        _type("Seq", _type("u32")),
        (),
        _call(
            _member(
                _call(
                    _member(_call(_member(_variable("Seq"), "Singleton"), _int_lit("10", "u32")), "Append"),
                    _call(
                        _member(_call(_member(_variable("Seq"), "Empty"), generics=(_type("u32"),)), "Append"),
                        _call(_member(_variable("Seq"), "Singleton"), _int_lit("20", "u32")),
                    ),
                ),
                "Update",
            ),
            _natural(1),
            _int_lit("30", "u32"),
        ),
    )
    fixture.theorem(
        "SeqOpsCheck",
        (),
        _binary(
            "==",
            _binary(
                "&&",
                _binary(
                    "&&",
                    _binary("==", _member(_call("BuildSeq"), "Count"), _natural(2)),
                    _binary("==", _call(_member(_call("BuildSeq"), "At"), _natural(1)), _int_lit("30", "u32")),
                ),
                _binary(
                    "&&",
                    _call(_member(_call("BuildSeq"), "Contains"), _int_lit("10", "u32")),
                    _binary(
                        "&&",
                        _call(
                            _member(_call("BuildSeq"), "All"),
                            _inferred_lambda(("x",), _binary(">=", _variable("x"), _int_lit("10", "u32")), bare=True),
                        ),
                        _call(
                            _member(_call("BuildSeq"), "Any"),
                            _inferred_lambda(("x",), _binary("==", _variable("x"), _int_lit("30", "u32")), bare=True),
                        ),
                    ),
                ),
            ),
            _boolean(True),
        ),
        _assert(
            _binary(
                "==",
                _binary(
                    "&&",
                    _binary(
                        "&&",
                        _binary("==", _member(_call("BuildSeq"), "Count"), _natural(2)),
                        _binary("==", _call(_member(_call("BuildSeq"), "At"), _natural(1)), _int_lit("30", "u32")),
                    ),
                    _binary(
                        "&&",
                        _call(_member(_call("BuildSeq"), "Contains"), _int_lit("10", "u32")),
                        _binary(
                            "&&",
                            _call(
                                _member(_call("BuildSeq"), "All"),
                                _inferred_lambda(("x",), _binary(">=", _variable("x"), _int_lit("10", "u32")), bare=True),
                            ),
                            _call(
                                _member(_call("BuildSeq"), "Any"),
                                _inferred_lambda(("x",), _binary("==", _variable("x"), _int_lit("30", "u32")), bare=True),
                            ),
                        ),
                    ),
                ),
                _boolean(True),
            )
        ),
    )
    fixture.theorem(
        "SeqSliceCheck",
        (),
        _binary(
            "==",
            _call(
                _member(
                    _call(_member(_call(_member(_call("BuildSeq"), "Take"), _natural(2)), "Skip"), _natural(1)),
                    "Slice",
                ),
                _natural(0),
                _natural(1),
            ),
            _call(_member(_variable("Seq"), "Singleton"), _int_lit("30", "u32")),
        ),
        _assert(
            _binary(
                "==",
                _call(
                    _member(
                        _call(_member(_call(_member(_call("BuildSeq"), "Take"), _natural(2)), "Skip"), _natural(1)),
                        "Slice",
                    ),
                    _natural(0),
                    _natural(1),
                ),
                _call(_member(_variable("Seq"), "Singleton"), _int_lit("30", "u32")),
            )
        ),
    )
    fixture.theorem(
        "VecModelCheck",
        (),
        _binary(
            "==",
            _member(_call("VCons", _int_lit("7", "u32"), _call("VNil", generics=(_type("u32"),))), "Model"),
            _call(_member(_variable("Seq"), "Singleton"), _int_lit("7", "u32")),
        ),
        _assert(
            _binary(
                "==",
                _member(_call("VCons", _int_lit("7", "u32"), _call("VNil", generics=(_type("u32"),))), "Model"),
                _call(_member(_variable("Seq"), "Singleton"), _int_lit("7", "u32")),
            )
        ),
    )
    fixture.function(
        "MutateSpanFirst",
        _type("Unit"),
        (("s", _modified("ref", _type("Span", _type("byte")))),),
        _block_stmts(
            _expr_stmt(_call(_member(_variable("s"), "Write"), _int_lit("0", "usize"), _int_lit("99", "byte"))),
            _return_stmt(_unit()),
        ),
        block=True,
        contracts=(
            _contract("requires", _member(_variable("s"), "CanRead")),
            _contract("requires", _member(_variable("s"), "CanWrite")),
            _contract("requires", _binary(">", _member(_variable("s"), "Length"), _int_lit("0", "usize"))),
            _contract(
                "ensures",
                _binary(
                    "==",
                    _member(_variable("s"), "Model"),
                    _call(_member(_call("old", _member(_variable("s"), "Model")), "Update"), _natural(0), _int_lit("99", "byte")),
                ),
            ),
        ),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Inductive holdfast_Seq" in emitted and "holdfast_Seq_Update" in emitted,
           "elaborated Gallina omitted Seq definitions")

    oob = _Fixture("SeqAtOutOfBounds")
    oob.definition(
        "BadAt",
        _type("u32"),
        (("s", _type("Seq", _type("u32"))),),
        _call(_member(_variable("s"), "At"), _natural(0)),
    )
    _refuses(oob, "type", "Seq.Count bounds")

    old_outside = _Fixture("OldOutsideCallable")
    old_outside.constant("BadOld", _NAT, _call("old", _natural(1)))
    _refuses(old_outside, "type", "old")

    final_outside = _Fixture("FinalOutsidePostState")
    final_outside.constant("BadFinal", _NAT, _call("final", _natural(1)))
    _refuses(final_outside, "type", "final")

    bad_pred = _Fixture("SeqAllNonPredicate")
    bad_pred.definition(
        "BadAll",
        _BOOL,
        (("s", _type("Seq", _type("u32"))),),
        _call(_member(_variable("s"), "All"), _natural(0)),
    )
    _refuses(bad_pred, "type", "not definitionally equal")


def _mutable_locals_assignments_and_bounded_loops() -> None:
    fixture = _Fixture("LoopsAndLocals")
    fixture.record("Tally", (("Count", _type("usize")), ("Total", _type("u32"))))
    fixture.function(
        "AccumulateRange",
        _type("usize"),
        (),
        _block_stmts(
            _var_stmt("t", _call("Tally", _int_lit("0", "usize"), _int_lit("0", "u32"))),
            _foreach_range(
                "i",
                _int_lit("0", "usize"),
                _int_lit("4", "usize"),
                (
                    _if_stmt(
                        _binary("==", _variable("i"), _int_lit("1", "usize")),
                        _block_stmts(_continue_stmt()),
                    ),
                    _assign_stmt(_member(_variable("t"), "Count"), "+=", _int_lit("1", "usize")),
                    _if_stmt(
                        _binary("==", _variable("i"), _int_lit("2", "usize")),
                        _block_stmts(_break_stmt()),
                    ),
                ),
            ),
            _return_stmt(_member(_variable("t"), "Count")),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit("2", "usize"))),),
    )
    fixture.function(
        "SumVec",
        _type("u32"),
        (("items", _type("Vec", _type("u32"), _natural(3))),),
        _block_stmts(
            _var_stmt("acc", _int_lit("0", "u32")),
            _foreach_coll(
                "value",
                "x",
                _variable("items"),
                (_assign_stmt(_variable("acc"), "=", _call(_member(_variable("acc"), "WrappingAdd"), _variable("x"))),),
            ),
            _return_stmt(_variable("acc")),
        ),
        block=True,
    )
    fixture.function(
        "ZeroAndCountSpan",
        _type("usize"),
        (),
        _block_stmts(
            _var_stmt("buf", _call(_member(_variable("Span"), "AllocZeroed"), _int_lit("3", "usize"))),
            _foreach_coll(
                "ref",
                "b",
                _variable("buf"),
                (_assign_stmt(_variable("b"), "=", _int_lit("7", "byte")),),
            ),
            _var_stmt("sevens", _int_lit("0", "usize")),
            _foreach_coll(
                "in",
                "b",
                _variable("buf"),
                (
                    _if_stmt(
                        _binary("==", _variable("b"), _int_lit("7", "byte")),
                        _block_stmts(_assign_stmt(_variable("sevens"), "=", _call(_member(_variable("sevens"), "WrappingAdd"), _int_lit("1", "usize")))),
                    ),
                ),
            ),
            _return_stmt(_variable("sevens")),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit("3", "usize"))),),
    )
    fixture.function(
        "CheckAllNonZero",
        _BOOL,
        (("s", _modified("in", _type("Span", _type("byte")))), ("n", _type("usize"))),
        _block_stmts(
            _var_stmt("ok", _boolean(True)),
            _foreach_range(
                "i",
                _int_lit("0", "usize"),
                _variable("n"),
                (
                    _let_stmt("v", _index_expr(_variable("s"), _variable("i"))),
                    _if_stmt(
                        _binary("==", _variable("v"), _int_lit("0", "byte")),
                        _block_stmts(_assign_stmt(_variable("ok"), "=", _boolean(False))),
                    ),
                ),
                contracts=(
                    _invariant_contract(
                        _binary(
                            "==>",
                            _variable("ok"),
                            _call(
                                _member(_call(_member(_member(_variable("s"), "Model"), "Take"), _call("Nat", _variable("i"))), "All"),
                                _inferred_lambda(("b",), _binary("!=", _variable("b"), _int_lit("0", "byte")), bare=True),
                            ),
                        )
                    ),
                ),
            ),
            _return_stmt(_variable("ok")),
        ),
        block=True,
        contracts=(
            _contract("requires", _member(_variable("s"), "CanRead")),
            _contract("requires", _binary("==", _member(_variable("s"), "Length"), _variable("n"))),
            _contract(
                "ensures",
                _binary(
                    "==>",
                    _variable("result"),
                    _call(
                        _member(_member(_variable("s"), "Model"), "All"),
                        _inferred_lambda(("b",), _binary("!=", _variable("b"), _int_lit("0", "byte")), bare=True),
                    ),
                ),
            ),
        ),
    )
    source, response = fixture.response()
    elaborate(source, response)

    assign_let = _Fixture("AssignImmutableLet")
    assign_let.function(
        "Bad",
        _NAT,
        (),
        _block_stmts(
            _let_stmt("x", _natural(1)),
            _assign_stmt(_variable("x"), "=", _natural(2)),
            _return_stmt(_variable("x")),
        ),
        block=True,
    )
    _refuses(assign_let, "type", "immutable")

    assign_in_elem = _Fixture("AssignInForeachElem")
    assign_in_elem.function(
        "Bad",
        _type("Unit"),
        (("v", _type("Vec", _type("u32"), _natural(2))),),
        _block_stmts(
            _foreach_coll("in", "x", _variable("v"), (_assign_stmt(_variable("x"), "=", _int_lit("1", "u32")),)),
            _return_stmt(_unit()),
        ),
        block=True,
    )
    _refuses(assign_in_elem, "type", "immutable")

    mutate_frozen = _Fixture("MutateFrozenCollection")
    mutate_frozen.function(
        "Bad",
        _type("Unit"),
        (("buf", _modified("ref", _type("Span", _type("byte")))),),
        _block_stmts(
            _foreach_coll(
                "in",
                "b",
                _variable("buf"),
                (_expr_stmt(_call(_member(_variable("buf"), "Write"), _int_lit("0", "usize"), _int_lit("1", "byte"))),),
            ),
            _return_stmt(_unit()),
        ),
        block=True,
        contracts=(
            _contract("requires", _member(_variable("buf"), "CanRead")),
            _contract("requires", _member(_variable("buf"), "CanWrite")),
            _contract("requires", _binary("==", _member(_variable("buf"), "Length"), _int_lit("2", "usize"))),
        ),
    )
    _refuses(mutate_frozen, "type", "frozen")

    break_outside = _Fixture("BreakOutsideLoop")
    break_outside.function("Bad", _type("Unit"), (), _block_stmts(_break_stmt()), block=True)
    _refuses(break_outside, "type", "inside a loop")

    bad_loop_inv = _Fixture("UnprovedLoopInvariant")
    bad_loop_inv.function(
        "Bad",
        _type("Unit"),
        (("n", _type("usize")),),
        _block_stmts(
            _var_stmt("c", _int_lit("0", "usize")),
            _foreach_range(
                "i",
                _int_lit("0", "usize"),
                _variable("n"),
                (),
                contracts=(_invariant_contract(_binary("==", _variable("c"), _int_lit("1", "usize"))),),
            ),
            _return_stmt(_unit()),
        ),
        block=True,
    )
    _refuses(bad_loop_inv, "type", "loop invariant")


def _record_invariants_and_selective_lifting() -> None:
    fixture = _Fixture("RecordInvariants")
    fixture.record(
        "Window",
        (("Low", _type("u32")), ("High", _type("u32")), ("SpanSize", _type("u32"))),
        contracts=(
            _invariant_contract(_binary("<=", _member(_variable("this"), "Low"), _member(_variable("this"), "High")), "Ordered"),
            _invariant_contract(
                _binary(
                    "==",
                    _member(_variable("this"), "SpanSize"),
                    _call(_member(_member(_variable("this"), "High"), "WrappingSub"), _member(_variable("this"), "Low")),
                ),
                "ConsistentSpan",
            ),
            _invariant_contract(_binary("<=", _member(_variable("this"), "High"), _int_lit("1000", "u32"))),
        ),
    )
    fixture.definition(
        "MakeWindow",
        _type("Window"),
        (),
        _call("Window", _int_lit("10", "u32"), _int_lit("30", "u32"), _int_lit("20", "u32")),
    )
    fixture.definition(
        "ShiftHigh",
        _type("Window"),
        (),
        _with_expr(_call("MakeWindow"), (("High", _int_lit("40", "u32")), ("SpanSize", _int_lit("30", "u32")))),
    )
    fixture.function(
        "ObserveLowLeHigh",
        _BOOL,
        (("w", _type("Window")),),
        _block_stmts(
            _assert(_binary("<=", _member(_variable("w"), "Low"), _member(_variable("w"), "High"))),
            _assert(_binary("<=", _member(_variable("w"), "High"), _int_lit("1000", "u32"))),
            _return_stmt(_binary("<=", _member(_variable("w"), "Low"), _member(_variable("w"), "High"))),
        ),
        block=True,
    )
    fixture.function(
        "AdjustWindowInPlace",
        _type("Window"),
        (("w", _type("Window")),),
        _block_stmts(
            _var_stmt("cur", _variable("w")),
            _open_lifts(
                (_ref_arg(_variable("cur")),),
                ("Ordered", "ConsistentSpan"),
                (
                    _assign_stmt(_member(_variable("cur"), "Low"), "=", _int_lit("50", "u32")),
                    _assign_stmt(_member(_variable("cur"), "High"), "=", _int_lit("80", "u32")),
                    _assign_stmt(
                        _member(_variable("cur"), "SpanSize"),
                        "=",
                        _call(_member(_member(_variable("cur"), "High"), "WrappingSub"), _member(_variable("cur"), "Low")),
                    ),
                ),
            ),
            _assert(_binary("<=", _member(_variable("cur"), "Low"), _member(_variable("cur"), "High"))),
            _return_stmt(_variable("cur")),
        ),
        block=True,
    )
    source, response = fixture.response()
    elaborate(source, response)

    bad_ctor = _Fixture("RecordInvariantBadCtor")
    bad_ctor.record(
        "Pair",
        (("A", _type("u32")), ("B", _type("u32"))),
        contracts=(_invariant_contract(_binary("<=", _member(_variable("this"), "A"), _member(_variable("this"), "B")), "Ordered"),),
    )
    bad_ctor.definition("Bad", _type("Pair"), (), _call("Pair", _int_lit("10", "u32"), _int_lit("5", "u32")))
    _refuses(bad_ctor, "type", "Ordered")

    bad_with = _Fixture("RecordInvariantBadWith")
    bad_with.record(
        "Pair",
        (("A", _type("u32")), ("B", _type("u32"))),
        contracts=(_invariant_contract(_binary("<=", _member(_variable("this"), "A"), _member(_variable("this"), "B")), "Ordered"),),
    )
    bad_with.definition(
        "Bad",
        _type("Pair"),
        (),
        _with_expr(_call("Pair", _int_lit("1", "u32"), _int_lit("5", "u32")), (("A", _int_lit("10", "u32")),)),
    )
    _refuses(bad_with, "type", "Ordered")

    unlifted_violation = _Fixture("RecordUnliftedViolation")
    unlifted_violation.record(
        "Pair",
        (("A", _type("u32")), ("B", _type("u32"))),
        contracts=(_invariant_contract(_binary("<=", _member(_variable("this"), "A"), _member(_variable("this"), "B")), "Ordered"),),
    )
    unlifted_violation.function(
        "Bad",
        _type("Pair"),
        (),
        _block_stmts(
            _var_stmt("p", _call("Pair", _int_lit("1", "u32"), _int_lit("5", "u32"))),
            _assign_stmt(_member(_variable("p"), "A"), "=", _int_lit("10", "u32")),
            _return_stmt(_variable("p")),
        ),
        block=True,
    )
    _refuses(unlifted_violation, "type", "Ordered")

    unrestored_scope = _Fixture("RecordUnrestoredScope")
    unrestored_scope.record(
        "Pair",
        (("A", _type("u32")), ("B", _type("u32"))),
        contracts=(_invariant_contract(_binary("<=", _member(_variable("this"), "A"), _member(_variable("this"), "B")), "Ordered"),),
    )
    unrestored_scope.function(
        "Bad",
        _type("Pair"),
        (),
        _block_stmts(
            _var_stmt("p", _call("Pair", _int_lit("1", "u32"), _int_lit("5", "u32"))),
            _open_lifts(
                (_ref_arg(_variable("p")),),
                ("Ordered",),
                (_assign_stmt(_member(_variable("p"), "A"), "=", _int_lit("10", "u32")),),
            ),
            _return_stmt(_variable("p")),
        ),
        block=True,
    )
    _refuses(unrestored_scope, "type", "Ordered")

    escape_call = _Fixture("RecordLiftedEscapeCall")
    escape_call.record(
        "Pair",
        (("A", _type("u32")), ("B", _type("u32"))),
        contracts=(_invariant_contract(_binary("<=", _member(_variable("this"), "A"), _member(_variable("this"), "B")), "Ordered"),),
    )
    escape_call.definition("ReadA", _type("u32"), (("p", _type("Pair")),), _member(_variable("p"), "A"))
    escape_call.function(
        "Bad",
        _type("Pair"),
        (),
        _block_stmts(
            _var_stmt("p", _call("Pair", _int_lit("1", "u32"), _int_lit("5", "u32"))),
            _open_lifts(
                (_ref_arg(_variable("p")),),
                ("Ordered",),
                (_let_stmt("x", _call("ReadA", _variable("p"))),),
            ),
            _return_stmt(_variable("p")),
        ),
        block=True,
    )
    _refuses(escape_call, "type", "lifted")

    unknown_clause = _Fixture("RecordUnknownLiftClause")
    unknown_clause.record(
        "Pair",
        (("A", _type("u32")), ("B", _type("u32"))),
        contracts=(_invariant_contract(_binary("<=", _member(_variable("this"), "A"), _member(_variable("this"), "B")), "Ordered"),),
    )
    unknown_clause.function(
        "Bad",
        _type("Pair"),
        (),
        _block_stmts(
            _var_stmt("p", _call("Pair", _int_lit("1", "u32"), _int_lit("5", "u32"))),
            _open_lifts((_ref_arg(_variable("p")),), ("Missing",), ()),
            _return_stmt(_variable("p")),
        ),
        block=True,
    )
    _refuses(unknown_clause, "name", "Missing")

    immutable = _Fixture("ImmutableInvariantOwner")
    immutable.record("Cell", (("Value", _NAT),), contracts=(
        _invariant_contract(_binary("<=", _variable("Value"), _natural(10)), "Bounded"),
    ))
    immutable.function("Change", _NAT, (), _block_stmts(
        _let_stmt("cell", _call("Cell", _natural(1))),
        _open_lifts((_ref_arg(_variable("cell")),), ("Bounded",), (
            _assign_stmt(_member(_variable("cell"), "Value"), "=", _natural(9)),
        )),
        _return_stmt(_member(_variable("cell"), "Value")),
    ), block=True)
    _refuses(immutable, "type", "immutable binding 'cell'")

    # The surface parser recognizes task scopes. Mathematical elaboration refuses them.
    task_scope = _Fixture("TaskScopeIsNotInvariantLifting")
    task_scope.record(
        "Pair",
        (("A", _type("u32")), ("B", _type("u32"))),
        contracts=(_invariant_contract(_binary("<=", _member(_variable("this"), "A"), _member(_variable("this"), "B")), "Ordered"),),
    )
    task_scope.function(
        "Bad",
        _type("Pair"),
        (),
        _block_stmts(
            _var_stmt("p", _call("Pair", _int_lit("1", "u32"), _int_lit("5", "u32"))),
            _task_scope((_ref_arg(_variable("p")),), ()),
            _return_stmt(_variable("p")),
        ),
        block=True,
    )
    _refuses(task_scope, "unsupported", "'scope' is outside mathematical elaboration")


def _mandatory_result_use() -> None:
    result = _type("Result", _type("Unit"), _type("u32"))
    outcome = _variable("outcome")
    success = _call("Ok", _unit(), generics=(_type("Unit"), _type("u32")))
    handles = _is_expr(outcome, _pat_ctor("Ok", _pat_wild()))
    for name, statements in (
        ("Ignored", (_let_stmt("unused", outcome), _return_stmt(_unit()))),
        ("LostTemporary", (_expr_stmt(success), _return_stmt(_unit()))),
        ("OnePath", (_if_stmt(_variable("flag"), _block_stmts(_let_stmt("seen", handles))),
                     _return_stmt(_unit()))),
        ("Overwrite", (_var_stmt("pending", outcome), _assign_stmt(_variable("pending"), "=", success),
                       _return_stmt(_unit()))),
        ("EarlyError", (_let_stmt("other", success), _let_stmt("payload", _propagate(outcome)),
                        _return_stmt(_variable("other")))),
    ):
        fixture = _Fixture(name)
        fixture.function("Probe", result if name == "EarlyError" else _type("Unit"),
                         (("outcome", result), ("flag", _BOOL)), _block_stmts(*statements), block=True)
        _refuses(fixture, "type", "unexamined Result")

    fixture = _Fixture("Handled")
    fixture.function("Forward", result, (("outcome", result),), outcome)
    fixture.function("Use", _BOOL, (("outcome", result),),
                     _block_stmts(_let_stmt("forwarded", _call("Forward", outcome)),
                                  _return_stmt(_is_expr(_variable("forwarded"), _pat_ctor("Ok", _pat_wild())))),
                     block=True)
    source, response = fixture.response()
    elaborate(source, response)

    generic = _Fixture("GenericVerdictDiscard")
    generic.function("Lose", _NAT, (("item", _type("T")),), _natural(0), generics=(("type", "T", None),))
    generic.function("Bad", _NAT, (("outcome", result),), _call("Lose", outcome))
    _refuses(generic, "type", "without a checked verdict parameter")

    partial = _Fixture("ParametricDrop")
    owned_t = _modified("owned", _type("T"))
    partial.function("KeepFirst", _type("T"), (("a", owned_t), ("b", owned_t)),
                     _move_arg(_variable("a")), generics=(("type", "T", None),))
    partial.function("Call", result, (("x", _modified("owned", result)), ("y", _modified("owned", result))),
                     _call("KeepFirst", _move_arg(_variable("x")), _move_arg(_variable("y"))))
    _refuses(partial, "type", "without a checked verdict parameter")

    for loss in ("none", "field", "partial"):
        pack = _Fixture("ParametricEnvelope")
        t = _type("T")
        params = (("type", "T", None),)
        owned = _modified("owned", t)
        pack.record("Envelope", (("First", owned), ("Second", owned)), generics=params)
        pack.function("Pack", _type("Envelope", t), (("a", owned), ("b", owned)),
                      _call("Envelope", _move_arg(_variable("b")), _move_arg(_variable("a")), generics=(t,)),
                      generics=params)
        if loss == "partial":
            pack.function("Discard", _BOOL, (("x", _modified("owned", result)),),
                          _block_stmts(_let_stmt("unused", _call("Pack", _move_arg(_variable("x")))),
                                       _return_stmt(_boolean(True))), block=True)
            _refuses(pack, "type", "without a checked verdict parameter")
            continue
        pack.function("Inspect", _BOOL, (("x", _modified("owned", result)), ("y", _modified("owned", result))),
                      _block_stmts(
                          _let_stmt("pair", _call("Pack", _move_arg(_variable("x")), _move_arg(_variable("y")))),
                          _let_stmt("seen", _is_expr(_member(_variable("pair"), "First"), _pat_ctor("Ok", _pat_wild()))),
                          _return_stmt(_variable("seen") if loss == "field" else
                                       _is_expr(_member(_variable("pair"), "Second"), _pat_ctor("Ok", _pat_wild()))),
                      ), block=True)
        if loss == "field":
            _refuses(pack, "type", "unexamined Result 'pair.Second'")
        else:
            elaborate(*pack.response())

    for loss in ("none", "sink", "caller"):
        relay = _Fixture("ParametricTransfer")
        payload = _type("T")
        box = _type("Box", result)
        parameters = (("type", "T", None),)
        relay.record("Box", (("Pending", payload),), generics=parameters)
        if loss == "sink":
            relay.function("Forward", _NAT, (("item", payload),), _natural(0), generics=parameters)
            relay.function("Call", _NAT, (("box", box),), _call("Forward", _variable("box")))
            _refuses(relay, "type", "without a checked verdict parameter")
            continue
        relay.function("Forward", payload, (("item", _modified("owned", payload)),),
                       _move_arg(_variable("item")), generics=parameters)
        relay.function("Call", _BOOL, (("box", _modified("owned", box)),), _block_stmts(
            _let_stmt("again", _call("Forward", _move_arg(_variable("box")))),
            _return_stmt(_boolean(True) if loss == "caller" else
                         _is_expr(_member(_variable("again"), "Pending"), _pat_ctor("Ok", _pat_wild()))),
        ), block=True)
        if loss == "caller":
            _refuses(relay, "type", "unexamined Result 'again.Pending'")
        else:
            elaborate(*relay.response())

    for discards in (True, False):
        wrapped = _Fixture("WrappedVerdict")
        wrapped.union("Message", (("Pending", (("Value", result),)), ("Done", ())))
        wrapped.function("Inspect", _BOOL, (("message", _type("Message")),), _match_expr(_variable("message"), (
            (_pat_ctor("Pending", _pat_wild() if discards else _pat_bind("stored")),
             _boolean(True) if discards else _is_expr(_variable("stored"), _pat_ctor("Ok", _pat_wild()))),
            (_pat_ctor("Done"), _boolean(False)),
        )))
        if discards:
            _refuses(wrapped, "type", "unexamined Result in wildcard pattern")
        else:
            elaborate(*wrapped.response())

    for ignores_second in (True, False):
        fields = _Fixture("VerdictFields")
        fields.record("Envelope", (("First", result), ("Second", result)))
        fields.function("Inspect", _BOOL, (("e", _type("Envelope")),), _block_stmts(
            _let_stmt("first", _is_expr(_member(_variable("e"), "First"), _pat_ctor("Ok", _pat_wild()))),
            _return_stmt(_variable("first") if ignores_second else
                         _is_expr(_member(_variable("e"), "Second"), _pat_ctor("Ok", _pat_wild()))),
        ), block=True)
        if ignores_second:
            _refuses(fields, "type", "unexamined Result 'e.Second'")
        else:
            elaborate(*fields.response())

    for discards in (True, False):
        pair = _Fixture("TupleVerdict")
        pair.function("Inspect", _BOOL, (("pair", _tuple(result, _NAT, types=True)),),
                      _let_pattern(_pat_tuple(_pat_wild() if discards else _pat_bind("verdict"), _pat_wild()),
                                   _variable("pair"), _boolean(True) if discards else
                                   _is_expr(_variable("verdict"), _pat_ctor("Ok", _pat_wild())), block=True),
                      block=True)
        if discards:
            _refuses(pair, "type", "unexamined Result in wildcard binding")
        else:
            elaborate(*pair.response())


def _span_writeback_and_copy() -> None:
    zero, one, two = (_int_lit(str(i), "usize") for i in range(3))
    buf, left, right, src, count = map(_variable, ("buf", "left", "right", "src", "count"))
    eleven = _int_lit("11", "u8")
    nested = _Fixture("NestedSlices")
    nested.function(
        "Observe", _type("byte"), (),
        _block_stmts(
            _var_stmt("buf", _call(_member(_variable("Span"), "AllocZeroed"), _int_lit("6", "usize"))),
            _let_stmt("left", _call(_member(buf, "Slice"), one, _int_lit("4", "usize"))),
            _var_stmt("right", _call(_member(left, "Slice"), one, one)),
            _assign_stmt(_index_expr(right, zero), "=", eleven),
            _assert(_binary("==", _index_expr(buf, one), _int_lit("0", "u8"))),
            _return_stmt(_index_expr(buf, two)),
        ), block=True, contracts=(_contract("ensures", _binary("==", _variable("result"), eleven)),),
    )
    elaborate(*nested.response())

    divide = _return_stmt(_binary("/", eleven, _index_expr(buf, zero)))
    span = _modified("ref", _type("Span", _type("byte")))
    for byte in ("0", "3"):
        value = _int_lit(byte, "u8")
        copy_case = _Fixture("CopyAfterWrite")
        copy_case.function(
            "Observe", _type("byte"), (("src", span), ("buf", span), ("count", _type("usize"))),
            _block_stmts(
                _expr_stmt(_call(_member(src, "Write"), zero, value)),
                _expr_stmt(_call(_member(buf, "CopyPrefix"), src, count)),
                divide,
            ), block=True,
            contracts=tuple(_contract("requires", condition) for condition in (
                _member(src, "CanRead"), _member(src, "CanWrite"), _member(buf, "CanRead"), _member(buf, "CanWrite"),
                _call(_member(buf, "Disjoint"), src), _binary(">", count, zero),
                _binary("<=", count, _member(src, "Length")), _binary("<=", count, _member(buf, "Length")),
                _binary("==", _index_expr(src, zero), eleven),
            )),
        )
        fixtures = [copy_case]
        for width in (one, count):
            siblings = _Fixture("SiblingSlices")
            siblings.function(
                "Observe", _type("byte"), (("count", _type("usize")),),
                _block_stmts(
                    _var_stmt("buf", _call(_member(_variable("Span"), "AllocZeroed"), two)),
                    _expr_stmt(_call(_member(buf, "Write"), zero, eleven)),
                    _var_stmt("left", _call(_member(buf, "Slice"), zero, one)),
                    _var_stmt("right", _call(_member(buf, "Slice"), one, one)),
                    _expr_stmt(_call(_member(left, "Fill"), zero, width, value)),
                    _expr_stmt(_call(_member(right, "Fill"), zero, width, eleven)),
                    divide,
                ), block=True, contracts=(_contract("requires", _binary("==", count, one)),),
            )
            fixtures.append(siblings)
        for case in fixtures:
            if byte == "0":
                _refuses(case, "type", "nonzero divisor")
            else:
                elaborate(*case.response())


def _slot_receiver_write_and_transfer_identity() -> None:
    zero, one, two = (_int_lit(str(i), "usize") for i in range(3))
    src, peer, dst = map(_variable, ("src", "peer", "dst"))
    first, second = _int_lit("11", "u8"), _int_lit("22", "u8")

    def allocate(name: str, base: str) -> Form:
        return _var_stmt(name, _call(_member(_variable("Slots"), "AllocVacant"), _int_lit(base, "usize"),
                                     generics=(_type("byte"), _natural(4))))

    for transferred, amount in ((src, two), (peer, one), (peer, two)):
        case = _Fixture("SlotIdentity")
        case.function(
            "Relocate", _type("byte"), (),
            _block_stmts(
                allocate("src", "0"), allocate("peer", "8"), allocate("dst", "16"),
                _expr_stmt(_call(_member(src, "Write"), zero, first)),
                _expr_stmt(_call(_member(src, "Push"), second)),
                _expr_stmt(_call(_member(peer, "Write"), zero, first)),
                *([_expr_stmt(_call(_member(peer, "Push"), second))] if amount is two else []),
                _expr_stmt(_call("CopyRepresentation", src, _ref_arg(dst), two)),
                _expr_stmt(_call("TransferType", _ref_arg(transferred), _ref_arg(dst), amount)),
                _return_stmt(_index_expr(dst, zero)),
            ), block=True, contracts=(_contract("ensures", _binary("==", _variable("result"), first)),),
        )
        if transferred is src:
            elaborate(*case.response())
        else:
            _refuses(case, "type", "CopyRepresentation from the current source")


def _slot_predicates_preserve_authority() -> None:
    slot_type = _type("Slots", _type("u32"), _natural(4))
    zero, one = _int_lit("0", "usize"), _int_lit("1", "usize")
    src, dst = _variable("src"), _variable("dst")
    live = _call("LivePrefix", src, one)
    vacancy = _call("VacantRange", src, zero, one)
    for assumption in (vacancy, _member(src, "CanWrite")):
        fixture = _Fixture("WriteOnly")
        fixture.function("Bad", _type("u32"), (("src", _modified("ref", slot_type)),),
                         _call(_member(_variable("Slots"), "Read"), src, zero),
                         contracts=(_contract("requires", assumption),))
        _refuses(fixture, "type", "Slots.CanRead")
    readonly = _Fixture("LiveReadOnly")
    readonly.function("Bad", _type("Unit"), (("src", _modified("ref", slot_type)), ("dst", _modified("ref", slot_type))),
                      _block_stmts(_expr_stmt(_call("TransferType", _ref_arg(src), _ref_arg(dst), one)), _return_stmt(_unit())),
                      block=True, contracts=(_contract("requires", live),))
    _refuses(readonly, "type", "source has write permission")

    metadata = (_member(src, "CanRead"), _binary("==", _member(src, "LiveCount"), one))
    model_length = _binary("==", _member(_member(src, "Model"), "Count"), _natural(1))
    for assumptions, expected in ((metadata, False), ((*metadata, model_length), True)):
        fixture = _Fixture("ModelLength")
        fixture.function("NeedLive", _type("Unit"), (("src", slot_type),), _unit(), contracts=(_contract("requires", live),))
        fixture.function("Use", _type("Unit"), (("src", slot_type),), _call("NeedLive", src),
                         contracts=tuple(_contract("requires", condition) for condition in assumptions))
        if expected:
            elaborate(*fixture.response())
        else:
            _refuses(fixture, "type", "precondition")


def _vacant_slots_and_two_step_relocation() -> None:
    fixture = _Fixture("SlotsAndRelocation")
    fixture.function(
        "WriteAndReadTwo",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("s", _call(_member(_variable("Slots"), "AllocVacant"), generics=(_type("u32"), _natural(4)))),
            _expr_stmt(_call(_member(_variable("Slots"), "Write"), _ref_arg(_variable("s")), _int_lit("0", "usize"), _int_lit("11", "u32"))),
            _expr_stmt(_call(_member(_variable("Slots"), "Write"), _ref_arg(_variable("s")), _int_lit("1", "usize"), _int_lit("22", "u32"))),
            _assert(_call("LivePrefix", _variable("s"), _int_lit("2", "usize"))),
            _assert(_call("VacantSuffix", _variable("s"), _int_lit("2", "usize"))),
            _let_stmt("first", _call(_member(_variable("Slots"), "Read"), _variable("s"), _int_lit("0", "usize"))),
            _let_stmt("second", _call(_member(_variable("Slots"), "Read"), _variable("s"), _int_lit("1", "usize"))),
            _return_stmt(_call(_member(_variable("first"), "WrappingAdd"), _variable("second"))),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit("33", "u32"))),),
    )
    fixture.function(
        "RelocatePrefix",
        _type("Unit"),
        (
            ("dst", _modified("ref", _type("Slots", _type("u32"), _variable("M")))),
            ("src", _modified("ref", _type("Slots", _type("u32"), _variable("N")))),
            ("count", _type("usize")),
        ),
        _block_stmts(
            _expr_stmt(
                _call(
                    "CopyRepresentation",
                    _variable("src"),
                    _ref_arg(_variable("dst")),
                    _variable("count"),
                )
            ),
            _expr_stmt(
                _call(
                    "TransferType",
                    _ref_arg(_variable("src")),
                    _ref_arg(_variable("dst")),
                    _variable("count"),
                    generics=(_type("u32"),),
                )
            ),
            _return_stmt(_unit()),
        ),
        block=True,
        generics=(("ghost", "M", _type("usize")), ("ghost", "N", _type("usize"))),
        contracts=(
            _contract("requires", _call(_member(_variable("Slots"), "Disjoint"), _variable("dst"), _variable("src"))),
            _contract("requires", _binary("<=", _variable("count"), _variable("N"))),
            _contract("requires", _binary("<=", _variable("count"), _variable("M"))),
            _contract("requires", _member(_variable("src"), "CanWrite")),
            _contract("requires", _member(_variable("dst"), "CanRead")),
            _contract("requires", _call("LivePrefix", _variable("src"), _variable("count"))),
            _contract("requires", _call("VacantSuffix", _variable("src"), _variable("count"))),
            _contract("requires", _call("VacantRange", _variable("dst"), _int_lit("0", "usize"), _variable("M"))),
            _contract("ensures", _call("LivePrefix", _variable("dst"), _variable("count"))),
            _contract("ensures", _call("VacantSuffix", _variable("dst"), _variable("count"))),
            _contract("ensures", _call("VacantRange", _variable("src"), _int_lit("0", "usize"), _variable("N"))),
            _contract(
                "ensures",
                _binary(
                    "==",
                    _call("PrefixModel", _variable("dst"), _variable("count")),
                    _call("old", _call("PrefixModel", _variable("src"), _variable("count"))),
                ),
            ),
        ),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Inductive holdfast_Slots" in emitted and "holdfast_Slots_TransferType" in emitted,
           "elaborated Gallina omitted Slots definitions")

    # Both concrete capacities must elaborate the same symbolic range transition.
    for cap_lit in ("4", "1000000000"):
        cap_fix = _Fixture(f"SlotsCap_{cap_lit}")
        cap_fix.function(
            "RelocFixed",
            _type("Unit"),
            (
                ("dst", _modified("ref", _type("Slots", _type("u32"), _int_lit(cap_lit, "usize")))),
                ("src", _modified("ref", _type("Slots", _type("u32"), _int_lit(cap_lit, "usize")))),
                ("count", _type("usize")),
            ),
            _block_stmts(
                _expr_stmt(
                    _call(
                        "CopyRepresentation",
                        _variable("src"),
                        _ref_arg(_variable("dst")),
                        _variable("count"),
                    )
                ),
                _expr_stmt(
                    _call(
                        "TransferType",
                        _ref_arg(_variable("src")),
                        _ref_arg(_variable("dst")),
                        _variable("count"),
                        generics=(_type("u32"),),
                    )
                ),
                _return_stmt(_unit()),
            ),
            block=True,
            contracts=(
                _contract("requires", _call(_member(_variable("Slots"), "Disjoint"), _variable("dst"), _variable("src"))),
                _contract("requires", _binary("<=", _variable("count"), _int_lit(cap_lit, "usize"))),
                _contract("requires", _member(_variable("src"), "CanWrite")),
                _contract("requires", _member(_variable("dst"), "CanRead")),
                _contract("requires", _call("LivePrefix", _variable("src"), _variable("count"))),
                _contract("requires", _call("VacantRange", _variable("dst"), _int_lit("0", "usize"), _int_lit(cap_lit, "usize"))),
                _contract("ensures", _call("LivePrefix", _variable("dst"), _variable("count"))),
            ),
        )
        cs, cr = cap_fix.response()
        elaborate(cs, cr)

    for operation in ("CopyRepresentation", "TransferType"):
        opaque = _Fixture("OpaqueRelocation")
        slots_t = _modified("ref", _type("Slots", _T, _natural(4)))
        opaque.function(
            "RelocateUnknown", _type("Unit"), (("src", slots_t), ("dst", slots_t)),
            _block_stmts(_expr_stmt(_call(operation, _ref_arg(_variable("src")),
                                          _ref_arg(_variable("dst")), _int_lit("1", "usize"))),
                         _return_stmt(_unit())),
            block=True, generics=(("type", "T", None),),
        )
        _refuses(opaque, "unsupported", "mode-crossing represented value type")

    read_vacant = _Fixture("SlotsReadVacant")
    read_vacant.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("s", _call(_member(_variable("Slots"), "AllocVacant"), generics=(_type("u32"), _natural(4)))),
            _return_stmt(_call(_member(_variable("Slots"), "Read"), _variable("s"), _int_lit("0", "usize"))),
        ),
        block=True,
    )
    _refuses(read_vacant, "type", "LivePrefix")

    write_non_vacant = _Fixture("SlotsWriteNonVacant")
    write_non_vacant.function(
        "Bad",
        _type("Unit"),
        (),
        _block_stmts(
            _var_stmt("s", _call(_member(_variable("Slots"), "AllocVacant"), generics=(_type("u32"), _natural(4)))),
            _expr_stmt(_call(_member(_variable("Slots"), "Write"), _ref_arg(_variable("s")), _int_lit("0", "usize"), _int_lit("1", "u32"))),
            _expr_stmt(_call(_member(_variable("Slots"), "Write"), _ref_arg(_variable("s")), _int_lit("0", "usize"), _int_lit("2", "u32"))),
            _return_stmt(_unit()),
        ),
        block=True,
    )
    _refuses(write_non_vacant, "type", "VacantRange")

    copy_no_disjoint = _Fixture("SlotsCopyWithoutDisjoint")
    copy_no_disjoint.function(
        "Bad",
        _type("Unit"),
        (
            ("dst", _modified("ref", _type("Slots", _type("u32"), _int_lit("4", "usize")))),
            ("src", _modified("in", _type("Slots", _type("u32"), _int_lit("4", "usize")))),
        ),
        _block_stmts(
            _expr_stmt(
                _call(
                    "CopyRepresentation",
                    _variable("src"),
                    _ref_arg(_variable("dst")),
                    _int_lit("2", "usize"),
                )
            ),
            _return_stmt(_unit()),
        ),
        block=True,
        contracts=(
            _contract("requires", _call("LivePrefix", _variable("src"), _int_lit("2", "usize"))),
            _contract("requires", _call("VacantRange", _variable("dst"), _int_lit("0", "usize"), _int_lit("4", "usize"))),
        ),
    )
    _refuses(copy_no_disjoint, "type", "Disjoint")

    transfer_without_copy = _Fixture("SlotsTransferWithoutCopy")
    transfer_without_copy.function(
        "Bad",
        _type("Unit"),
        (
            ("dst", _modified("ref", _type("Slots", _type("u32"), _int_lit("4", "usize")))),
            ("src", _modified("ref", _type("Slots", _type("u32"), _int_lit("4", "usize")))),
        ),
        _block_stmts(
            _expr_stmt(
                _call(
                    "TransferType",
                    _ref_arg(_variable("src")),
                    _ref_arg(_variable("dst")),
                    _int_lit("2", "usize"),
                    generics=(_type("u32"),),
                )
            ),
            _return_stmt(_unit()),
        ),
        block=True,
        contracts=(
            _contract("requires", _call(_member(_variable("Slots"), "Disjoint"), _variable("dst"), _variable("src"))),
            _contract("requires", _member(_variable("src"), "CanWrite")),
            _contract("requires", _call("LivePrefix", _variable("src"), _int_lit("2", "usize"))),
            _contract("requires", _call("VacantRange", _variable("dst"), _int_lit("0", "usize"), _int_lit("4", "usize"))),
        ),
    )
    _refuses(transfer_without_copy, "type", "CopyRepresentation")


def _char_lit(spelling: str) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(spelling)
        return fixture.node("character", start, value=spelling)
    return form


def _pat_char(spelling: str) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(spelling)
        return fixture.node("character_pattern", start, value=spelling)
    return form


def _pat_string(spelling: str) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write(spelling)
        return fixture.node("string_pattern", start, value=spelling)
    return form


def _index_expr(receiver: Form, index: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        val_node = receiver(fixture)
        fixture.write("[")
        idx_node = index(fixture)
        fixture.write("]")
        return fixture.node("index", start, value=val_node, index=idx_node)
    return form


def _while_stmt(
    condition: Form,
    body_stmts: tuple[Form, ...],
    contracts: tuple[Form, ...] = (),
) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("while (")
        cond_node = condition(fixture)
        fixture.write(")")
        contract_nodes: list[Node] = []
        for contract in contracts:
            fixture.write(" ")
            contract_nodes.append(contract(fixture))
        fixture.write(" ")
        body_node = _block_stmts(*body_stmts)(fixture)
        return fixture.node(
            "while",
            start,
            condition=cond_node,
            contracts=contract_nodes,
            body=body_node,
        )
    return form


def _record_def_member(
    name: str,
    result: Form,
    parameters: tuple[Parameter, ...],
    value: Form,
    *,
    generics: tuple[Generic, ...] = (),
    contracts: tuple[Form, ...] = (),
) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("public definition ")
        annotation = result(fixture)
        fixture.write(" ")
        binding = fixture.name(name)
        generic_nodes = fixture.generics(generics)
        parameter_nodes = fixture.parameters(parameters)
        obligations: list[Node] = []
        for contract in contracts:
            fixture.write(" ")
            obligations.append(contract(fixture))
        fixture.write(" => ")
        body = value(fixture)
        fixture.write(";")
        return fixture.node(
            "definition",
            start,
            name=binding,
            result=annotation,
            generics=generic_nodes,
            parameters=parameter_nodes,
            contracts=obligations,
            value=body,
            modifiers=["public"],
        )
    return form


def _record_fn_member(
    name: str,
    result: Form,
    parameters: tuple[Parameter, ...],
    value: Form,
    *,
    block: bool = False,
    generics: tuple[Generic, ...] = (),
    contracts: tuple[Form, ...] = (),
) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("public ")
        annotation = result(fixture)
        fixture.write(" ")
        binding = fixture.name(name)
        generic_nodes = fixture.generics(generics)
        parameter_nodes = fixture.parameters(parameters)
        obligations: list[Node] = []
        for contract in contracts:
            fixture.write(" ")
            obligations.append(contract(fixture))
        fixture.write(" ")
        if block:
            body = value(fixture)
        else:
            bstart = fixture.offset
            fixture.write("=> ")
            ret_val = value(fixture)
            fixture.write(";")
            body = fixture.node("expression_body", bstart, value=ret_val)
        return fixture.node(
            "function",
            start,
            name=binding,
            result=annotation,
            generics=generic_nodes,
            parameters=parameter_nodes,
            contracts=obligations,
            body=body,
            cancel=None,
            modifiers=["public"],
        )
    return form


def _record_with_members(
    fixture: _Fixture,
    name: str,
    parameters: tuple[Parameter, ...],
    members: tuple[Form, ...],
    *,
    generics: tuple[Generic, ...] = (),
    contracts: tuple[Form, ...] = (),
) -> None:
    fixture.write("\n")
    start = fixture.offset
    fixture.write("public record ")
    binding = fixture.name(name)
    generic_nodes = fixture.generics(generics)
    parameter_nodes = fixture.parameters(parameters)
    obligations: list[Node] = []
    for contract in contracts:
        fixture.write(" ")
        obligations.append(contract(fixture))
    fixture.write(" {")
    member_nodes: list[Node] = []
    for member in members:
        fixture.write(" ")
        member_nodes.append(member(fixture))
    fixture.write(" }")
    fixture.declarations.append(
        fixture.node(
            "record",
            start,
            name=binding,
            generics=generic_nodes,
            parameters=parameter_nodes,
            contracts=obligations,
            declarations=member_nodes,
            modifiers=["public"],
        )
    )


def _characters_conversions_patterns_and_formatting() -> None:
    fixture = _Fixture("Characters")
    fixture.constant("AsciiA", _type("char"), _char_lit("'A'"))
    fixture.constant("Newline", _type("char"), _char_lit(r"'\n'"))
    fixture.constant("HexA", _type("char"), _char_lit(r"'\u{41}'"))
    fixture.constant("GreekAlpha", _type("char"), _char_lit(r"'\u{03B1}'"))
    fixture.definition(
        "IsAsciiUpper",
        _BOOL,
        (("c", _type("char")),),
        _binary(
            "&&",
            _binary(">=", _variable("c"), _char_lit("'A'")),
            _binary("<=", _variable("c"), _char_lit("'Z'")),
        ),
    )
    fixture.definition(
        "ClassifyPunct",
        _NAT,
        (("c", _type("char")),),
        _match_expr(
            _variable("c"),
            (
                (_pat_char("':'"), _natural(1)),
                (_pat_char("'/'"), _natural(2)),
                (_pat_wild(), _natural(0)),
            ),
        ),
    )
    fixture.definition(
        "ClassifyTag",
        _NAT,
        (("tag", _type("Vec", _NAT, _natural(2))),),
        _match_expr(
            _variable("tag"),
            (
                (_pat_string('"ok"'), _natural(1)),
                (_pat_string('"no"'), _natural(2)),
                (_pat_wild(), _natural(0)),
            ),
        ),
    )
    fixture.definition(
        "FormatSep",
        _type("TextBuilder", _natural(8)),
        (("b", _type("TextBuilder", _natural(8))), ("c", _type("char"))),
        _call(
            _member(_variable("b"), "Write"),
            _interpolated_literal('$"[{', _variable("c"), '}]"'),
        ),
        contracts=(_contract("requires", _binary("<=", _variable("c"), _char_lit("'Z'"))),),
    )
    char_conj = _binary(
        "&&",
        _binary("==", _variable("AsciiA"), _variable("HexA")),
        _binary(
            "&&",
            _binary("==", _call("Nat", _variable("AsciiA")), _natural(65)),
            _binary(
                "&&",
                _binary(
                    "==",
                    _call(_member(_variable("u32"), "From"), _variable("GreekAlpha")),
                    _int_lit("0x03B1", "u32"),
                ),
                _binary(
                    "&&",
                    _binary(
                        "==",
                        _call(_member(_variable("char"), "From"), _int_lit("65", "u8")),
                        _char_lit("'A'"),
                    ),
                    _binary(
                        "&&",
                        _binary(
                            "==",
                            _call(_member(_variable("char"), "TryFrom"), _int_lit("0xD800", "u32")),
                            _call("Err", _variable("OutOfRange"), generics=(_type("char"), _type("ConversionError"))),
                        ),
                        _binary(
                            "&&",
                            _binary("==", _call("ClassifyPunct", _char_lit("':'")), _natural(1)),
                            _binary("==", _call("ClassifyTag", _string_literal('"ok"')), _natural(1)),
                        ),
                    ),
                ),
            ),
        ),
    )
    fixture.theorem(
        "CharEscapeAndConversions",
        (),
        _binary("==", char_conj, _boolean(True)),
        _assert(_binary("==", char_conj, _boolean(True))),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Inductive holdfast_char" in emitted, "elaborated Gallina omitted holdfast_char")

    bad_surrogate = _Fixture("BadSurrogateChar")
    bad_surrogate.constant("Bad", _type("char"), _char_lit(r"'\u{D800}'"))
    _refuses(bad_surrogate, "syntax", "surrogate")

    non_exhaustive_char = _Fixture("NonExhaustiveChar")
    non_exhaustive_char.definition(
        "Bad",
        _NAT,
        (("c", _type("char")),),
        _match_expr(_variable("c"), ((_pat_char("'a'"), _natural(1)),)),
    )
    _refuses(non_exhaustive_char, "type", "non-exhaustive")


def _structural_equality_and_seq_contains() -> None:
    fixture = _Fixture("StructuralEquality")
    fixture.record("Point", (("X", _type("u32")), ("Y", _type("u32"))))
    fixture.union("Tag", (("Empty", ()), ("Val", (("Code", _type("u32")),))))
    eq_conj = _binary(
        "&&",
        _binary("==", _unit(), _unit()),
        _binary(
            "&&",
            _binary(
                "==",
                _tuple(_int_lit("1", "u32"), _boolean(True)),
                _tuple(_int_lit("1", "u32"), _boolean(True)),
            ),
            _binary(
                "&&",
                _binary("!=", _string_literal('"ok"'), _string_literal('"no"')),
                _binary(
                    "&&",
                    _binary(
                        "==",
                        _call("Point", _int_lit("3", "u32"), _int_lit("4", "u32")),
                        _call("Point", _int_lit("3", "u32"), _int_lit("4", "u32")),
                    ),
                    _binary(
                        "&&",
                        _binary(
                            "!=",
                            _variable("Empty"),
                            _call("Val", _int_lit("7", "u32")),
                        ),
                        _call(
                            _member(
                                _call(
                                    _member(_variable("Seq"), "Singleton"),
                                    _call("Point", _int_lit("1", "u32"), _int_lit("2", "u32")),
                                ),
                                "Contains",
                            ),
                            _call("Point", _int_lit("1", "u32"), _int_lit("2", "u32")),
                        ),
                    ),
                ),
            ),
        ),
    )
    fixture.theorem(
        "StructuralEqChecks",
        (),
        _binary("==", eq_conj, _boolean(True)),
        _assert(_binary("==", eq_conj, _boolean(True))),
    )
    source, response = fixture.response()
    elaborate(source, response)

    dep_rec_eq = _Fixture("DepRecEq")
    dep_rec_eq.record("Dep", (("N", _NAT), ("Items", _type("Vec", _NAT, _variable("N")))))
    dep_rec_eq.definition(
        "BadEq",
        _BOOL,
        (("a", _type("Dep")), ("b", _type("Dep"))),
        _binary("==", _variable("a"), _variable("b")),
    )
    _refuses(dep_rec_eq, "unsupported", "dependent record")


def _postfix_indexing_and_indexed_assignment() -> None:
    fixture = _Fixture("Indexing")
    fixture.function(
        "ReadAndMutateAll",
        _type("u32"),
        (("buf", _modified("ref", _type("Span", _type("byte")))),),
        _block_stmts(
            _assign_stmt(_index_expr(_variable("buf"), _int_lit("0", "usize")), "=", _int_lit("10", "byte")),
            _assign_stmt(_index_expr(_variable("buf"), _int_lit("0", "usize")), "+=", _int_lit("5", "byte")),
            _var_stmt("seq", _call(_member(_variable("Seq"), "Singleton"), _int_lit("20", "u32"))),
            _assign_stmt(_index_expr(_variable("seq"), _natural(0)), "+=", _int_lit("7", "u32")),
            _var_stmt(
                "vec",
                _call(
                    "VCons",
                    _int_lit("3", "u32"),
                    _call("VNil", generics=(_type("u32"),)),
                ),
            ),
            _assign_stmt(_index_expr(_variable("vec"), _natural(0)), "=", _int_lit("9", "u32")),
            _var_stmt(
                "slots",
                _call(_member(_variable("Slots"), "AllocVacant"), generics=(_type("u32"), _natural(2))),
            ),
            _assign_stmt(_index_expr(_variable("slots"), _int_lit("0", "usize")), "=", _int_lit("4", "u32")),
            _return_stmt(
                _binary(
                    "+",
                    _call(_member(_variable("u32"), "From"), _index_expr(_variable("buf"), _int_lit("0", "usize"))),
                    _binary(
                        "+",
                        _index_expr(_variable("seq"), _natural(0)),
                        _binary(
                            "+",
                            _index_expr(_variable("vec"), _natural(0)),
                            _index_expr(_variable("slots"), _int_lit("0", "usize")),
                        ),
                    ),
                )
            ),
        ),
        block=True,
        contracts=(
            _contract("requires", _member(_variable("buf"), "CanRead")),
            _contract("requires", _member(_variable("buf"), "CanWrite")),
            _contract("requires", _binary("==", _member(_variable("buf"), "Length"), _int_lit("2", "usize"))),
            _contract("ensures", _binary("==", _variable("result"), _int_lit("55", "u32"))),
        ),
    )
    source, response = fixture.response()
    elaborate(source, response)

    oob_span = _Fixture("OobSpanIndex")
    oob_span.definition(
        "Bad",
        _type("byte"),
        (("s", _type("Span", _type("byte"))),),
        _index_expr(_variable("s"), _int_lit("0", "usize")),
        contracts=(_contract("requires", _member(_variable("s"), "CanRead")),),
    )
    _refuses(oob_span, "type", "Span.Length bounds")

    oob_vec_write = _Fixture("OobVecWrite")
    oob_vec_write.function(
        "Bad",
        _type("Vec", _type("u32"), _natural(1)),
        (("v", _type("Vec", _type("u32"), _natural(1))),),
        _block_stmts(
            _var_stmt("m", _variable("v")),
            _assign_stmt(_index_expr(_variable("m"), _natural(2)), "=", _int_lit("1", "u32")),
            _return_stmt(_variable("m")),
        ),
        block=True,
    )
    _refuses(oob_vec_write, "type", "in bounds")


def _nested_assignment_permissions() -> None:
    singleton = _member(_variable("Seq"), "Singleton")
    grid = _call(singleton, _call(singleton, _call("Cell", _int_lit("3", "u32"))))
    item = _index_expr(_index_expr(_variable("grid"), _natural(0)), _natural(0))
    field = _member(item, "X")
    value = _int_lit("4", "u32")
    for target, rhs, refusal in (
        (item, _call("Cell", value), "immutable binding 'grid'"),
        (field, value, "immutable record 'grid'"),
    ):
        for declare in (_var_stmt, _let_stmt):
            fixture = _Fixture("Assignment")
            fixture.record("Cell", (("X", _type("u32")),))
            fixture.function(
                "Write", _type("u32"), (),
                _block_stmts(declare("grid", grid), _assign_stmt(target, "=", rhs), _return_stmt(field)),
                block=True, contracts=(_contract("ensures", _binary("==", _variable("result"), value)),),
            )
            if declare is _var_stmt:
                elaborate(*fixture.response())
            else:
                _refuses(fixture, "type", refusal)


def _bounded_while_loops_and_decreases_contracts() -> None:
    fixture = _Fixture("BoundedWhile")
    fixture.function(
        "CountWhile",
        _type("usize"),
        (),
        _block_stmts(
            _var_stmt("i", _int_lit("0", "usize")),
            _var_stmt("acc", _int_lit("0", "usize")),
            _while_stmt(
                _binary("<", _variable("i"), _int_lit("4", "usize")),
                (
                    _assign_stmt(_variable("i"), "+=", _int_lit("1", "usize")),
                    _if_stmt(
                        _binary("==", _variable("i"), _int_lit("2", "usize")),
                        _block_stmts(_continue_stmt()),
                    ),
                    _assign_stmt(_variable("acc"), "+=", _int_lit("1", "usize")),
                ),
                contracts=(
                    _contract("invariant", _binary("<=", _variable("i"), _int_lit("4", "usize"))),
                    _contract("decreases", _binary("-", _int_lit("4", "usize"), _variable("i"))),
                ),
            ),
            _return_stmt(_variable("acc")),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit("3", "usize"))),),
    )
    fixture.function(
        "SymbolicWhileInvariant",
        _type("usize"),
        (("n", _type("usize")),),
        _block_stmts(
            _var_stmt("i", _int_lit("0", "usize")),
            _while_stmt(
                _binary("<", _variable("i"), _variable("n")),
                (_assign_stmt(_variable("i"), "+=", _int_lit("1", "usize")),),
                contracts=(
                    _contract("invariant", _binary("<=", _variable("i"), _variable("n"))),
                    _contract("decreases", _binary("-", _variable("n"), _variable("i"))),
                ),
            ),
            _return_stmt(_variable("i")),
        ),
        block=True,
        contracts=(
            _contract("requires", _binary("<=", _variable("n"), _int_lit("10", "usize"))),
            _contract("ensures", _binary("==", _variable("result"), _variable("n"))),
        ),
    )
    source, response = fixture.response()
    elaborate(source, response)

    non_decreasing = _Fixture("WhileNonDecreasing")
    non_decreasing.function(
        "Bad",
        _type("usize"),
        (),
        _block_stmts(
            _var_stmt("i", _int_lit("0", "usize")),
            _while_stmt(
                _binary("<", _variable("i"), _int_lit("2", "usize")),
                (_assign_stmt(_variable("i"), "+=", _int_lit("1", "usize")),),
                contracts=(_contract("decreases", _variable("i")),),
            ),
            _return_stmt(_variable("i")),
        ),
        block=True,
    )
    _refuses(non_decreasing, "type", "strictly decrease")


def _proof_blocks_requires_and_multi_ensures() -> None:
    fixture = _Fixture("ProofAndMultiEnsures")
    fixture.definition(
        "Double",
        _NAT,
        (("x", _NAT),),
        _binary("+", _variable("x"), _variable("x")),
        contracts=(_contract("requires", _binary("<=", _variable("x"), _natural(100))),),
    )
    fixture.theorem(
        "ChainProofAndMultiEnsures",
        (("a", _NAT), ("b", _NAT), ("c", _NAT)),
        _binary("==", _variable("a"), _variable("c")),
        _block_stmts(
            _assert(_binary("==", _variable("a"), _variable("b"))),
            _assert(_binary("==", _variable("b"), _variable("c"))),
            _assert(_binary("==", _variable("c"), _variable("a"))),
        ),
        contracts=(
            _contract("requires", _binary("==", _variable("a"), _variable("b"))),
            _contract("requires", _binary("==", _variable("b"), _variable("c"))),
            _contract("ensures", _binary("==", _variable("c"), _variable("a"))),
        ),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("_ensures_1" in emitted, "multiple ensures clauses on theorem did not emit _ensures_1")


def _record_member_methods_and_contracts() -> None:
    fixture = _Fixture("RecordMethods")
    _record_with_members(
        fixture,
        "BoundedCounter",
        (("Value", _type("u32")), ("Limit", _type("u32"))),
        (
            _record_def_member(
                "Remaining",
                _type("u32"),
                (),
                _binary("-", _variable("Limit"), _variable("Value")),
            ),
            _record_fn_member(
                "Add",
                _type("BoundedCounter"),
                (("delta", _type("u32")),),
                _with_expr(_variable("this"), (("Value", _binary("+", _variable("Value"), _variable("delta"))),)),
                contracts=(
                    _contract("requires", _binary("<=", _variable("delta"), _call(_member(_variable("this"), "Remaining")))),
                    _contract(
                        "ensures",
                        _binary(
                            "==",
                            _member(_variable("result"), "Value"),
                            _binary("+", _variable("Value"), _variable("delta")),
                        ),
                    ),
                ),
            ),
        ),
        contracts=(_contract("invariant", _binary("<=", _variable("Value"), _variable("Limit"))),),
    )
    fixture.definition(
        "UseCounter",
        _type("u32"),
        (),
        _call(
            _member(
                _call(
                    _member(_call("BoundedCounter", _int_lit("3", "u32"), _int_lit("10", "u32")), "Add"),
                    _int_lit("4", "u32"),
                ),
                "Remaining",
            )
        ),
    )
    fixture.theorem(
        "UseCounterCheck",
        (),
        _binary("==", _call("UseCounter"), _int_lit("3", "u32")),
        _assert(_binary("==", _call("UseCounter"), _int_lit("3", "u32"))),
    )
    source, response = fixture.response()
    elaborate(source, response)

    violate_method_pre = _Fixture("ViolateRecordMethodPre")
    _record_with_members(
        violate_method_pre,
        "Counter",
        (("Value", _type("u32")),),
        (
            _record_def_member(
                "Dec",
                _type("u32"),
                (("step", _type("u32")),),
                _binary("-", _variable("Value"), _variable("step")),
                contracts=(_contract("requires", _binary("<=", _variable("step"), _variable("Value"))),),
            ),
        ),
    )
    violate_method_pre.definition(
        "BadCall",
        _type("u32"),
        (),
        _call(_member(_call("Counter", _int_lit("2", "u32")), "Dec"), _int_lit("5", "u32")),
    )
    _refuses(violate_method_pre, "type", "precondition")


def _out_arg(value: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        op = fixture.name("out")
        fixture.write(" ")
        inner = value(fixture)
        return fixture.node("unary", start, operator=op, value=inner)

    return form


def _out_var(name: str, *, immutable: bool = False) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("out let " if immutable else "out var ")
        node = fixture.node("out_variable", start, name=fixture.name(name))
        if immutable:
            node["immutable"] = True
        return node

    return form


def _import_decl(fixture: _Fixture, module_path: str, *, alias: str | None = None,
                 items: tuple[tuple[str, str | None], ...] = ()) -> None:
    fixture.write("\n")
    start = fixture.offset
    fixture.write("import ")
    name_node = fixture.name(module_path)
    fields: Node = {"name": name_node}
    if items:
        fixture.write(" {")
        nodes = []
        for index, (exported, local) in enumerate(items):
            if index:
                fixture.write(", ")
            item_start = fixture.offset
            spelling = fixture.name(exported)
            renamed = None
            if local is not None:
                fixture.write(" as ")
                renamed = fixture.name(local)
            nodes.append(fixture.node("import_item", item_start, name=spelling, alias=renamed))
        fixture.write("}")
        fields["items"] = nodes
    if alias is not None:
        fixture.write(" as ")
        fields["alias"] = fixture.name(alias)
    fixture.write(";")
    fixture.declarations.append(fixture.node("import", start, **fields))


def _interface_fn_sig(
    name: str,
    result: Form,
    parameters: tuple[Parameter, ...],
    contracts: tuple[Form, ...] = (),
) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        res_node = result(fixture)
        fixture.write(" ")
        name_node = fixture.name(name)
        param_nodes = fixture.parameters(parameters)
        contract_nodes: list[Node] = []
        for c in contracts:
            fixture.write(" ")
            contract_nodes.append(c(fixture))
        fixture.write(";")
        return fixture.node(
            "function",
            start,
            name=name_node,
            result=res_node,
            generics=[],
            parameters=param_nodes,
            contracts=contract_nodes,
            body=None,
            cancel=None,
            modifiers=[],
        )

    return form


def _interface_law_sig(
    name: str,
    parameters: tuple[Parameter, ...],
    proposition: Form,
    contracts: tuple[Form, ...] = (),
) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("lemma ")
        name_node = fixture.name(name)
        param_nodes = fixture.parameters(parameters)
        contract_nodes: list[Node] = []
        for c in contracts:
            fixture.write(" ")
            contract_nodes.append(c(fixture))
        fixture.write(" ")
        contract_nodes.append(_contract("ensures", proposition)(fixture))
        fixture.write(";")
        return fixture.node(
            "lemma",
            start,
            name=name_node,
            generics=[],
            parameters=param_nodes,
            contracts=contract_nodes,
            body=None,
            modifiers=[],
        )

    return form


def _interface_decl(
    fixture: _Fixture,
    name: str,
    generics: tuple[Generic, ...],
    members: tuple[Form, ...],
    contracts: tuple[Form, ...] = (),
) -> None:
    fixture.write("\n")
    start = fixture.offset
    fixture.write("public interface ")
    name_node = fixture.name(name)
    gen_nodes = fixture.generics(generics)
    contract_nodes: list[Node] = []
    for c in contracts:
        fixture.write(" ")
        contract_nodes.append(c(fixture))
    fixture.write(" {")
    member_nodes: list[Node] = []
    for m in members:
        fixture.write(" ")
        member_nodes.append(m(fixture))
    fixture.write(" }")
    fixture.declarations.append(
        fixture.node(
            "interface",
            start,
            name=name_node,
            generics=gen_nodes,
            contracts=contract_nodes,
            declarations=member_nodes,
            modifiers=["public"],
        )
    )


def _impl_law_member(
    name: str,
    parameters: tuple[Parameter, ...],
    proposition: Form,
    proof: Form,
    contracts: tuple[Form, ...] = (),
) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("lemma ")
        name_node = fixture.name(name)
        param_nodes = fixture.parameters(parameters)
        contract_nodes: list[Node] = []
        for c in contracts:
            fixture.write(" ")
            contract_nodes.append(c(fixture))
        fixture.write(" ")
        contract_nodes.append(_contract("ensures", proposition)(fixture))
        fixture.write(" proof ")
        body_node = _block_stmts(proof)(fixture)
        return fixture.node(
            "lemma",
            start,
            name=name_node,
            generics=[],
            parameters=param_nodes,
            contracts=contract_nodes,
            body=body_node,
            modifiers=[],
        )

    return form


def _impl_decl(
    fixture: _Fixture,
    target_type: Form,
    interface_type: Form,
    members: tuple[Form, ...],
    generics: tuple[Generic, ...] = (),
    contracts: tuple[Form, ...] = (),
) -> None:
    fixture.write("\n")
    start = fixture.offset
    fixture.write("public impl")
    gen_nodes = fixture.generics(generics)
    fixture.write(" ")
    target_node = target_type(fixture)
    fixture.write(" : ")
    iface_node = interface_type(fixture)
    contract_nodes: list[Node] = []
    for c in contracts:
        fixture.write(" ")
        contract_nodes.append(c(fixture))
    fixture.write(" {")
    member_nodes: list[Node] = []
    for m in members:
        fixture.write(" ")
        member_nodes.append(m(fixture))
    fixture.write(" }")
    fixture.declarations.append(
        fixture.node(
            "impl",
            start,
            generics=gen_nodes,
            target=target_node,
            interface=iface_node,
            contracts=contract_nodes,
            declarations=member_nodes,
            modifiers=["public"],
        )
    )


def _out_loan_parameters_and_initialization_tracking() -> None:
    fixture = _Fixture("OutLoanParameters")
    fixture.function(
        "InitPair",
        _type("Unit"),
        (("x", _NAT), ("first", _modified("out", _NAT)), ("second", _modified("out", _NAT))),
        _block_stmts(
            _assign_stmt(_variable("first"), "=", _binary("+", _variable("x"), _natural(1))),
            _assign_stmt(_variable("second"), "=", _binary("+", _variable("first"), _natural(1))),
            _return_stmt(),
        ),
        block=True,
        contracts=(
            _contract("ensures", _binary("==", _variable("first"), _binary("+", _variable("x"), _natural(1)))),
            _contract("ensures", _binary("==", _variable("second"), _binary("+", _variable("x"), _natural(2)))),
        ),
    )
    fixture.function(
        "InitFromBranch",
        _type("Unit"),
        (("flag", _BOOL), ("x", _NAT), ("dst", _modified("out", _NAT))),
        _block_stmts(
            _if_stmt(
                _variable("flag"),
                _block_stmts(_assign_stmt(_variable("dst"), "=", _binary("+", _variable("x"), _natural(1)))),
                _block_stmts(_assign_stmt(_variable("dst"), "=", _binary("+", _variable("x"), _natural(2)))),
            ),
            _return_stmt(),
        ),
        block=True,
        contracts=(_contract("ensures", _binary(">", _variable("dst"), _variable("x"))),),
    )
    fixture.function(
        "DelegateOut",
        _type("Unit"),
        (("x", _NAT), ("a", _modified("out", _NAT)), ("b", _modified("out", _NAT))),
        _block_stmts(
            _expr_stmt(_call("InitPair", _variable("x"), _out_arg(_variable("a")), _out_arg(_variable("b")))),
            _return_stmt(),
        ),
        block=True,
        contracts=(
            _contract("ensures", _binary("==", _variable("a"), _binary("+", _variable("x"), _natural(1)))),
            _contract("ensures", _binary("==", _variable("b"), _binary("+", _variable("x"), _natural(2)))),
        ),
    )
    fixture.function(
        "UseOutCaller",
        _NAT,
        (),
        _block_stmts(
            _var_stmt("a", _natural(0)),
            _var_stmt("b", _natural(0)),
            _expr_stmt(_call("DelegateOut", _natural(10), _out_arg(_variable("a")), _out_arg(_variable("b")))),
            _return_stmt(_binary("+", _variable("a"), _variable("b"))),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _natural(23))),),
    )
    fixture.function(
        "UseInlineOut",
        _NAT,
        (),
        _block_stmts(
            _expr_stmt(_call("DelegateOut", _natural(10), _out_var("a"), _out_var("b", immutable=True), labels=(None, "a", "b"))),
            _assign_stmt(_variable("a"), "+=", _natural(1)),
            _return_stmt(_binary("+", _variable("a"), _variable("b"))),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _natural(24))),),
    )
    source, response = fixture.response()
    elaborate(source, response)

    for statements, category, diagnostic in (
        ((_expr_stmt(_call("Init", _out_var("x"), _out_var("x"))),), "name", "already bound"),
        ((_expr_stmt(_call("Init", _out_var("x", immutable=True), _out_var("y"))),
          _assign_stmt(_variable("x"), "=", _natural(3))), "type", "immutable"),
        ((_var_stmt("x", _natural(0)), _expr_stmt(_call("Init", _out_var("x"), _out_var("y")))), "name", "already bound"),
        ((_expr_stmt(_call("Input", _out_var("x"), _variable("x"))),), "name", "unknown or forward name 'x'"),
        ((_expr_stmt(_call("Input", _out_var("x"), _out_var("y"))),), "type", "requires an 'out' parameter"),
        ((_expr_stmt(_call("Produce", _out_var("x"))),), "type", "must return Unit"),
        ((_return_stmt(_call("Init", _out_var("x"), _out_var("y"))),), "type", "standalone call statement"),
    ):
        refused = _Fixture("RefusedInlineOut")
        refused.function(
            "Init", _type("Unit"), (("a", _modified("out", _NAT)), ("b", _modified("out", _NAT))),
            _block_stmts(_assign_stmt(_variable("a"), "=", _natural(1)), _assign_stmt(_variable("b"), "=", _natural(2))),
            block=True,
        )
        refused.function(
            "Input", _type("Unit"), (("output", _modified("out", _NAT)), ("value", _NAT)),
            _block_stmts(_assign_stmt(_variable("output"), "=", _variable("value"))), block=True,
        )
        refused.function(
            "Produce", _NAT, (("output", _modified("out", _NAT)),),
            _block_stmts(_assign_stmt(_variable("output"), "=", _natural(1)), _return_stmt(_natural(2))), block=True,
        )
        refused.function("Caller", _type("Unit"), (), _block_stmts(*statements), block=True)
        _refuses(refused, category, diagnostic)

    uninit_return = _Fixture("UninitOutReturn")
    uninit_return.function(
        "Bad",
        _type("Unit"),
        (("dst", _modified("out", _NAT)),),
        _block_stmts(_return_stmt()),
        block=True,
    )
    _refuses(uninit_return, "type", "before 'out' parameter 'dst' is initialized")

    for initialized in (True, False):
        propagation = _Fixture("PropagationOutDebt")
        result = _type("Result", _NAT, _type("Unit"))
        writes = (_assign_stmt(_variable("first"), "=", _natural(0)),
                  _assign_stmt(_variable("second"), "=", _natural(0)))
        unwrap = _let_stmt("value", _propagate(_variable("source")))
        path = (*writes, unwrap) if initialized else (unwrap, *writes)
        propagation.function("Construct", result,
                             (("source", result), ("first", _modified("out", _NAT)), ("second", _modified("out", _NAT))),
                             _block_stmts(*path, _return_stmt(_call("Ok", _variable("value"), generics=(_NAT, _type("Unit"))))),
                             block=True)
        if initialized:
            elaborate(*propagation.response())
        else:
            error = _refuses(propagation, "type", "'out' parameters 'first', 'second' are initialized")
            ensure("return the completed value in the success case" in error.message,
                   "fallible construction lost its success-case repair")
            line = propagation.text.splitlines()[error.line - 1]
            ensure(line[error.column - 1:].startswith("source?"), "out debt was not reported at the propagation site")

    uninit_branch = _Fixture("UninitOutBranch")
    uninit_branch.function(
        "Bad",
        _type("Unit"),
        (("flag", _BOOL), ("dst", _modified("out", _NAT))),
        _block_stmts(
            _if_stmt(
                _variable("flag"),
                _block_stmts(_assign_stmt(_variable("dst"), "=", _natural(1))),
            ),
            _return_stmt(),
        ),
        block=True,
    )
    _refuses(uninit_branch, "type", "before 'out' parameter 'dst' is initialized")

    read_uninit = _Fixture("ReadUninitOut")
    read_uninit.function(
        "Bad",
        _NAT,
        (("dst", _modified("out", _NAT)),),
        _block_stmts(_return_stmt(_variable("dst"))),
        block=True,
    )
    _refuses(read_uninit, "type", "cannot read uninitialized 'out' parameter 'dst'")

    compound_uninit = _Fixture("CompoundUninitOut")
    compound_uninit.function(
        "Bad",
        _type("Unit"),
        (("dst", _modified("out", _NAT)),),
        _block_stmts(
            _assign_stmt(_variable("dst"), "+=", _natural(1)),
            _return_stmt(),
        ),
        block=True,
    )
    _refuses(compound_uninit, "type", "uninitialized 'out' parameter 'dst'")

    partial_uninit = _Fixture("PartialUninitOut")
    partial_uninit.record("PairRec", (("X", _NAT), ("Y", _NAT)))
    partial_uninit.function(
        "Bad",
        _type("Unit"),
        (("dst", _modified("out", _type("PairRec"))),),
        _block_stmts(
            _assign_stmt(_member(_variable("dst"), "X"), "=", _natural(1)),
            _return_stmt(),
        ),
        block=True,
    )
    _refuses(partial_uninit, "type", "uninitialized 'out' parameter 'dst'")

    old_on_out = _Fixture("OldOnOut")
    old_on_out.function(
        "Bad",
        _type("Unit"),
        (("dst", _modified("out", _NAT)),),
        _block_stmts(
            _assign_stmt(_variable("dst"), "=", _natural(1)),
            _return_stmt(),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("dst"), _call("old", _variable("dst")))),),
    )
    _refuses(old_on_out, "type", "write-only 'out' parameter 'dst'")

    missing_out_mod = _Fixture("MissingOutMod")
    missing_out_mod.function(
        "Init",
        _type("Unit"),
        (("dst", _modified("out", _NAT)),),
        _block_stmts(_assign_stmt(_variable("dst"), "=", _natural(1)), _return_stmt()),
        block=True,
    )
    missing_out_mod.function(
        "Caller",
        _type("Unit"),
        (),
        _block_stmts(
            _var_stmt("x", _natural(0)),
            _expr_stmt(_call("Init", _variable("x"))),
            _return_stmt(),
        ),
        block=True,
    )
    _refuses(missing_out_mod, "type", "an 'out' parameter requires an 'out' call-site argument modifier")

    overlap_out = _Fixture("OverlapOut")
    overlap_out.function(
        "InitTwo",
        _type("Unit"),
        (("a", _modified("out", _NAT)), ("b", _modified("out", _NAT))),
        _block_stmts(
            _assign_stmt(_variable("a"), "=", _natural(1)),
            _assign_stmt(_variable("b"), "=", _natural(2)),
            _return_stmt(),
        ),
        block=True,
    )
    overlap_out.function(
        "Caller",
        _type("Unit"),
        (),
        _block_stmts(
            _var_stmt("x", _natural(0)),
            _expr_stmt(_call("InitTwo", _out_arg(_variable("x")), _out_arg(_variable("x")))),
            _return_stmt(),
        ),
        block=True,
    )
    _refuses(overlap_out, "type", "overlapping loan for 'x'")


def _interfaces_nonoverlapping_impls_and_where_constraints() -> None:
    fixture = _Fixture("InterfacesAndImpls")
    step_t = _call(_member(_variable("This"), "Step"), _in_arg(_variable("x")))
    step_nat = _call(_member(_variable("Nat"), "Step"), _in_arg(_variable("x")))
    _interface_decl(
        fixture,
        "ISteppable",
        (),
        (
            _interface_fn_sig(
                "Step",
                _type("This"),
                (("x", _modified("in", _type("This"))),),
            ),
            _interface_law_sig(
                "StepDeterministic",
                (("x", _type("This")),),
                _binary("==", step_t, step_t),
            ),
        ),
    )
    _impl_decl(
        fixture,
        _NAT,
        _type("ISteppable"),
        (
            _record_def_member(
                "Step",
                _NAT,
                (("x", _modified("in", _NAT)),),
                _binary("+", _variable("x"), _natural(1)),
            ),
            _impl_law_member(
                "StepDeterministic",
                (("x", _NAT),),
                _binary("==", step_nat, step_nat),
                _assert(_binary("==", step_nat, step_nat)),
            ),
        ),
    )
    fixture.function(
        "StepTwice",
        _type("T"),
        (("x", _type("T")),),
        _block_stmts(
            _let_stmt("first", _call(_member(_variable("x"), "Step"))),
            _return_stmt(_call(_member(_variable("T"), "Step"), _in_arg(_variable("first")))),
        ),
        block=True,
        generics=(("type", "T", None),),
        contracts=(_type_constraint("T", _type("ISteppable")),),
    )
    fixture.theorem(
        "StepTwiceNatCheck",
        (),
        _binary("==", _call("StepTwice", _natural(5)), _natural(7)),
        _assert(_binary("==", _call("StepTwice", _natural(5)), _natural(7))),
    )
    source, response = fixture.response()
    elaborate(source, response)

    blanket = _Fixture("BlanketImplRefused")
    _interface_decl(
        blanket,
        "IIdentity",
        (),
        (_interface_fn_sig("Id", _type("This"), (("x", _type("This")),)),),
    )
    _impl_decl(
        blanket,
        _type("T"),
        _type("IIdentity"),
        (_record_def_member("Id", _type("T"), (("x", _type("T")),), _variable("x")),),
        generics=(("type", "T", None),),
    )
    _refuses(blanket, "type", "blanket impl")

    overlap = _Fixture("OverlapImplRefused")
    _interface_decl(
        overlap,
        "IIdentity",
        (),
        (_interface_fn_sig("Id", _type("This"), (("x", _type("This")),)),),
    )
    _impl_decl(
        overlap,
        _NAT,
        _type("IIdentity"),
        (_record_def_member("Id", _NAT, (("x", _NAT),), _variable("x")),),
    )
    _impl_decl(
        overlap,
        _NAT,
        _type("IIdentity"),
        (_record_def_member("Id", _NAT, (("x", _NAT),), _variable("x")),),
    )
    _refuses(overlap, "type", "overlapping or duplicate impl")

    missing_law = _Fixture("MissingImplLaw")
    act_t = _call(_member(_variable("This"), "Act"), _variable("x"))
    _interface_decl(
        missing_law,
        "ILawful",
        (),
        (
            _interface_fn_sig("Act", _type("This"), (("x", _type("This")),)),
            _interface_law_sig(
                "SelfEq",
                (("x", _type("This")),),
                _binary("==", act_t, act_t),
            ),
        ),
    )
    _impl_decl(
        missing_law,
        _NAT,
        _type("ILawful"),
        (_record_def_member("Act", _NAT, (("x", _NAT),), _variable("x")),),
    )
    _refuses(missing_law, "type", "is missing required law 'SelfEq'")

    unsatisfied = _Fixture("UnsatisfiedConstraint")
    _interface_decl(
        unsatisfied,
        "ISteppable",
        (),
        (_interface_fn_sig("Step", _type("This"), (("x", _type("This")),)),),
    )
    unsatisfied.definition(
        "UseStep",
        _type("T"),
        (("x", _type("T")),),
        _call(_member(_variable("T"), "Step"), _variable("x")),
        generics=(("type", "T", None),),
        contracts=(_type_constraint("T", _type("ISteppable")),),
    )
    unsatisfied.definition(
        "BadCall",
        _BOOL,
        (),
        _call("UseStep", _boolean(True)),
    )
    _refuses(unsatisfied, "type", "no implementation of interface 'ISteppable'")


def _dispatch_fixture(order: tuple[str, ...], *, disjoint: bool = False, arities: bool = False) -> _Fixture:
    fixture = _Fixture("InterfaceDispatch")
    for name in order:
        is_bool = disjoint and name == "ISecond"
        value_type = _BOOL if is_bool else _NAT
        parameters = (("x", _type("This")),)
        impl_parameters = (("x", value_type),)
        if arities and name == "ISecond":
            parameters += (("y", _type("This")),)
            impl_parameters += (("y", value_type),)
        _interface_decl(
            fixture, name, (),
            (_interface_fn_sig("Step", _type("This"), parameters),),
        )
        body = _variable("x") if is_bool else _binary("+", _variable("x"), _natural(1 if name == "IFirst" else 2))
        _impl_decl(
            fixture, value_type, _type(name),
            (_record_def_member("Step", value_type, impl_parameters, body),),
        )
    return fixture


def _interface_dispatch_ambiguity() -> None:
    for order in (("IFirst", "ISecond"), ("ISecond", "IFirst")):
        for receiver in (False, True):
            fixture = _dispatch_fixture(order)
            called = (_call(_member(_variable("x"), "Step")) if receiver
                      else _call(_member(_variable("Nat"), "Step"), _variable("x")))
            fixture.definition("Wrong", _NAT, (("x", _NAT),), called)
            with patch.object(language._Elaborator, "_elaborate_interface_method_call",
                              side_effect=AssertionError("tried a candidate before resolving its interface")):
                _refuses(fixture, "type", "ambiguous interface method")


def _interface_dispatch_qualification_and_arities() -> None:
    for order in (("IFirst", "ISecond"), ("ISecond", "IFirst")):
        fixture = _dispatch_fixture(order, disjoint=True)
        fixture.definition("Number", _NAT, (), _call(_member(_variable("Nat"), "Step"), _natural(5)))
        fixture.definition("Flag", _BOOL, (), _call(_member(_variable("bool"), "Step"), _boolean(True)))
        fixture.theorem("NumberValue", (), _binary("==", _call("Number"), _natural(6)),
                        _assert(_binary("==", _call("Number"), _natural(6))))
        fixture.theorem("FlagValue", (), _binary("==", _call("Flag"), _boolean(True)),
                        _assert(_binary("==", _call("Flag"), _boolean(True))))
        elaborate(*fixture.response())

        fixture = _dispatch_fixture(order)
        for name in ("IFirst", "ISecond"):
            fixture.definition("Use" + name, _type("T"), (("x", _type("T")),),
                               _call(_member(_variable("T"), "Step"), _variable("x")),
                               generics=(("type", "T", None),),
                               contracts=(_type_constraint("T", _type(name)),))
        for name, expected in (("UseIFirst", 6), ("UseISecond", 7)):
            equality = _binary("==", _call(name, _natural(5)), _natural(expected))
            fixture.theorem(name + "Value", (), equality, _assert(equality))
        elaborate(*fixture.response())

        fixture = _dispatch_fixture(order, arities=True)
        step_nat = _member(_variable("Nat"), "Step")
        fixture.definition("Unary", _NAT, (("x", _NAT),), _call(step_nat, _variable("x")))
        fixture.definition("Binary", _NAT, (("x", _NAT),), _call(step_nat, _variable("x"), _natural(0)))
        fixture.definition("Receiver", _NAT, (("x", _NAT),), _call(_member(_variable("x"), "Step")))
        fixture.definition("ReceiverBinary", _NAT, (("x", _NAT),),
                           _call(_member(_variable("x"), "Step"), _natural(0)))
        for name, expected in (("Unary", 6), ("Binary", 7), ("Receiver", 6), ("ReceiverBinary", 7)):
            equality = _binary("==", _call(name, _natural(5)), _natural(expected))
            fixture.theorem(name + "Value", (), equality, _assert(equality))
        elaborate(*fixture.response())

        fixture = _Fixture("NullaryInterfaceDispatch")
        for name in order:
            parameters = () if name == "IFirst" else (("x", _type("This")),)
            impl_parameters = () if name == "IFirst" else (("x", _NAT),)
            _interface_decl(fixture, name, (),
                            (_interface_fn_sig("Step", _type("This"), parameters),))
            _impl_decl(fixture, _NAT, _type(name),
                       (_record_def_member("Step", _NAT, impl_parameters, _natural(1 if name == "IFirst" else 2)),))
        fixture.definition("Nullary", _NAT, (), _call(step_nat))
        fixture.definition("Unary", _NAT, (), _call(step_nat, _natural(5)))
        for name, expected in (("Nullary", 1), ("Unary", 2)):
            equality = _binary("==", _call(name), _natural(expected))
            fixture.theorem(name + "Value", (), equality, _assert(equality))
        elaborate(*fixture.response())


def _interface_legacy_calls_and_wrong_bounds() -> None:
    for callee in (
        "Step",
        _member(_variable("IFirst"), "Step"),
        _member(_variable("IFirst", _NAT), "Step"),
    ):
        fixture = _dispatch_fixture(("IFirst",))
        fixture.definition("Wrong", _NAT, (), _call(callee, _natural(0)))
        _refuses(fixture, "name")

    fixture = _dispatch_fixture(("IFirst",))
    fixture.definition("WrongBound", _type("T"), (("x", _type("T")),), _variable("x"),
                       generics=(("type", "T", None), ("type", "U", None)),
                       contracts=(_type_constraint("T", _type("IFirst", _type("U"))),))
    _refuses(fixture, "type")

    fixture = _dispatch_fixture(("IFirst",))
    fixture.definition("ValueIsNotATypeParameter", _NAT, (("x", _NAT),), _variable("x"),
                       contracts=(_type_constraint("x", _type("IFirst")),))
    _refuses(fixture, "type")


def _interface_copy_of_unconstrained_receiver() -> None:
    for receiver in (False, True):
        fixture = _dispatch_fixture(("IFirst",))
        called = (_call(_member(_variable("x"), "Step")) if receiver
                  else _call(_member(_variable("T"), "Step"), _variable("x")))
        fixture.function("Wrong", _type("T"), (("x", _type("T")),), called,
                         generics=(("type", "T", None),),
                         contracts=(_type_constraint("T", _type("IFirst")),))
        _refuses(fixture, "type", "copying a value with owned fields requires an explicit whole-value move")


def _imported_interface_aliases() -> None:
    producer = _dispatch_fixture(("IFirst",))
    consumer = _Fixture("InterfaceConsumer")
    _import_decl(consumer, "InterfaceDispatch", items=(("IFirst", "IChosen"),))
    consumer.definition("Qualified", _NAT, (("x", _NAT),), _call(_member(_variable("Nat"), "Step"), _variable("x")))
    consumer.definition("Receiver", _NAT, (("x", _NAT),), _call(_member(_variable("x"), "Step")))
    consumer.definition("ThroughBound", _type("T"), (("x", _type("T")),),
                        _call(_member(_variable("T"), "Step"), _variable("x")),
                        generics=(("type", "T", None),),
                        contracts=(_type_constraint("T", _type("IChosen")),))
    for name in ("Qualified", "Receiver", "ThroughBound"):
        equality = _binary("==", _call(name, _natural(5)), _natural(6))
        consumer.theorem(name + "Value", (), equality, _assert(equality))
    elaborate_package([consumer.response(), producer.response()])


def _check_callable_member(member_name: str) -> None:
    fixture = _Fixture("CallableMember")
    fixture.record("Callbacks", ((member_name, _function_type((("value", _NAT),), _NAT)),))
    fixture.definition("Apply", _NAT, (("holder", _type("Callbacks")),),
                       _call(_member(_variable("holder"), member_name), _natural(5)))
    original = language._Elaborator.expression
    visits: list[Node] = []

    def count_receiver(self: language._Elaborator, node: Node,
                       environment: dict[str, terms._Binding]) -> terms._Binding:
        if node["kind"] == "name" and cast("Node", node["name"])["text"] == "holder":
            visits.append(node)
        return original(self, node, environment)

    with patch.object(language._Elaborator, "expression", count_receiver):
        elaborate(*fixture.response())
    ensure(len(visits) == 1, "callable member elaborated its receiver more than once")
    for failure in (RuntimeError("internal receiver bug"), HoldFastError("limit", 1, 1, "receiver work exhausted"),
                    HoldFastError("protocol", 1, 1, "invalid receiver"),
                    HoldFastError("unsupported", 1, 1, "unsupported receiver")):
        visits.clear()

        def fail_receiver(self: language._Elaborator, node: Node,
                          environment: dict[str, terms._Binding], failure: Exception = failure) -> terms._Binding:
            if node["kind"] == "name" and cast("Node", node["name"])["text"] == "holder" and not visits:
                visits.append(node)
                raise failure
            return original(self, node, environment)

        with patch.object(language._Elaborator, "expression", fail_receiver):
            with raises((RuntimeError, HoldFastError),
                        msg="member dispatch swallowed a receiver failure") as raised:
                elaborate(*fixture.response())
            ensure(raised.exception is failure, "member dispatch replaced the original receiver failure")


def _callable_member_receiver_and_failures() -> None:
    _check_callable_member("Invoke")
    _check_callable_member("Read")


def _module_private_identity() -> None:
    dotted, underscored = _Fixture("A.B"), _Fixture("A_B")
    for fixture in (dotted, underscored):
        fixture.definition("Read", _NAT, (), _natural(0))
    for fixture, module_name in ((dotted, "HoldFast_A_B"), (underscored, "HoldFastEncoded_415f42")):
        result = elaborate(*fixture.response())
        ensure(f"Module {module_name}." in result.gallina and f"End {module_name}." in result.gallina,
               "standalone dotted and underscored module paths collided")
    modules = elaborate_package([dotted.response(), underscored.response()])
    ensure("Module HoldFastPackage_412e42." in modules["A.B"].gallina and
           "Module HoldFastPackage_415f42." in modules["A_B"].gallina, "package module paths collided")
    left, right, consumer = _Fixture("A"), _Fixture("B"), _Fixture("Client")
    for module, expected in ((left, 1), (right, 2)):
        module_name = str(module.module["text"])
        module.definition("Helper", _NAT, (), _natural(expected), visibility="private")
        module.definition("Get" + module_name, _NAT, (), _call("Helper"))
        _import_decl(consumer, module_name)
    for module, expected in ((left, 1), (right, 2)):
        getter = _call(_member(_variable(str(module.module["text"])), "Get" + str(module.module["text"])))
        law = _binary("==", getter, _natural(expected))
        consumer.theorem("Check" + str(module.module["text"]), (), law, _assert(law))
    composed = elaborate_package([consumer.response(), right.response(), left.response()])["Client"].gallina
    private_ids = [line.split()[1] for line in composed.splitlines() if line.startswith("Definition ") and "_Helper :" in line]
    ensure(len(set(private_ids)) == len(private_ids) == 2, "distinct private helpers acquired one emitted identity")

    library, reader = _Fixture("Library"), _Fixture("Reader")
    library.record("Point", (("X", _NAT),), (("Twice", _NAT, _variable("X")),), private_properties=("Twice",))
    _import_decl(reader, "Library")
    reader.definition("Read", _NAT, (("p", _type("Library.Point")),), _member(_variable("p"), "Twice"))
    with raises(HoldFastError, msg="an imported receiver exposed a private record property") as raised:
        elaborate_package([reader.response(), library.response()])
    error = raised.exception
    ensure(error.kind == "name" and "private property" in error.message, "wrong visibility diagnosis")


def _imported_execution_is_opaque() -> None:
    for hidden_value in (3, 4):
        lib, consumer = _Fixture("CapacityLibrary"), _Fixture("Reader")
        lib.definition("Chosen", _NAT, (), _natural(hidden_value), visibility="private")
        lib.function("Capacity", _NAT, (), _call("Chosen"),
                     contracts=(_contract("ensures", _binary(">=", _variable("result"), _natural(1))),))
        _import_decl(consumer, "CapacityLibrary")
        consumer.definition("Read", _NAT, (), _call(_member(_variable("CapacityLibrary"), "Capacity")))
        contract = _binary("==", _binary(">=", _call(_member(_variable("CapacityLibrary"), "Capacity")), _natural(1)), _boolean(True))
        consumer.theorem("PublishedLowerBound", (), contract, _assert(contract))
        modules = elaborate_package([consumer.response(), lib.response()])
        ensure(any(line.startswith("Opaque ") and line.endswith("_Capacity.")
                   for line in modules["Reader"].gallina.splitlines()), "imported executable body remained transparent")
        accidental = _binary("==", _call(_member(_variable("CapacityLibrary"), "Capacity")), _natural(hidden_value))
        consumer.theorem("Guess", (), accidental, _assert(accidental))
        with raises(HoldFastError,
                    msg="client proof depended on the private implementation of an executable") as raised:
            elaborate_package([consumer.response(), lib.response()])
        ensure(raised.exception.kind == "type", "unexpected opaque call diagnosis")


def _constructor_spelling_and_shadowed_patterns() -> None:
    bad = _Fixture("MisspelledConstructor")
    bad.union("State", (("ready", ()),))
    _refuses(bad, "name", "uppercase")
    for possibly_misspelled in (_pat_bind("none"), _pat_group(_pat_bind("none"))):
        last = _Fixture("LastArm")
        last.union("State", (("Ready", ()), ("None", ())))
        last.definition("Read", _NAT, (("s", _type("State")),), _match_expr(_variable("s"), (
            (_pat_ctor("Ready"), _natural(0)), (possibly_misspelled, _natural(1)))))
        _refuses(last, "type", "Use 'None' to match")
    nested = _Fixture("PayloadNames")
    nested.union("State", (("Ready", ()), ("Busy", ())))
    nested.union("Envelope", (("Packed", (("Item", _type("State")),)),))
    nested.definition("Read", _NAT, (("s", _type("Envelope")),), _match_expr(_variable("s"), (
        (_pat_ctor("Packed", _pat_bind("ready")), _natural(1)),)))
    nested.definition("Other", _NAT, (("n", _NAT),), _match_expr(_variable("n"), (
        (_pat_bind("ready"), _variable("ready")),)))
    findings = inspect_source(*nested.response()).findings
    ensure(len(findings) == 1 and findings[0].code == "HOLDFAST108" and "'Ready'" in findings[0].message,
           "nested pattern warning must use the payload's constructors")
    for first, message in ((_pat_bind("ready"), "Use 'Ready' to match"), (_pat_ctor("Ready"), "covers this pattern")):
        fixture = _Fixture("ShadowedPattern")
        fixture.union("State", (("Ready", ()), ("Busy", ())))
        fixture.definition("Read", _NAT, (("s", _type("State")),), _match_expr(_variable("s"), (
            (first, _natural(1)), (_pat_ctor("Ready"), _natural(0)), (_pat_ctor("Busy"), _natural(0)),
        )))
        _refuses(fixture, "type", message)
    provider, importer = _Fixture("States"), _Fixture("Importer")
    provider.union("State", (("Ready", ()), ("Busy", ())))
    _import_decl(importer, "States", items=(("State", None), ("Ready", "Available")))
    importer.definition("OriginalName", _NAT, (("s", _type("State")),),
                        _match_expr(_variable("s"), ((_pat_bind("ready"), _natural(1)),)))
    elaborate_package([importer.response(), provider.response()])
    importer.definition("MisspelledAlias", _NAT, (("s", _type("State")),),
                        _match_expr(_variable("s"), ((_pat_bind("available"), _natural(1)),)))
    with raises(HoldFastError, msg="renamed constructor allowed an accidentally exhaustive arm") as raised:
        elaborate_package([importer.response(), provider.response()])
    ensure("Use 'Available' to match" in raised.exception.message, "diagnostic lost the visible constructor name")


def _qualified_imports() -> None:
    left, right, consumer = _Fixture("Left"), _Fixture("Right"), _Fixture("Client")
    for module, alias in ((left, "A"), (right, "B")):
        module.union("State", (("Busy", ()), ("Idle", ())))
        _import_decl(consumer, str(module.module["text"]), alias=alias)
    for alias in ("A", "B"):
        consumer.definition("Read" + alias, _NAT, (("s", _type(alias + ".State")),),
                            _match_expr(_variable("s"), (
                                (_pat_ctor(alias + ".Busy"), _natural(1)),
                                (_pat_ctor(alias + ".Idle"), _natural(0)),
                            )))
        law = _binary("==", _call("Read" + alias, _member(_variable(alias), "Busy")), _natural(1))
        consumer.theorem("Check" + alias, (), law, _assert(law))
    elaborate_package([left.response(), consumer.response(), right.response()])
    producer = _dispatch_fixture(("IFirst",))
    client = _Fixture("QualifiedClient")
    _import_decl(client, "InterfaceDispatch", alias="D")
    client.definition("UseStep", _type("T"), (("x", _type("T")),),
                      _call(_member(_variable("T"), "Step"), _variable("x")),
                      generics=(("type", "T", None),),
                      contracts=(_type_constraint("T", _type("D.IFirst")),))
    law = _binary("==", _call("UseStep", _natural(3)), _natural(4))
    client.theorem("CheckStep", (), law, _assert(law))
    elaborate_package([client.response(), producer.response()])
    client.definition("AmbiguousStep", _NAT, (("x", _NAT),), _call("Step", _variable("x")))
    with raises(HoldFastError, msg="qualified import introduced a bare interface method") as raised:
        elaborate_package([client.response(), producer.response()])
    ensure(raised.exception.kind == "name", "wrong qualified-only dispatch diagnosis")


def _package_edition_imports() -> None:
    first, second = _Fixture("Base.Catalog"), _Fixture("Other.Catalog")
    first.definition("Lookup", _NAT, (), _natural(3))
    second.definition("Lookup", _NAT, (), _natural(5))
    scopes = {"Base.Catalog": terms.PackageScope("1" * 64, frozenset({"Base.Catalog"})),
              "Other.Catalog": terms.PackageScope("2" * 64, frozenset({"Other.Catalog"})),
              "App": terms.PackageScope("3" * 64, frozenset({"App", "Base.Catalog", "Other.Catalog"}), "math-2")}
    imports = (("Base.Catalog", None), ("Other.Catalog", "Other"))
    for order in (imports, imports[::-1]):
        app = _Fixture("App")
        for path, alias in order:
            _import_decl(app, path, alias=alias)
        app.definition("Lookup", _NAT, (), _natural(7))
        app.definition("Keep", _type("i32"), (("x", _type("i32")),), _variable("x"))
        for name, receiver, expected in (("First", "Catalog", 3), ("Second", "Other", 5)):
            law = _binary("==", _call(_member(_variable(receiver), "Lookup")), _natural(expected))
            app.theorem(name, (), law, _assert(law))
        own = _binary("==", _call("Lookup"), _natural(7))
        app.theorem("Own", (), own, _assert(own))
        elaborate_package([app.response(), second.response(), first.response()], scopes=scopes)

    collision = _Fixture("App")
    _import_decl(collision, "Base.Catalog")
    _import_decl(collision, "Other.Catalog")
    with raises(HoldFastError, msg="two imports introduced the same namespace") as raised:
        elaborate_package([collision.response(), first.response(), second.response()], scopes=scopes)
    ensure("namespace 'Catalog' conflicts" in raised.exception.message, "wrong duplicate namespace diagnostic")
    missing = _Fixture("App")
    _import_decl(missing, "Base.Catalog")
    missing.definition("Read", _NAT, (), _call("Lookup"))
    with raises(HoldFastError, msg="math-2 exposed a bare export") as raised:
        elaborate_package([missing.response(), first.response(), second.response()], scopes=scopes)
    ensure(raised.exception.kind == "name" and "Lookup" in raised.exception.message, "wrong missing export diagnostic")


def _upgrade_client_replay() -> None:
    old, compatible, expanded = (_Fixture("States") for _ in range(3))
    for module in (old, compatible):
        module.union("State", (("Ready", ()), ("Busy", ())))
    compatible.definition("NewOperation", _NAT, (), _natural(0))
    expanded.union("State", (("Ready", ()), ("Busy", ()), ("Pending", ())))
    client = _Fixture("Client")
    _import_decl(client, "States", alias="S")
    client.definition("Code", _NAT, (("s", _type("S.State")),), _match_expr(_variable("s"), (
        (_pat_ctor("S.Ready"), _natural(1)), (_pat_ctor("S.Busy"), _natural(0)),
    )))
    report = language.check_client_upgrade(old.response(), compatible.response(), [client.response()])
    ensure(report["status"] == "clients-elaborated" and report["clients"] == ["Client"], "upgrade replay lost its client")
    for baseline, candidate, observer, diagnosis in (
        (old, expanded, client, "candidate replay: module 'Client': non-exhaustive match: missing pattern case 'S.Pending'"),
        (expanded, old, client, "baseline replay: module 'Client': non-exhaustive match: missing pattern case 'S.Pending'"),
        (old, compatible, _Fixture("Unrelated"), "does not import"),
    ):
        with raises(HoldFastError, msg="an incomplete or incompatible upgrade replay was accepted") as raised:
            language.check_client_upgrade(baseline.response(), candidate.response(), [observer.response()])
        error = raised.exception
        ensure(diagnosis in error.message, f"upgrade refusal lost its source context: {error.message}")


def _selective_imports() -> None:
    lib, client = _Fixture("Flags"), _Fixture("Client")
    lib.union("State", (("Busy", ()), ("Idle", ())))
    lib.definition("Status", _NAT, (), _natural(7))
    lib.alias("Word", _type("i32"))
    _import_decl(client, "Flags", items=(("State", None), ("Busy", "Occupied"), ("Idle", None), ("Word", "Count")))
    client.definition("Code", _NAT, (("s", _type("State")),), _match_expr(_variable("s"), (
        (_pat_ctor("Occupied"), _natural(1)), (_pat_ctor("Idle"), _natural(0)),
    )))
    law = _binary("==", _call("Code", _variable("Occupied")), _natural(1))
    client.theorem("SelectedConstructor", (), law, _assert(law))
    client.definition("RoundTrip", _type("Count"), (("x", _type("Count")),), _variable("x"))
    elaborate_package([client.response(), lib.response()])
    for selected, expected in (((("Busy", "Occupied"),), "missing pattern case 'Occupied'"), ((), "missing pattern case")):
        partial = _Fixture("Partial")
        _import_decl(partial, "Flags", items=(("State", None), ("Idle", None), *selected))
        partial.definition("Code", _NAT, (("s", _type("State")),),
                           _match_expr(_variable("s"), ((_pat_ctor("Idle"), _natural(0)),)))
        with raises(HoldFastError, msg="accepted missing branch in selective import") as missing:
            elaborate_package([partial.response(), lib.response()])
        ensure(missing.exception.message.endswith(expected), f"wrong case visibility: {missing.exception.message}")
    client.definition("ImplicitOpen", _NAT, (), _call("Status"))
    with raises(HoldFastError, msg="selective import exposed an unselected export") as raised:
        elaborate_package([client.response(), lib.response()])
    error = raised.exception
    ensure(error.kind == "name" and "Status" in error.message, "wrong unselected export diagnosis")


def _multi_module_imports_and_visibility() -> None:
    math_mod = _Fixture("MathMod")
    math_mod.definition(
        "Double",
        _NAT,
        (("x", _NAT),),
        _binary("+", _variable("x"), _variable("x")),
    )
    math_mod.write("\n")
    priv_start = math_mod.offset
    math_mod.write("private definition Nat Secret(Nat x) => x + 1;")
    math_mod.declarations.append(
        {
            "kind": "definition",
            "span": [priv_start, math_mod.offset],
            "name": {"text": "Secret", "span": [priv_start + 23, priv_start + 29]},
            "result": {"kind": "type", "span": [priv_start + 19, priv_start + 22], "name": {"text": "Nat", "span": [priv_start + 19, priv_start + 22]}, "arguments": []},
            "generics": [],
            "parameters": [
                {
                    "kind": "parameter",
                    "span": [priv_start + 30, priv_start + 35],
                    "name": {"text": "x", "span": [priv_start + 34, priv_start + 35]},
                    "type": {"kind": "type", "span": [priv_start + 30, priv_start + 33], "name": {"text": "Nat", "span": [priv_start + 30, priv_start + 33]}, "arguments": []},
                    "grade": None,
                }
            ],
            "contracts": [],
            "value": {
                "kind": "binary",
                "span": [priv_start + 40, priv_start + 45],
                "operator": {"text": "+", "span": [priv_start + 42, priv_start + 43]},
                "left": {"kind": "name", "span": [priv_start + 40, priv_start + 41], "name": {"text": "x", "span": [priv_start + 40, priv_start + 41]}},
                "right": {"kind": "nat", "span": [priv_start + 44, priv_start + 45], "value": "1", "suffix": ""},
            },
            "modifiers": ["private"],
        }
    )

    consumer = _Fixture("ConsumerMod")
    _import_decl(consumer, "MathMod")
    consumer.definition(
        "Quad",
        _NAT,
        (("x", _NAT),),
        _call(_member(_variable("MathMod"), "Double"), _call(_member(_variable("MathMod"), "Double"), _variable("x"))),
    )
    consumer.theorem(
        "QuadCheck",
        (),
        _binary("==", _call("Quad", _natural(3)), _natural(12)),
        _assert(_binary("==", _call("Quad", _natural(3)), _natural(12))),
    )
    pkg_results = elaborate_package([consumer.response(), math_mod.response()])
    ensure(
        tuple(pkg_results.keys()) == ("MathMod", "ConsumerMod"),
        "elaborate_package did not topologically order dependencies",
    )

    leaf = _Fixture("Leaf")
    _import_decl(leaf, "ConsumerMod")
    ensure(elaborate(*leaf.response(), imports=[consumer.response(), math_mod.response()]).module == "Leaf",
           "the single-root entry point depended on supplied module order")
    duplicate = _Fixture("MathMod")
    duplicate.definition("Different", _NAT, (), _natural(1))
    for root, imports in ((consumer, [math_mod, duplicate]), (math_mod, [duplicate])):
        with raises(HoldFastError, msg="one module silently replaced another in the linked graph") as raised:
            elaborate(*root.response(), imports=[item.response() for item in imports])
        error = raised.exception
        ensure(error.kind == "name" and "duplicate module 'MathMod'" in error.message
               and all(hashlib.sha256(item.response()[0]).hexdigest() in error.message for item in (math_mod, duplicate)),
               "conflicting module owners lack their source identities")

    invalid_generic = _Fixture("InvalidQualifiedGeneric")
    _import_decl(invalid_generic, "MathMod")
    invalid_generic.definition("Wrong", _NAT, (),
                               _call(_member(_variable("MathMod"), "Double"), _natural(1), generics=(_BOOL,)))
    with raises(HoldFastError, msg="qualified call silently discarded explicit generic arguments") as raised:
        elaborate_package([math_mod.response(), invalid_generic.response()])
    error = raised.exception
    ensure(error.kind == "unsupported" and "explicit generics" in error.message,
           "qualified member generic arguments lost their existing refusal")

    priv_access = _Fixture("PrivConsumer")
    _import_decl(priv_access, "MathMod")
    priv_access.definition("Bad", _NAT, (), _call(_member(_variable("MathMod"), "Secret"), _natural(1)))
    with raises(HoldFastError, msg="accepted cross-module private call") as raised:
        elaborate_package([math_mod.response(), priv_access.response()])
    error = raised.exception
    ensure(error.kind == "name" and "private declaration 'MathMod.Secret'" in error.message, f"unexpected error: {error}")

    for access in (_member(_variable("M"), "Missing"), _call(_member(_variable("M"), "Missing"))):
        missing = _Fixture("MissingConsumer")
        _import_decl(missing, "MathMod", alias="M")
        missing.definition("Bad", _NAT, (), access)
        with raises(HoldFastError, msg="accepted an absent export") as raised:
            elaborate_package([math_mod.response(), missing.response()])
        error = raised.exception
        ensure(error.kind == "name" and "no visible declaration 'M.Missing'" in error.message,
               f"qualified diagnostic lost the member: {error}")

    cyc_a = _Fixture("CycA")
    _import_decl(cyc_a, "CycB")
    cyc_b = _Fixture("CycB")
    _import_decl(cyc_b, "CycA")
    with raises(HoldFastError, msg="accepted circular module imports") as raised:
        elaborate_package([cyc_a.response(), cyc_b.response()])
    error = raised.exception
    ensure(error.kind == "name" and "circular module import: CycA -> CycB -> CycA" in error.message,
           f"unexpected error: {error}")

    recursive = _Fixture("Self")
    _import_decl(recursive, "Self")
    with raises(HoldFastError, msg="accepted self import") as raised:
        elaborate_package([recursive.response()])
    ensure(raised.exception.message == "circular module import: Self -> Self", "self-import lost the closing edge")


def _in_arg(value: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        op = fixture.name("in")
        fixture.write(" ")
        inner = value(fixture)
        return fixture.node("unary", start, operator=op, value=inner)

    return form


def _source_bound_borrows_and_constructive_postconditions() -> None:
    fixture = _Fixture("SourceBoundBorrows")
    fixture.record("Pair", (("Left", _type("u32")), ("Right", _type("u32"))))
    fixture.function(
        "RestoreAfterLastUse",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("x", _int_lit("10", "u32")),
            _let_stmt("shared", _in_arg(_variable("x"))),
            _let_stmt("observed", _variable("shared")),
            _assign_stmt(_variable("x"), "=", _binary("+", _variable("observed"), _int_lit("5", "u32"))),
            _return_stmt(_variable("x")),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit("15", "u32"))),),
    )
    fixture.function(
        "DisjointFieldBorrowAndWrite",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("p", _call("Pair", _int_lit("3", "u32"), _int_lit("4", "u32"))),
            _let_stmt("left_view", _in_arg(_member(_variable("p"), "Left"))),
            _assign_stmt(_member(_variable("p"), "Right"), "=", _binary("+", _variable("left_view"), _int_lit("10", "u32"))),
            _return_stmt(_binary("+", _variable("left_view"), _member(_variable("p"), "Right"))),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit("16", "u32"))),),
    )
    fixture.function(
        "MutateThroughExclusiveFieldBorrows",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("p", _call("Pair", _int_lit("2", "u32"), _int_lit("5", "u32"))),
            _let_stmt("left_mut", _ref_arg(_member(_variable("p"), "Left"))),
            _let_stmt("right_mut", _ref_arg(_member(_variable("p"), "Right"))),
            _assign_stmt(_variable("left_mut"), "+=", _int_lit("3", "u32")),
            _assign_stmt(_variable("right_mut"), "=", _binary("+", _variable("left_mut"), _int_lit("4", "u32"))),
            _return_stmt(_binary("+", _member(_variable("p"), "Left"), _member(_variable("p"), "Right"))),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit("14", "u32"))),),
    )
    fixture.function(
        "ReborrowAndMutate",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("x", _int_lit("8", "u32")),
            _let_stmt("m1", _ref_arg(_variable("x"))),
            _let_stmt("m2", _ref_arg(_variable("m1"))),
            _assign_stmt(_variable("m2"), "+=", _int_lit("4", "u32")),
            _assign_stmt(_variable("m1"), "+=", _int_lit("2", "u32")),
            _return_stmt(_variable("x")),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit("14", "u32"))),),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Axiom holdfast_solver_" not in emitted, f"unexpected solver axiom in emitted Gallina:\n{emitted}")

    mutate_while_shared = _Fixture("BorrowMutateWhileShared")
    mutate_while_shared.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("x", _int_lit("10", "u32")),
            _let_stmt("r", _in_arg(_variable("x"))),
            _assign_stmt(_variable("x"), "=", _int_lit("20", "u32")),
            _return_stmt(_variable("r")),
        ),
        block=True,
    )
    _refuses(mutate_while_shared, "type", "suspended-parent")

    read_while_exclusive = _Fixture("BorrowReadWhileExclusive")
    read_while_exclusive.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("x", _int_lit("10", "u32")),
            _let_stmt("m", _ref_arg(_variable("x"))),
            _let_stmt("y", _variable("x")),
            _assign_stmt(_variable("m"), "=", _binary("+", _variable("y"), _int_lit("1", "u32"))),
            _return_stmt(_variable("x")),
        ),
        block=True,
    )
    _refuses(read_while_exclusive, "type", "suspended-parent")
    _refuses(read_while_exclusive, "type", "exclusive loan of 'x' created at line")

    same_field_conflict = _Fixture("BorrowSameFieldConflict")
    same_field_conflict.record("Pair", (("Left", _type("u32")), ("Right", _type("u32"))))
    same_field_conflict.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("p", _call("Pair", _int_lit("1", "u32"), _int_lit("2", "u32"))),
            _let_stmt("l", _in_arg(_member(_variable("p"), "Left"))),
            _assign_stmt(_member(_variable("p"), "Left"), "=", _int_lit("9", "u32")),
            _return_stmt(_variable("l")),
        ),
        block=True,
    )
    _refuses(same_field_conflict, "type", "suspended-parent")

    competing_ref = _Fixture("BorrowCompetingExclusive")
    competing_ref.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("x", _int_lit("10", "u32")),
            _let_stmt("m1", _ref_arg(_variable("x"))),
            _let_stmt("m2", _ref_arg(_variable("x"))),
            _assign_stmt(_variable("m1"), "=", _int_lit("1", "u32")),
            _assign_stmt(_variable("m2"), "=", _int_lit("2", "u32")),
            _return_stmt(_variable("x")),
        ),
        block=True,
    )
    _refuses(competing_ref, "type", "competing-loans")

    ref_from_let = _Fixture("BorrowRefFromImmutableLet")
    ref_from_let.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _let_stmt("x", _int_lit("10", "u32")),
            _let_stmt("m", _ref_arg(_variable("x"))),
            _assign_stmt(_variable("m"), "=", _int_lit("11", "u32")),
            _return_stmt(_variable("x")),
        ),
        block=True,
    )
    _refuses(ref_from_let, "type", "cannot take exclusive 'ref' borrow of immutable binding 'x'")

    ref_from_in = _Fixture("BorrowRefFromSharedIn")
    ref_from_in.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("x", _int_lit("10", "u32")),
            _let_stmt("r", _in_arg(_variable("x"))),
            _let_stmt("m", _ref_arg(_variable("r"))),
            _assign_stmt(_variable("m"), "=", _int_lit("11", "u32")),
            _return_stmt(_variable("x")),
        ),
        block=True,
    )
    _refuses(ref_from_in, "type", "exclusive-from-shared")

    write_through_in = _Fixture("BorrowWriteThroughShared")
    write_through_in.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("x", _int_lit("10", "u32")),
            _let_stmt("r", _in_arg(_variable("x"))),
            _assign_stmt(_variable("r"), "=", _int_lit("11", "u32")),
            _return_stmt(_variable("x")),
        ),
        block=True,
    )
    _refuses(write_through_in, "type", "write-through-shared")

    local_escape = _Fixture("BorrowLocalLoanEscape")
    local_escape.function(
        "Bad",
        _modified("in", _type("u32")),
        (),
        _block_stmts(
            _var_stmt("x", _int_lit("10", "u32")),
            _let_stmt("r", _in_arg(_variable("x"))),
            _return_stmt(_variable("r")),
        ),
        block=True,
    )
    escape = _refuses(local_escape, "type", "local-loan-escape")
    ensure("caller-owned storage" in escape.message and len(escape.related_spans) == 2,
           f"missing local origin, exit or repair guidance: {escape}")

    exclusive_escape = _Fixture("BorrowExclusiveLoanEscape")
    exclusive_escape.function(
        "Bad",
        _modified("ref", _type("u32")),
        (("x", _modified("ref", _type("u32"))),),
        _block_stmts(
            _let_stmt("m", _ref_arg(_variable("x"))),
            _return_stmt(_variable("m")),
        ),
        block=True,
    )
    exclusive = _refuses(exclusive_escape, "type", "exclusive-loan-escape")
    ensure("Restore the lender" in exclusive.message and len(exclusive.related_spans) == 2,
           f"missing exclusive origin, exit or restoration guidance: {exclusive}")

    stale_prewrite = _Fixture("MutationInvalidatesPrewriteFact")
    stale_prewrite.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("x", _int_lit("5", "u32")),
            _assert(_binary("==", _variable("x"), _int_lit("5", "u32"))),
            _assign_stmt(_variable("x"), "=", _int_lit("6", "u32")),
            _assert(_binary("==", _variable("x"), _int_lit("5", "u32"))),
            _return_stmt(_variable("x")),
        ),
        block=True,
    )
    _refuses(stale_prewrite, "type", "assert")


def _move_arg(value: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        op = fixture.name("move")
        fixture.write(" ")
        inner = value(fixture)
        return fixture.node("unary", start, operator=op, value=inner)

    return form


def _effects_clause(*items: Form) -> Form:
    def form(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("~> ")
        values = fixture.forms(items)
        return fixture.node("effects", start, values=values)

    return form


def _call_modes_and_field_writeback() -> None:
    word = _type("u32")
    for formal, argument, message in (
        ("in", _variable("x"), "'in' call-site argument modifier"),
        ("ref", _variable("x"), "'ref' call-site argument modifier"),
        ("value", _ref_arg(_variable("x")), "requires a 'ref' parameter"),
        ("value", _in_arg(_variable("x")), "requires an 'in' parameter"),
        ("ref", _ref_arg(_int_lit("0", "u32")), "requires a variable or record field place"),
        ("in", _in_arg(_int_lit("0", "u32")), "requires a place"),
    ):
        f = _Fixture("CallMode")
        f.function("Read", word, (("a", word if formal == "value" else _modified(formal, word)),), _variable("a"))
        f.function("Caller", word, (), _block_stmts(
            _var_stmt("x", _int_lit("3", "u32")), _return_stmt(_call("Read", argument))
        ), block=True)
        _refuses(f, "type", message)

    for expected in ("4", "3"):
        f = _Fixture("FieldWriteback")
        f.record("Cell", (("X", word),))
        f.function("Set", _type("Unit"), (("a", _modified("ref", word)),), _block_stmts(
            _assign_stmt(_variable("a"), "=", _int_lit("4", "u32")), _return_stmt()
        ), block=True)
        f.function("Caller", word, (), _block_stmts(
            _var_stmt("cell", _call("Cell", _int_lit("3", "u32"))),
            _expr_stmt(_call("Set", _ref_arg(_member(_variable("cell"), "X")))),
            _return_stmt(_member(_variable("cell"), "X")),
        ), block=True, contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit(expected, "u32"))),))
        if expected == "4":
            elaborate(*f.response())
        else:
            _refuses(f, "type", "assertion could not be established")


def _owned_aggregate_copy() -> None:
    generic = (("type", "T", None),)
    abstract = _type("T")
    duplicate = _Fixture("GenericDuplicate")
    duplicate.record("Both", (("First", abstract), ("Second", abstract)), generics=generic)
    duplicate.function("Dup", _type("Both", abstract), (("x", _modified("owned", abstract)),),
                       _call("Both", _variable("x"), _variable("x"), generics=(abstract,)), generics=generic)
    _refuses(duplicate, "type", "owned fields")

    for mode in ("owned", "in"):
        erased = _Fixture("ErasedOwnership")
        erased.record("Asset", (("Value", _modified("owned", _type("u32"))),))
        erased.record("Both", (("First", abstract), ("Second", abstract)), generics=generic)
        erased.definition("Dup", _NAT, (("x", _modified(mode, abstract)),),
                          _let("duplicated", _call("Both", _variable("x"), _variable("x"), generics=(abstract,)),
                               _natural(0)), generic)
        source = _move_arg(_variable("x")) if mode == "owned" else _in_arg(_variable("x"))
        erased.function("Bad", _NAT, (("x", _modified("owned", _type("Asset"))),),
                        _call("Dup", source, generics=(_type("Asset"),)))
        _refuses(erased, "type", "an affine argument requires a callee checked for executable ownership")

    fabricated = _Fixture("FabricatedOwnership")
    fabricated.record("Asset", (("Value", _modified("owned", _type("u32"))),))
    fabricated.record("Pair", (("First", _type("Asset")), ("Second", _type("Asset"))))
    fabricated.definition("Repeat", _type("Pair"), (("x", _modified("owned", _type("u32"))),),
                          _let("asset", _call("Asset", _move_arg(_variable("x"))),
                               _call("Pair", _variable("asset"), _variable("asset"))))
    fabricated.function("Bad", _type("Pair"), (("x", _modified("owned", _type("u32"))),),
                        _call("Repeat", _move_arg(_variable("x"))))
    _refuses(fabricated, "type", "an affine result requires a callee checked for executable ownership")

    transfer = _Fixture("GenericTransfer")
    transfer.function("Relay", abstract, (("x", _modified("owned", abstract)),),
                      _move_arg(_variable("x")), generics=generic)
    elaborate(*transfer.response())

    for moved in (False, True):
        f = _Fixture("OwnedAggregate")
        f.record("Asset", (("Id", _modified("owned", _type("u32"))),))
        f.record("Wrapper", (("Value", _type("Asset")),))
        argument = _variable("w")
        f.function("Transfer", _type("Wrapper"), (("w", _modified("owned", _type("Wrapper"))),),
                   _block_stmts(_let_stmt("alias", _move_arg(argument) if moved else argument),
                                _return_stmt(_move_arg(_variable("alias")))), block=True)
        if moved:
            elaborate(*f.response())
        else:
            _refuses(f, "type", "copying a value with owned fields")


def _indexed_call_writeback() -> None:
    word = _type("u32")
    for expected in ("9", "3"):
        f = _Fixture("IndexWriteback")
        f.function("Set", _type("Unit"), (("x", _modified("ref", word)),), _block_stmts(
            _assign_stmt(_variable("x"), "=", _int_lit("9", "u32")), _return_stmt()
        ), block=True)
        f.function("Caller", word, (), _block_stmts(
            _var_stmt("xs", _call(_member(_variable("Seq"), "Singleton"), _int_lit("3", "u32"))),
            _expr_stmt(_call("Set", _ref_arg(_index_expr(_variable("xs"), _natural(0))))),
            _return_stmt(_index_expr(_variable("xs"), _natural(0))),
        ), block=True, contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit(expected, "u32"))),))
        if expected == "9":
            elaborate(*f.response())
        else:
            _refuses(f, "type", "assertion could not be established")


    overlap = _Fixture("IndexOverlap")
    overlap.function("SetTwo", _type("Unit"), (("x", _modified("ref", word)), ("y", _modified("ref", word))),
                     _block_stmts(_return_stmt()), block=True)
    element = _ref_arg(_index_expr(_variable("xs"), _natural(0)))
    overlap.function("Caller", _type("Unit"), (), _block_stmts(
        _var_stmt("xs", _call(_member(_variable("Seq"), "Singleton"), _int_lit("3", "u32"))),
        _expr_stmt(_call("SetTwo", element, element)), _return_stmt()
    ), block=True)
    _refuses(overlap, "type", "cannot prove indexed loan of 'xs' is disjoint")


def _restoration_projection_identity() -> None:
    span = _type("Span", _type("byte"))
    f = _Fixture("BareRestoresRejected")
    f.record("Outputs", (("Payload", span), ("Other", span)))
    f.function("Restore", _type("Outputs"), (("source", span), ("other", span)),
               _call("Outputs", _variable("source"), _variable("other")),
               contracts=(_contract("restores", _variable("source")),))
    _refuses(f, "unsupported", "a deferred restores predicate requires a loan-end witness")


def _transient_write_effects() -> None:
    word = _type("u32")
    ref_word = _modified("ref", word)
    reads = _effects_clause(_call("reads", _variable("x")))
    writes = _effects_clause(_call("writes", _variable("x")))
    body = _block_stmts(_let_stmt("saved", _variable("x")), _assign_stmt(_variable("x"), "=", _int_lit("0", "u32")),
                        _assign_stmt(_variable("x"), "=", _variable("saved")), _return_stmt())
    direct = _Fixture("TransientWrite")
    direct.function("Touch", _type("Unit"), (("x", ref_word),), body, block=True, contracts=(reads,))
    _refuses(direct, "type", "not declared in ~> writes(...)")
    read_only = _Fixture("CalleeRead")
    read_only.function("Read", word, (("x", ref_word),), _variable("x"), contracts=(reads,))
    read_only.function("Forward", word, (("x", ref_word),), _block_stmts(
        _return_stmt(_call("Read", _ref_arg(_variable("x"))))
    ), block=True, contracts=(reads,))
    elaborate(*read_only.response())
    for allowed in (True, False):
        f = _Fixture("CalleeWrite")
        f.function("Touch", _type("Unit"), (("x", ref_word),), body, block=True, contracts=(writes,))
        f.function("Caller", _type("Unit"), (("x", ref_word),), _block_stmts(
            _expr_stmt(_call("Touch", _ref_arg(_variable("x")))), _return_stmt()
        ), block=True, contracts=(writes if allowed else reads,))
        if allowed:
            elaborate(*f.response())
        else:
            _refuses(f, "type", "not declared in ~> writes(...)")


def _private_helper_effect_inference() -> None:
    word = _type("u32")
    ref_word = _modified("ref", word)
    unit = _type("Unit")
    none = _effects_clause(_variable("none"))
    for allowed in (True, False):
        f = _Fixture("PrivateEffects")
        f.function("Identity", word, (("x", word),), _variable("x"), private=True)
        f.function("Leaf", unit, (("item", ref_word),), _block_stmts(
            _let_stmt("saved", _variable("item")),
            _assign_stmt(_variable("item"), "=", _int_lit("0", "u32")),
            _assign_stmt(_variable("item"), "=", _variable("saved")), _return_stmt(),
        ), block=True, private=True)
        f.function("Nested", unit, (("y", ref_word),), _block_stmts(
            _expr_stmt(_call("Leaf", _ref_arg(_variable("y")))), _return_stmt(),
        ), block=True, private=True)
        f.function("PureClient", word, (), _call("Identity", _int_lit("4", "u32")), contracts=(none,))
        f.function("Client", unit, (("z", ref_word),), _block_stmts(
            _expr_stmt(_call("Nested", _ref_arg(_variable("z")))), _return_stmt(),
        ), block=True, contracts=(_effects_clause(_call("writes" if allowed else "reads", _variable("z"))),))
        if allowed:
            elaborate(*f.response())
        else:
            _refuses(f, "type", "mutates parameter 'z'")

    f = _Fixture("PrivateRead")
    f.function("Inspect", word, (("a", _modified("in", word)),), _variable("a"), private=True)
    f.function("MissingRead", word, (("z", _modified("in", word)),), _call("Inspect", _in_arg(_variable("z"))),
               contracts=(none,))
    _refuses(f, "type", "reads parameter 'z'")

    callback = _function_type((("v", word),), word)
    for allowed in (True, False):
        f = _Fixture("PrivateIndirect")
        f.function("Apply", word, (("cb", callback),), _call("cb", _int_lit("0", "u32")), private=True)
        f.function("Forward", word, (("unused", callback), ("action", callback)),
                   _call("Apply", _variable("action")), private=True)
        f.function("Run", word, (("first", callback), ("second", callback)),
                   _call("Forward", _variable("first"), _variable("second")),
                   contracts=(_effects_clause(_call("calls", _variable("second" if allowed else "first"))),))
        if allowed:
            elaborate(*f.response())
        else:
            _refuses(f, "type", "transitively invokes 'second'")

    f = _Fixture("PrivateRecursive")
    f.function("Recur", _NAT, (("n", _NAT),), _match_expr(_variable("n"), (
        (_pat_nat(0), _natural(0)),
        (_pat_ctor("Succ", _pat_bind("k")), _call("Recur", _variable("k"))),
    )), private=True)
    f.function("Pure", _NAT, (("n", _NAT),), _call("Recur", _variable("n")), contracts=(none,))
    elaborate(*f.response())

    for allowed in (True, False):
        f = _Fixture("RecursiveEffects")
        f.function("Source", _NAT, (("value", _NAT),), _variable("value"))
        calls = _effects_clause(_call("calls", _variable("Source")))
        f.function("Bounded", _NAT, (("value", _NAT),), _call("Source", _variable("value")), contracts=(calls,))
        f.function("Recur", _NAT, (("n", _NAT), ("seed", _modified("in", _NAT))), _match_expr(_variable("n"), (
            (_pat_nat(0), _call("Bounded", _variable("seed"))),
            (_pat_ctor("Succ", _pat_bind("k")), _call("Recur", _variable("k"), _in_arg(_variable("seed")))),
        )), private=True)
        bounds = [_call("reads", _variable("seed"))]
        if allowed:
            bounds.append(_call("calls", _variable("Source")))
        f.function("Client", _NAT, (("seed", _modified("in", _NAT)),),
                   _call("Recur", _natural(2), _in_arg(_variable("seed"))), contracts=(_effects_clause(*bounds),))
        if allowed:
            elaborate(*f.response())
        else:
            _refuses(f, "type", "transitively invokes 'Source'")

    for covers_swap, definition in ((True, False), (False, False), (True, True), (False, True)):
        f = _Fixture("RecursiveCallback")
        step = _function_type((("value", _NAT),), _NAT)
        calls = [_variable("first"), _variable("second")] if covers_swap else [_variable("first")]
        declare = f.definition if definition else f.function
        declare("Recur", _NAT, (("n", _NAT), ("first", step), ("second", step)), _match_expr(_variable("n"), (
            (_pat_nat(0), _call("first", _natural(0))),
            (_pat_ctor("Succ", _pat_bind("k")), _call("Recur", _variable("k"), _variable("second"), _variable("first"))),
        )), contracts=(_effects_clause(_call("calls", *calls)),))
        if covers_swap:
            elaborate(*f.response())
        else:
            _refuses(f, "type", "recursive call requires 'second'")

    for covers_write in (True, False):
        f = _Fixture("RecursiveWrite")
        permitted = [_variable("first"), _variable("second")] if covers_write else [_variable("first")]
        f.function("Recur", _NAT, (("n", _NAT), ("first", _modified("ref", _NAT)), ("second", _modified("ref", _NAT))),
                   _match_expr(_variable("n"), (
                       (_pat_nat(0), _variable("first")),
                       (_pat_ctor("Succ", _pat_bind("k")), _call("Recur", _variable("k"), _ref_arg(_variable("second")),
                                                                 _ref_arg(_variable("first")))),
                   )), contracts=(_effects_clause(_call("writes", *permitted), _call("reads", _variable("second"))),))
        if covers_write:
            elaborate(*f.response())
        else:
            _refuses(f, "type", "mutates parameter 'second'")

    def confined_call(fixture: _Fixture) -> Node:
        start = fixture.offset
        fixture.write("effect (")
        allowed = _variable("none")(fixture)
        fixture.write(") ")
        body = _block_stmts(_return_stmt(_call("Recur", _variable("k"))))(fixture)
        return fixture.node("effects_block", start, values=[allowed], body=body)

    for authored in (True, False):
        f = _Fixture("RecursiveConfinement")
        f.function("Source", _NAT, (), _natural(0))
        calls = _effects_clause(_call("calls", _variable("Source")))
        f.function("Bounded", _NAT, (), _call("Source"), contracts=(calls,))
        f.function("Recur", _NAT, (("n", _NAT),), _match_stmt(_variable("n"), (
            (_pat_nat(0), _return_stmt(_call("Bounded"))),
            (_pat_ctor("Succ", _pat_bind("k")), confined_call),
        ), assert_arms=True), block=True, private=True, contracts=(calls,) if authored else ())
        if authored:
            _refuses(f, "type", "recursive call requires 'Source'")
        else:
            _refuses(f, "unsupported", "recursive call inside an effect block needs explicit effects")

    for allowed in (True, False):
        f = _Fixture("PrivateKnownCall")
        f.function("Source", word, (), _int_lit("1", "u32"))
        calls = _effects_clause(_call("calls", _variable("Source")))
        f.function("Bounded", word, (), _call("Source"), contracts=(calls,))
        f.function("Forward", word, (), _call("Bounded"), private=True)
        f.function("Client", word, (), _call("Forward"), contracts=(calls if allowed else none,))
        if allowed:
            elaborate(*f.response())
        else:
            _refuses(f, "type", "transitively invokes 'Source'")

    f = _Fixture("PrivateOpenCallee")
    f.function("Unbounded", word, (), _int_lit("0", "u32"))
    f.function("Hidden", word, (), _call("Unbounded"), private=True)
    _refuses(f, "unsupported", "direct callee with closed effects")

    for invokes in (True, False):
        f = _Fixture("StaticForwarder")
        f.definition("Identity", _NAT, (("x", _NAT),), _variable("x"), contracts=(none,))
        calls = _effects_clause(_call("calls", _variable("Identity")))
        f.definition("Named", _NAT, (("x", _NAT),), _call("Identity", _variable("x")), contracts=(calls,))
        cb = _function_type((("arg", _NAT),), _NAT)
        f.definition("Run", _NAT, (("cb", cb),), _call("cb", _natural(4)) if invokes else _natural(5))
        wrapped = _inferred_lambda(("x",), _call("Named", _variable("x")), bare=True)
        f.constant("Limit", _NAT, _call("Run", wrapped))
        if invokes:
            _refuses(f, "type", "static evaluation requires a call with an empty effect footprint")
        else:
            elaborate(*f.response())


def _consuming_ownership_general_loans_and_closed_effects() -> None:
    fixture = _Fixture("ConsumingOwnershipLoansAndEffects")
    fixture.record("Token", (("Id", _NAT), ("Quota", _NAT)))
    fixture.record("Envelope", (("Item", _modified("owned", _type("Token"))), ("Tag", _type("u32"))))
    fixture.union(
        "Ticket",
        (
            ("Empty", ()),
            ("Issued", (("Item", _modified("owned", _type("Token"))),)),
        ),
    )
    fixture.function(
        "ConsumeToken",
        _NAT,
        (("tok", _modified("owned", _type("Token"))),),
        _block_stmts(
            _let_stmt("moved", _move_arg(_variable("tok"))),
            _return_stmt(_binary("+", _member(_variable("moved"), "Id"), _member(_variable("moved"), "Quota"))),
        ),
        block=True,
        contracts=(
            _effects_clause(_variable("none")),
            _contract(
                "ensures",
                _binary(
                    "==",
                    _variable("result"),
                    _binary("+", _member(_variable("tok"), "Id"), _member(_variable("tok"), "Quota")),
                ),
            ),
        ),
    )
    fixture.function(
        "RebrandToken",
        _type("Token"),
        (("tok", _modified("owned", _type("Token"))), ("newId", _NAT)),
        _block_stmts(
            _return_stmt(_with_expr(_move_arg(_variable("tok")), (("Id", _variable("newId")),))),
        ),
        block=True,
        contracts=(
            _effects_clause(_variable("none")),
            _contract("ensures", _binary("==", _member(_variable("result"), "Id"), _variable("newId"))),
            _contract("ensures", _binary("==", _member(_variable("result"), "Quota"), _member(_variable("tok"), "Quota"))),
        ),
    )
    fixture.function(
        "InspectEnvelopeAndAdjust",
        _NAT,
        (
            ("env", _modified("in", _type("Envelope"))),
            ("counter", _modified("ref", _type("u32"))),
            ("items", _modified("in", _type("Seq", _type("u32")))),
        ),
        _block_stmts(
            _assign_stmt(_variable("counter"), "=", _binary("+", _variable("counter"), _member(_variable("env"), "Tag"))),
            _return_stmt(_member(_variable("items"), "Count")),
        ),
        block=True,
        contracts=(
            _effects_clause(
                _call("reads", _variable("env"), _variable("items")),
                _call("writes", _variable("counter")),
            ),
            _contract(
                "requires",
                _binary(
                    "&&",
                    _binary("<=", _member(_variable("env"), "Tag"), _int_lit("10", "u32")),
                    _binary("<=", _variable("counter"), _int_lit("100", "u32")),
                ),
            ),
            _contract(
                "ensures",
                _binary(
                    "==",
                    _variable("counter"),
                    _binary("+", _call("old", _variable("counter")), _member(_variable("env"), "Tag")),
                ),
            ),
            _contract(
                "ensures",
                _binary("==", _variable("result"), _member(_variable("items"), "Count")),
            ),
        ),
    )
    fixture.function(
        "HelperStep",
        _type("u32"),
        (("x", _type("u32")),),
        _block_stmts(_return_stmt(_binary("+", _variable("x"), _int_lit("1", "u32")))),
        block=True,
        contracts=(_contract("requires", _binary("<=", _variable("x"), _int_lit("50", "u32"))),),
    )
    fixture.function(
        "CallerWithEffects",
        _type("u32"),
        (("base", _modified("in", _type("u32"))), ("cb", _function_type((("v", _type("u32")),), _type("u32")))),
        _block_stmts(
            _let_stmt("stepped", _call("HelperStep", _variable("base"))),
            _return_stmt(_call("cb", _variable("stepped"))),
        ),
        block=True,
        contracts=(
            _effects_clause(_call("reads", _variable("base")), _call("calls", _variable("HelperStep"), _variable("cb"))),
            _contract("requires", _binary("<=", _variable("base"), _int_lit("10", "u32"))),
        ),
    )
    fixture.function(
        "RoundTripOwned",
        _NAT,
        (),
        _block_stmts(
            _let_stmt("t0", _call("Token", _natural(3), _natural(5))),
            _let_stmt("t1", _call("RebrandToken", _move_arg(_variable("t0")), _natural(10))),
            _return_stmt(_call("ConsumeToken", _move_arg(_variable("t1")))),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _natural(15))),),
    )
    source, response = fixture.response()
    emitted = elaborate(source, response).gallina
    ensure("Axiom holdfast_solver_" not in emitted, f"unexpected solver axiom in emitted Gallina:\n{emitted}")

    missing_move = _Fixture("OwnedMissingMove")
    missing_move.function("Consume", _type("u32"), (("x", _modified("owned", _type("u32"))),), _variable("x"))
    missing_move.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _let_stmt("a", _int_lit("5", "u32")),
            _return_stmt(_call("Consume", _variable("a"))),
        ),
        block=True,
    )
    _refuses(missing_move, "type", "requires a 'move' call-site argument modifier")

    use_after_move = _Fixture("MoveUseAfterMove")
    use_after_move.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _let_stmt("a", _int_lit("5", "u32")),
            _let_stmt("b", _move_arg(_variable("a"))),
            _return_stmt(_binary("+", _variable("a"), _variable("b"))),
        ),
        block=True,
    )
    _refuses(use_after_move, "type", "use-after-owner-move")

    move_while_loaned = _Fixture("MoveWhileLoaned")
    move_while_loaned.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("a", _int_lit("5", "u32")),
            _let_stmt("r", _in_arg(_variable("a"))),
            _let_stmt("b", _move_arg(_variable("a"))),
            _return_stmt(_binary("+", _variable("r"), _variable("b"))),
        ),
        block=True,
    )
    _refuses(move_while_loaned, "type", "suspended-parent")

    partial_move = _Fixture("PartialOwnerMove")
    partial_move.record("Pair", (("A", _type("u32")), ("B", _type("u32"))))
    partial_move.function(
        "Bad",
        _type("u32"),
        (("p", _type("Pair")),),
        _block_stmts(_return_stmt(_move_arg(_member(_variable("p"), "A")))),
        block=True,
    )
    _refuses(partial_move, "type", "partial-owner-move-unsupported")

    move_through_loan = _Fixture("MoveThroughLoan")
    move_through_loan.function(
        "Bad",
        _type("u32"),
        (),
        _block_stmts(
            _var_stmt("a", _int_lit("5", "u32")),
            _let_stmt("r", _in_arg(_variable("a"))),
            _return_stmt(_move_arg(_variable("r"))),
        ),
        block=True,
    )
    _refuses(move_through_loan, "type", "move-through-loan-unsupported")

    move_in_param = _Fixture("MoveBorrowedInParam")
    move_in_param.function(
        "Bad",
        _type("u32"),
        (("x", _modified("in", _type("u32"))),),
        _block_stmts(_return_stmt(_move_arg(_variable("x")))),
        block=True,
    )
    _refuses(move_in_param, "type", "cannot move borrowed 'in' parameter")

    missing_read_effect = _Fixture("EffectsMissingRead")
    missing_read_effect.function(
        "Bad",
        _type("u32"),
        (("x", _modified("in", _type("u32"))),),
        _block_stmts(_return_stmt(_variable("x"))),
        block=True,
        contracts=(_effects_clause(_variable("none")),),
    )
    _refuses(missing_read_effect, "type", "not declared in ~> reads(...) or writes(...)")

    missing_write_effect = _Fixture("EffectsMissingWrite")
    missing_write_effect.function(
        "Bad",
        _type("Unit"),
        (("x", _modified("ref", _type("u32"))),),
        _block_stmts(_assign_stmt(_variable("x"), "=", _int_lit("1", "u32")), _return_stmt(None)),
        block=True,
        contracts=(_effects_clause(_variable("none")),),
    )
    _refuses(missing_write_effect, "type", "not declared in ~> writes(...)")

    missing_call_effect = _Fixture("EffectsMissingCall")
    missing_call_effect.function(
        "Helper",
        _type("u32"),
        (("x", _type("u32")),),
        _block_stmts(_return_stmt(_variable("x"))),
        block=True,
    )
    missing_call_effect.function(
        "Bad",
        _type("u32"),
        (("x", _type("u32")),),
        _block_stmts(_return_stmt(_call("Helper", _variable("x")))),
        block=True,
        contracts=(_effects_clause(_variable("none")),),
    )
    _refuses(missing_call_effect, "type", "not declared in ~> calls(...)")

    callback = _function_type((("n", _NAT),), _NAT)
    calls_apply = _call("calls", _variable("Apply"))
    for declares_callback in (False, True):
        adaptation = _Fixture("CallbackEffectSubstitution")
        adaptation.definition("Apply", _type("T"), (
            ("f", _function_type((("value", _type("T")),), _type("T"))), ("value", _type("T")),
        ), _call("f", _variable("value")), (("type", "T", None),))
        allowed = (calls_apply, _call("calls", _variable("cb"))) if declares_callback else (calls_apply,)
        adaptation.function("Forward", _NAT, (("cb", callback),),
                            _call("Apply", _variable("cb"), _natural(1)), contracts=(_effects_clause(*allowed),))
        if declares_callback:
            elaborate(*adaptation.response())
        else:
            _refuses(adaptation, "type", "transitively invokes 'cb'")

    for universal in (False, True):
        adapter = _Fixture("CallbackRequires")
        adapter.function("Checked", _NAT, (("x", _NAT),), _variable("x"),
                         contracts=(_contract("requires", _binary("==" if universal else "<", _variable("x"), _variable("x"))),))
        adapter.function("AsFn", callback, (), _variable("Checked"))
        if universal:
            elaborate(*adapter.response())
        else:
            _refuses(adapter, "type", "callback precondition is stronger")

    for failure in ("", "pre", "post", "effects", "invocation"):
        scalar = _Fixture("ScalarCallbackContract")
        x = _variable("x")
        none = _effects_clause(_variable("none"))
        bound = _contract("requires", _binary("<=", x, _natural(5)))
        guarantee = _contract("ensures", _binary("==", _variable("result"), x))
        pure_fn = _function_type((("x", _NAT),), _NAT, (_type("none"),), contracts=(bound, guarantee))
        scalar.function("Apply", _NAT, (("f", pure_fn),),
                        _call("f", _natural(6 if failure == "invocation" else 5)), contracts=(none,))
        limit = _contract("requires", _binary("<=", x, _natural(4 if failure == "pre" else 10)))
        promises = [limit]
        if failure != "post":
            promises.append(guarantee)
        if failure != "effects":
            promises.append(none)
        scalar.function("Candidate", _NAT, (("x", _NAT),), x, contracts=tuple(promises))
        scalar.function("Run", _NAT, (), _call("Apply", _variable("Candidate")), contracts=(none,))
        if failure:
            fragment = {"pre": "precondition", "post": "postcondition", "effects": "~> none", "invocation": "precondition"}
            _refuses(scalar, "type", fragment[failure])
        else:
            elaborate(*scalar.response())


def _unbounded_naturals() -> None:
    elaborator = language._Elaborator(language._SurfaceSyntaxDecoder(b""))
    value = elaborator.fresh(terms._NAT)
    budget = terms._term("nat", value=elaborator.natural_limit())
    ensure(not elaborator._prove_comparison("le", None, value, budget, []),
           "a normalization resource limit became a theorem about open naturals")
    three = terms._term("nat", value=3)
    product = terms._apps(terms._constant("*"), value, three)
    lower, upper, _ = elaborator._term_bounds(product, None, [])
    ensure(lower == 0 and upper is None, "multiplication bounded an arbitrary natural")
    constraint = terms._apps(terms._constant("<="), value, three)
    ensure(elaborator._term_bounds(product, None, [constraint])[:2] == (0, 9),
           "a source bound failed to constrain the product")


def _partial_natural_arithmetic() -> None:
    fixture = _Fixture("NatArithmetic")
    a, b = _variable("a"), _variable("b")
    parameters = (("a", _NAT), ("b", _NAT))
    fixture.definition(
        "Difference", _NAT, parameters, _binary("-", a, b),
        contracts=(_contract("requires", _binary("<=", b, a)),),
    )
    fixture.definition(
        "Quotient", _NAT, parameters,
        _if_expr(_binary("==", b, _natural(0)), _natural(99), _binary("/", a, b)),
    )
    fixture.definition(
        "Remainder", _NAT, parameters, _binary("%", a, b),
        contracts=(_contract("requires", _binary("!=", b, _natural(0))),),
    )
    fixture.definition(
        "Guarded", _BOOL, parameters,
        _binary("||", _binary("<", a, b), _binary("==", _binary("-", a, b), _natural(0))),
    )
    fixture.constant("Saturated", _NAT, _call(_member(_variable("Nat"), "SaturatingSub"), _natural(2), _natural(5)))
    elaborated = elaborate(*fixture.response())
    ensure("Definition holdfast_d4_Saturated : Corelib.Init.Datatypes.nat :=\n  (0 : Corelib.Init.Datatypes.nat)." in elaborated.gallina,
           "named saturation did not freeze an intentional underflow")

    for symbol, message in (("-", "Nat subtraction requires proof"), ("/", "nonzero divisor"), ("%", "nonzero divisor")):
        symbolic = _Fixture("UnsafeNat")
        symbolic.definition("Wrong", _NAT, parameters, _binary(symbol, a, b))
        error = _refuses(symbolic, "type", message)
        ensure(error.column == symbolic.text.splitlines()[-1].index(symbol) + 1,
               f"Nat obligation for '{symbol}' lacks an operator location")

        closed = _Fixture("InvalidNatConst")
        closed.constant("Wrong", _NAT, _binary(symbol, _natural(2), _natural(5 if symbol == "-" else 0)))
        _refuses(closed, "type", message)


def _callback_modes() -> None:
    plain = _function_type((("n", _NAT),), _NAT)
    for modifier in ("owned", "shared_ref", "in", "ref"):
        parameters = (("n", _modified(modifier, _NAT)),)
        named = _Fixture("CallbackMode")
        named.function("Read", _NAT, parameters, _variable("n"))
        named.function("AsFn", plain, (), _variable("Read"))
        _refuses(named, "type", "ownership or loan modes differ")

        if modifier != "owned":
            annotated = _Fixture("AnnotatedLambda")
            annotated.function("AsFn", plain, (), _lambda(parameters, _variable("n")))
            _refuses(annotated, "type", "ownership or loan modes differ")

            inferred = _Fixture("InferredLambda")
            inferred.function("Read", _function_type(parameters, _NAT), (),
                              _inferred_lambda(("n",), _variable("n")))
            elaborate(*inferred.response())

            direct = _Fixture("DirectLambda")
            direct.function("Run", _NAT, (), _call(_group(_lambda(parameters, _variable("n"))), _natural(1)))
            _refuses(direct, "type", "call-site argument modifier")

    for modifier in ("out", "owned"):
        unsupported = _Fixture("UncheckedTransfer")
        transfer = _function_type((("n", _modified(modifier, _NAT)),), _NAT)
        unsupported.function("Discard", transfer, (), _inferred_lambda(("n",), _natural(0)))
        _refuses(unsupported, "unsupported", "lambda parameters")

    for mode in ("FnMut", "FnOnce"):
        restricted = _function_type((("n", _NAT),), _NAT, mode=mode)
        forward = _Fixture("Forward")
        forward.function("Keep", restricted, (("f", restricted),), _variable("f"))
        elaborate(*forward.response())
        forward.function("AsFn", plain, (("f", restricted),), _variable("f"))
        _refuses(forward, "type", "call modes differ")


def _stable_dependent_arguments() -> None:
    for index_type in (_NAT, _type("usize"), _BOOL):
        for mode in ("in", "shared_ref"):
            for index in (_type("n"), _variable("n")):
                fixture = _Fixture("DependentArgument")
                payload = _NAT if index_type is _BOOL else _type("Vec", _NAT, _type("index"))
                fixture.alias("Indexed", payload, (("ghost", "index", index_type),))
                fixture.function("Read", _NAT, (
                    ("n", _modified(mode, index_type)), ("value", _type("Indexed", index)),
                ), _natural(0))
                if mode == "in":
                    elaborate(*fixture.response())
                else:
                    _refuses(fixture, "type", "as a dependent type index")


def _speculative_normalization_rollback() -> None:
    elaborator = language._Elaborator(language._SurfaceSyntaxDecoder(b""))
    unknown = elaborator.meta(terms._NAT, {})
    zero, one, two = (terms._term("nat", value=value) for value in range(3))
    addition = terms._apps(terms._constant("+"), unknown, zero)
    left = terms._term("pair", terms._NAT, terms._NAT, unknown, addition)
    right = terms._term("pair", terms._NAT, terms._NAT, one, two)

    ensure(not elaborator._try_unify(left, right), "accepted the inconsistent pair (x, x + 0) = (1, 2)")
    ensure(elaborator.resolve(unknown) == unknown, "failed unification retained a speculative solution")
    ensure(elaborator.whnf(addition) == addition, "rollback retained a reduction from an abandoned solution")

    elaborator.unify(unknown, two)
    ensure(elaborator.whnf(addition) == two, "the new solution did not replace speculative normalization")
    ensure(not elaborator._try_unify(addition, one), "stale normalization established the false equality 2 + 0 = 1")
    ensure(elaborator._try_unify(addition, two), "rollback prevented the true equality 2 + 0 = 2")


def _inferred_binder_import() -> None:
    provider = language._Elaborator(_SurfaceSyntaxDecoder(b""))
    domain = provider.meta(terms._SORT, {})
    variable = provider.fresh(domain)
    provider.unify(domain, terms._NAT)
    identity = provider.complete(terms._term("lam", domain, variable, value=variable.value))

    caller = language._Elaborator(_SurfaceSyntaxDecoder(b""))
    caller.types.update(provider.types)
    expected = terms._term("pi", terms._NAT, terms._NAT, value=variable.value)
    ensure(caller.infer(identity) == expected, "imported lambda retained the provider's inference variable")
    local = caller.meta(terms._SORT, {})
    caller.unify(local, terms._BOOL)
    ensure(caller.infer(identity) == expected, "caller inference changed the imported lambda type")


def _package_scope_and_identity() -> None:
    lib, client = _Fixture("Lib"), _Fixture("Main")
    lib.record("Item", (("Value", _NAT),))
    _import_decl(client, "Lib")
    client.definition("Read", _NAT, (("item", _type("Lib.Item")),), _member(_variable("item"), "Value"))
    modules = [client.response(), lib.response()]
    scopes = {"Lib": terms.PackageScope("a" * 64, frozenset({"Lib"})),
              "Main": terms.PackageScope("b" * 64, frozenset({"Lib", "Main"}))}
    first = elaborate_package(modules, scopes=scopes)["Main"].gallina
    scopes["Lib"] = terms.PackageScope("c" * 64, frozenset({"Lib"}))
    second = elaborate_package(modules, scopes=scopes)["Main"].gallina
    ensure("holdfast_m" + "a" * 64 in first and "holdfast_m" + "c" * 64 in second and "a" * 64 not in second,
           "the compiled import did not carry the supplying package identity")
    scopes["Main"] = terms.PackageScope("b" * 64, frozenset({"Main"}))
    with raises(HoldFastError, msg="locked compiler accepted an undeclared package import") as raised:
        elaborate_package(modules, scopes=scopes)
    ensure("no declared dependency on 'Lib'" in raised.exception.message, "wrong package visibility refusal")


def cases() -> list[Case]:
    return [Case("locked-package-import-scope-and-nominal-identity", _package_scope_and_identity),
            Case("resolved-lambda-binder-survives-module-import", _inferred_binder_import),
            Case("qualified-import-default-in-mathematical-package-edition", _package_edition_imports),
            Case("upgrade-replay-against-unchanged-dependent-clients", _upgrade_client_replay),
            Case("selective-imports-and-renamed-constructors", _selective_imports),
            Case("constructor-case-and-redundant-patterns", _constructor_spelling_and_shadowed_patterns),
            Case("fresh-polymorphism-and-higher-order-inference", _polymorphism_and_higher_order),
            Case("generic-application-and-mathematical-body-source-binding", _generic_application_source_binding),
            Case("canonical-named-dependent-call-term-agreement", _canonical_named_call_terms),
            Case("required-static-values-and-dependent-indices", _required_static_constants),
            Case("static-dependencies-types-and-numeric-bounds", _static_dependency_refusals),
            Case("source-nullary-versus-explicit-Unit-arities", _source_callable_arities),
            Case("constant-complete-source-protocol", _constant_source_protocol),
            Case("lexical-edges-and-hidden-runtime-binding-refusals", _lexical_boundaries_and_hidden_bindings),
            Case("named-call-interface-order-and-semantic-refusals", _named_call_refusals),
            Case("named-argument-complete-source-protocol", _named_argument_source_protocol),
            Case("concise-lambdas-and-expression-bodies", _concise_lambdas_and_expression_bodies),
            Case("ergonomic-source-token-coverage", _ergonomic_source_token_coverage),
            Case("dependent-vectors-and-finite-indices", _dependent_vectors_and_indices),
            Case("stable-dependent-arguments", _stable_dependent_arguments),
            Case("callbacks-preserve-call-and-parameter-modes", _callback_modes),
            Case("first-class-proofs-and-false-neighbors", _proof_values_and_false_neighbors),
            Case("predicative-universes-and-rigid-scope", _universes_and_scope),
            Case("occurs-and-unresolved-inference", _occurs_and_unresolved_inference),
            Case("definitional-reduction-without-arithmetic-assumptions", _definitional_conversion),
            Case("speculative-normalization-rollback", _speculative_normalization_rollback),
            Case("products-and-concrete-dependent-lookup", _products_and_lookup_computation),
            Case("strict-surface-schema-and-source-binding", _strict_protocol),
            Case("malformed-role-containers", _malformed_role_containers),
            Case("contextual-named-holes-and-package-refusal", _contextual_holes),
            Case("holes-unsupported-forms-and-hygiene", _holes_unsupported_and_hygiene),
            Case("bounded-source-and-syntax", _source_limits),
            Case("inference-reduction-and-output-budgets", _elaboration_budgets),
            Case("pattern-matching-and-product-destructuring", _pattern_matching_and_destructuring),
            Case("pattern-matching-refusals-and-protocol", _pattern_matching_refusals_and_protocol),
            Case("raw-strings-and-checked-formatting", _raw_strings_and_checked_formatting),
            Case("frozen-static-vectors-text-and-nested-slot-budget", _frozen_static_tables),
            Case("records-properties-updates-guards-and-expressions", _records_properties_updates_guards_and_expressions),
            Case("tagged-union-declarations-and-elimination", _union_declarations_and_elimination),
            Case("structural-recursion-and-decreases-contracts", _structural_recursion_and_decreases),
            Case("inductive-proofs-and-equational-rewriting", _inductive_proofs_and_equational_rewriting),
            Case("dependent-records-and-existential-propositions", _dependent_records_and_existential_propositions),
            Case("early-return-propagation-for-option-and-result", _early_return_propagation),
            Case("short-circuit-option-and-result-propagation", _short_circuit_propagation),
            Case("pattern-bindings-across-positive-conjunctions", _pattern_conjunctions),
            Case("pattern-guard-conditional-loan-updates", _pattern_guard_mutation),
            Case("propagation-preserves-explicit-evaluation-order", _propagation_evaluation_order),
            Case("unbounded-mathematical-natural-parameters", _unbounded_naturals),
            Case("natural-arithmetic-safety-preconditions-and-saturation", _partial_natural_arithmetic),
            Case("represented-integers-preconditions-and-conversions", _represented_integers_and_conversions),
            Case("signed-offset-cancellation-preserves-ordinary-overflow", _signed_offset_cancellation),
            Case("pure-sequences-and-model-reasoning", _pure_sequences_and_model_reasoning),
            Case("mutable-locals-assignments-and-bounded-loops", _mutable_locals_assignments_and_bounded_loops),
            Case("record-invariants-and-selective-lifting", _record_invariants_and_selective_lifting),
            Case("mandatory-result-use", _mandatory_result_use),
            Case("span-writeback-and-copy-preserve-current-bytes", _span_writeback_and_copy),
            Case("slots-keep-read-and-write-authority-and-live-model-evidence-separate", _slot_predicates_preserve_authority),
            Case("vacant-slots-and-two-step-relocation", _vacant_slots_and_two_step_relocation),
            Case("slot-receiver-write-and-transfer-identity", _slot_receiver_write_and_transfer_identity),
            Case("characters-conversions-patterns-and-formatting", _characters_conversions_patterns_and_formatting),
            Case("structural-equality-and-seq-contains", _structural_equality_and_seq_contains),
            Case("postfix-indexing-and-indexed-assignment", _postfix_indexing_and_indexed_assignment),
            Case("nested element and field write permissions", _nested_assignment_permissions),
            Case("bounded-while-loops-and-decreases-contracts", _bounded_while_loops_and_decreases_contracts),
            Case("proof-blocks-requires-and-multi-ensures", _proof_blocks_requires_and_multi_ensures),
            Case("record-member-methods-and-contracts", _record_member_methods_and_contracts),
            Case("out-loan-parameters-and-initialization-tracking", _out_loan_parameters_and_initialization_tracking),
            Case("interfaces-nonoverlapping-impls-and-where-constraints", _interfaces_nonoverlapping_impls_and_where_constraints),
            Case("interface-dispatch-ambiguity-is-independent-of-order", _interface_dispatch_ambiguity),
            Case("interface-legacy-calls-and-wrong-bounds-refused", _interface_legacy_calls_and_wrong_bounds),
            Case("interface-call-cannot-copy-generic-values", _interface_copy_of_unconstrained_receiver),
            Case("interface-dispatch-qualification-and-arity-selection", _interface_dispatch_qualification_and_arities),
            Case("imported-interface-aliases-share-one-dispatch-identity", _imported_interface_aliases),
            Case("callable-member-receiver-once-and-fatal-failures", _callable_member_receiver_and_failures),
            Case("qualified-imports", _qualified_imports),
            Case("imported-executable-bodies-are-opaque", _imported_execution_is_opaque),
            Case("module-private-identity", _module_private_identity),
            Case("multi-module-imports-and-visibility", _multi_module_imports_and_visibility),
            Case("source-bound-borrows-and-constructive-postconditions", _source_bound_borrows_and_constructive_postconditions),
            Case("explicit-transfer-for-owned-aggregate-bindings", _owned_aggregate_copy),
            Case("writeback-to-evaluated-indices", _indexed_call_writeback),
            Case("restoration-through-lender-bound-projections", _restoration_projection_identity),
            Case("private-direct-helper-effects", _private_helper_effect_inference),
            Case("transient-writes-and-transitive-footprints", _transient_write_effects),
            Case("exact-call-modes-and-projected-writeback", _call_modes_and_field_writeback),
            Case("consuming-ownership-general-loans-and-closed-effects", _consuming_ownership_general_loans_and_closed_effects)]
