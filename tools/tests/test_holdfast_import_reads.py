# SPDX-License-Identifier: Apache-2.0
"""Compare dependency edits in a diagnostic session against complete fresh elaborations."""

from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from tests.test_holdfast_elaborate import (
    _NAT,
    _assert,
    _binary,
    _boolean,
    _call,
    _contract,
    _Fixture,
    _import_decl,
    _member,
    _natural,
    _type,
    _variable,
)
from toolchain import elaborate, import_reads, rocq_cache
from toolchain.ast import HoldFastError
from toolchain.diagnostic_session import DiagnosticSession, SearchBudget
from toolchain.elaborate_types import CheckedElaboration, Node
from toolchain.import_reads import ClientRun, Read, Revision


def _check(modules: list[_Fixture], previous: Revision | None, *, reused: bool = False,
           profile: int = 1) -> tuple[Revision, CheckedElaboration]:
    inputs = [module.response() for module in modules]
    cold = elaborate.elaborate_package(inputs)
    client = ClientRun("Client", profile, previous)
    declarations = []
    original = elaborate._Elaborator.declaration

    def record(checker: elaborate._Elaborator, node: Node) -> None:
        if checker.module_name == "Client":
            declarations.append(node["kind"])
        original(checker, node)

    with patch.object(elaborate._Elaborator, "declaration", record):
        warm = elaborate.elaborate_package(inputs, _client=client)
    ensure(warm == cold, "changed import produced stale Gallina or client inspection facts")
    revision = client.revision
    if revision is None:
        raise AssertionError("client read set not retained")
    ensure((revision is previous) == reused and (declarations == ["import"]) == reused,
           f"expected client reuse {reused}, checked {declarations}, reads {revision.reads}")
    return revision, warm["Client"]


def _refusal(modules: list[_Fixture], previous: Revision | None, fragment: str, *,
             output_limit: int | None = None) -> None:
    inputs = [module.response() for module in modules]
    client = ClientRun("Client", 1, previous)
    errors = []
    for run in (None, client):
        with raises(HoldFastError, msg="invalid dependency edit passed") as raised:
            elaborate.elaborate_package(inputs, _client=run, output_limit=output_limit)
        error = raised.exception
        errors.append((error.kind, error.message, error.line, error.column, error.source_module, error.source_bytes))
    ensure(errors[0] == errors[1] and fragment in errors[0][1], f"different diagnostic after dependency edit: {errors}")
    ensure(client.revision is None, "failed elaboration retained a revision")


def _definition(value: int) -> _Fixture:
    provider = _Fixture("Provider")
    provider.definition("Count", _NAT, (("x", _NAT),), _binary("+", _variable("x"), _natural(value)))
    return provider


def _caller() -> _Fixture:
    client = _Fixture("Client")
    _import_decl(client, "Provider", alias="P")
    client.definition("Use", _NAT, (("x", _NAT),), _call(_member(_variable("P"), "Count"), _variable("x")))
    return client


def _signature() -> None:
    client = _caller()
    old, first = _check([_definition(1), client], None)
    ensure(Read("globals", "P.Count", "signature") in old.reads, "missing named signature read")
    _, changed = _check([_definition(2), client], old, reused=True)
    ensure(first.gallina != changed.gallina, "edited provider absent from flattened output")
    _check([_definition(2), client], old, profile=2)
    renamed = _Fixture("Provider")
    renamed.definition("Different", _NAT, (("x", _NAT),), _variable("x"))
    _refusal([renamed, client], old, "Count")
    changed_type = _Fixture("Provider")
    changed_type.definition("Count", _type("bool"), (("x", _NAT),), _boolean(True))
    _refusal([changed_type, client], old, "not definitionally equal")
    changed_contract = _Fixture("Provider")
    changed_contract.definition("Count", _NAT, (("x", _NAT),), _variable("x"),
                                contracts=(_contract("requires", _binary("==", _variable("x"), _natural(1))),))
    _refusal([changed_contract, client], old, "requires")
    executable = _Fixture("Provider")
    executable.function("Count", _NAT, (("x", _NAT),), _variable("x"))
    _check([executable, client], old)
    with patch.object(elaborate, "MAX_OUTPUT_BYTES", len(first.gallina.encode("utf-8"))):
        _refusal([_definition(12345), client], old, "output bound")
    _check([_definition(1), client], old, reused=True)


def _package_budget() -> None:
    client = _caller()
    old, _ = _check([_definition(1), client], None)
    modules = [_definition(2), client]
    inputs = [module.response() for module in modules]
    expected = elaborate.elaborate_package(inputs)
    size = sum(len(output.gallina.encode("utf-8")) for output in expected.values())
    for previous in (old, None):
        _refusal(modules, previous, "combined package Gallina", output_limit=size - 1)
        run = ClientRun("Client", 1, previous)
        checked = elaborate.elaborate_package(inputs, _client=run, output_limit=size)
        ensure(checked == expected and run.revision is None, "package budget permitted client caching")


def _transitive_body() -> None:
    bridge = _Fixture("Bridge")
    _import_decl(bridge, "Provider", items=(("Count", "Read"),))
    bridge.definition("Zero", _NAT, (), _call("Read", _natural(0)))
    client = _Fixture("Client")
    _import_decl(client, "Bridge")
    law = _binary("==", _call(_member(_variable("Bridge"), "Zero")), _natural(1))
    client.theorem("Check", (), law, _assert(law))
    old, _ = _check([_definition(1), bridge, client], None)
    ensure(any(read.access == "body" and read.key.endswith("_Count") for read in old.reads),
           "transitive proof reduction did not read the provider body")
    _refusal([_definition(2), bridge, client], old, "assertion")
    _check([_definition(1), bridge, client], old, reused=True)


def _negative() -> None:
    def provider(name: str, visibility: str = "public") -> _Fixture:
        result = _Fixture("Provider")
        result.write("\n")
        start = result.offset
        result.write(f"{visibility} const ")
        annotation = _NAT(result)
        result.write(" ")
        binding = result.name(name)
        result.write(" = ")
        initializer = _natural(1)(result)
        result.write(";")
        result.declarations.append(result.node("constant", start, name=binding, type=annotation,
                                               value=initializer, modifiers=[visibility]))
        return result

    client = _Fixture("Client")
    _import_decl(client, "Provider", alias="P")
    client.record("Pair", (("Value", _NAT),))
    client.definition("Get", _NAT, (("P", _type("Pair")),), _member(_variable("P"), "Value"))
    old, _ = _check([provider("Other"), client], None)
    ensure(Read("globals", "P.Value", "missing") in old.reads, "shadowed receiver missed a negative lookup")
    ensure(Read("inaccessible_private_symbols", "P.Value", "missing") in old.reads,
           "accessibility test missed a negative lookup")
    _check([provider("Ignored"), client], old, reused=True)
    _refusal([provider("Value", "private"), client], old, "cannot access private")
    changed, _ = _check([provider("Value"), client], old)
    ensure(Read("globals", "P.Value", "signature") in changed.reads, "new binding did not replace the miss")
    _check([provider("Other"), client], changed)


def _session() -> None:
    session = DiagnosticSession()
    source = b"module Client; import Provider as P; public definition Nat Read(Nat x) => P.Count(x);"
    initial = b"module Provider; public definition Nat Count(Nat x) => x + 1;"
    changed = initial.replace(b"+ 1", b"+ 2")
    session.update_document(source, dependencies={"Provider": initial})
    baseline = session.check_current(TOOLS.parent)
    old = session._client_revision
    ensure(baseline.status == "discharged" and len(baseline.certificates) == 1, "baseline omitted the client proof")
    ensure(old is not None or rocq_cache.cache_disabled(), "successful client revision lost")
    session.update_document(source, dependencies={"Provider": changed})
    ensure(session.status == "stale-withdrawn", "old acceptance survived a provider edit")
    result = session.check_current(TOOLS.parent)
    ensure(session._client_revision is old, "signature-preserving body edit re-elaborated the client")
    fresh = DiagnosticSession()
    fresh.update_document(source, dependencies={"Provider": changed})
    current = fresh.check_current(TOOLS.parent)
    ensure(result.status == "discharged" and result.certificates == current.certificates
           and result.certificates[0].gallina_unit != baseline.certificates[0].gallina_unit
           and result.rediscovered_count == 2 and result.replayed_count == 0,
           "the fresh kernel verdict or new dependency binding did not reach the diagnostic session")
    session.update_document(source, dependencies={"Provider": changed}, budget=SearchBudget(max_work=0))
    ensure(session.check_current(TOOLS.parent).status == "pending-budget-exhausted",
           "prior success overrode a reduced budget")
    ensure(session._client_revision is old, "a failed check published client state")
    session.update_document(source, dependencies={"Provider": initial}, budget=SearchBudget())
    with rocq_cache.bypass_cache():
        repaired = session.check_current(TOOLS.parent, replay_rocq=False)
    ensure(repaired.status == "discharged" and session._client_revision is None,
           "clean-room replay retained a cached client")


def _upgrade() -> None:
    client = _caller().response()
    baseline = _definition(1).response()
    candidate = _definition(2).response()
    declarations = []
    original = elaborate._Elaborator.declaration

    def record(checker: elaborate._Elaborator, node: Node) -> None:
        if checker.module_name == "Client":
            declarations.append(node["kind"])
        original(checker, node)

    with patch.object(elaborate._Elaborator, "declaration", record):
        report = elaborate.check_client_upgrade(baseline, candidate, [client])
        expected = ["import", "definition", "import"]
        ensure(declarations == ([*expected, "definition"] if rocq_cache.cache_disabled() else expected),
               f"upgrade skipped an import or failed to reuse the client: {declarations}")
        declarations.clear()
        with rocq_cache.bypass_cache():
            cold = elaborate.check_client_upgrade(baseline, candidate, [client])
        ensure(report == cold and declarations == ["import", "definition"] * 2, "upgrade differs from clean replay")
    changed = _Fixture("Provider")
    changed.definition("Count", _type("bool"), (("x", _NAT),), _boolean(False))
    errors = []
    for warm in (False, True):
        with raises(HoldFastError, msg="client upgrade accepted a changed type") as raised:
            if warm:
                elaborate.check_client_upgrade(baseline, changed.response(), [client])
            else:
                with rocq_cache.bypass_cache():
                    elaborate.check_client_upgrade(baseline, changed.response(), [client])
        error = raised.exception
        errors.append((error.kind, error.line, error.column, error.message))
    ensure(errors[0] == errors[1] and "candidate replay" in errors[0][-1], "upgrade refusal differs from clean replay")


def _fallback() -> None:
    modules = [_definition(1), _caller()]
    old, expected = _check(modules, None)
    for limit in ("_MAX_NODES", "_MAX_READS"):
        with patch.object(import_reads, limit, 0):
            client = ClientRun("Client", 1, old)
            checked = elaborate.elaborate_package([module.response() for module in modules], _client=client)
        ensure(checked["Client"] == expected and client.revision is None,
               f"exhausted {limit} published an incomplete read set")
    original = elaborate._Elaborator.declaration

    def enumerate_namespace(checker: elaborate._Elaborator, node: Node) -> None:
        if checker.module_name == "Client" and node["kind"] == "definition":
            ensure("P.Count" in tuple(checker.globals), "enumerated imported table lost a declaration")
        original(checker, node)

    client = ClientRun("Client", 1, None)
    with patch.object(elaborate._Elaborator, "declaration", enumerate_namespace):
        checked = elaborate.elaborate_package([module.response() for module in modules], _client=client)
    ensure(checked["Client"] == expected and client.revision is None, "enumeration retained an incomplete read set")


def cases() -> list[Case]:
    return [
        Case("reuse-signature-and-refresh-flattened-output", _signature),
        Case("aggregate-output-budget-preserves-refusal-location", _package_budget),
        Case("transitive-body-read-in-assertion", _transitive_body),
        Case("miss-added-to-imported-namespace", _negative),
        Case("tracking-overflow-checks-fresh", _fallback),
        Case("client-upgrade-agrees-with-clean-replay", _upgrade),
        Case("diagnostic-session-rechecks-edited-provider-in-kernel", _session, lane="toolchain"),
    ]
