# SPDX-License-Identifier: Apache-2.0
"""Check composition, cache inputs and cross-domain behavior of the mathematical elaborator."""

from tests.harness import Case, ensure, raises
from tests.test_holdfast_elaborate import (
    Form,
    _assign_stmt,
    _binary,
    _block_stmts,
    _call,
    _contract,
    _Fixture,
    _foreach_range,
    _if_stmt,
    _int_lit,
    _member,
    _return_stmt,
    _type,
    _var_stmt,
    _variable,
)
from toolchain.ast import HoldFastError
from toolchain.elaborate import FRONTEND_SOURCES, _Elaborator, elaborate


def _operation_owners() -> None:
    """Every contributing module invalidates caches. Unrelated bases cannot shadow operations."""
    owners: dict[str, type] = {}
    for component in _Elaborator.__mro__:
        if component is object:
            continue
        source = component.__module__.removeprefix("toolchain.").replace(".", "/") + ".py"
        ensure(FRONTEND_SOURCES.count(source) == 1, f"expected one compiler fingerprint input for {source}")
        for name in vars(component):
            if name.startswith("__"):
                continue
            owner = owners.setdefault(name, component)
            ensure(issubclass(owner, component),
                   f"{owner.__name__} shadows {component.__name__}.{name} by inheritance order")


def _counter(*, loop: bool, valid: bool) -> _Fixture:
    fixture = _Fixture("Joined")
    fixture.record("Counter", (("Count", _type("usize")),))
    count = _member(_variable("counter"), "Count")
    zero, one = _int_lit("0", "usize"), _int_lit("1", "usize")

    def step(index: Form) -> Form:
        return _if_stmt(_binary("!=", index, one), _block_stmts(_assign_stmt(count, "+=", one)))

    if loop:
        updates = (_foreach_range("i", zero, _int_lit("3", "usize"), (step(_variable("i")),)),)
    else:
        updates = tuple(step(_int_lit(str(index), "usize")) for index in range(3))
    fixture.function(
        "Advance", _type("usize"), (),
        _block_stmts(
            _var_stmt("counter", _call("Counter", zero)),
            *updates,
            _return_stmt(_binary("/", count, one if valid else zero)),
        ),
        block=True,
        contracts=(_contract("ensures", _binary("==", _variable("result"), _int_lit("2", "usize"))),),
    )
    return fixture


def _loop_and_unrolled_body() -> None:
    outputs = []
    for loop in (True, False):
        checked = elaborate(*_counter(loop=loop, valid=True).response())
        ensure(checked.source_sha256 in checked.gallina, "lost the exact source binding")
        ensure("Axiom holdfast_solver" not in checked.gallina, "unexpected solver trust for a closed loop")
        ensure(set(checked.integer_operations.values()) == {("+", "usize"), ("/", "usize")},
               "record write or division lost its checked representation")
        outputs.append((checked.gallina.replace(checked.source_sha256, "", 1), checked.runtime.signatures))
    ensure(outputs[0] == outputs[1], "unrolling a fixed loop changed its Gallina or runtime interface")

    for loop in (True, False):
        fixture = _counter(loop=loop, valid=False)
        with raises(HoldFastError) as caught:
            elaborate(*fixture.response())
        error = caught.exception
        lines = fixture.text.splitlines()
        expected = (len(lines), lines[-1].index("counter.Count /") + 1)
        ensure((error.line, error.column) == expected and error.kind == "type"
               and "proved nonzero divisor" in error.message, f"lost the division refusal at {expected}: {error}")


def cases() -> list[Case]:
    return [
        Case("elaboration-operation-ownership-and-fingerprints", _operation_owners),
        Case("loop-and-unrolled-record-updates-preserve-output-and-refusal", _loop_and_unrolled_body),
    ]
