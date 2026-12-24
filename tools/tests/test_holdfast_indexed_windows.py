# SPDX-License-Identifier: Apache-2.0
"""Replay [paired windows](../../docs/language/indexed-windows.md) and challenge the public evidence."""

from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import HoldFastError, commands, indexed_windows, parser
from toolchain.cli import holdfast_borrow_compare as compare
from toolchain.elaborate import _Elaborator
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.elaborate_types import (
    _INT_SPECS,
    _U8,
    _app,
    _apps,
    _Binding,
    _constant,
    _int_term,
    _RecordField,
    _RecordInfo,
)
from toolchain.indexed_windows import Window, check_write, infer

INDEPENDENT_CASES = True


def _projection_probe(offset: int, *, forward: bool = False, known: bool = True) -> None:
    elab = _Elaborator(_SurfaceSyntaxDecoder(b""))
    span = _app(_constant("Span"), _U8)
    owner = elab.fresh(span)
    field = _RecordField("First", elab.fresh(span), span, "first", readonly_span=True)
    ctor = _Binding(_constant("MakePair"), span)
    elab.record_projections["first"] = (_RecordInfo("Pair", "Pair", "MakePair", ctor, (), (field,), {}), 0)
    elab.sealed_bodies.add("pick")
    spec = _INT_SPECS["usize"]
    elab.returned_span_fields["pick"] = ("first",)
    if known:
        elab.returned_span_slices["pick", "first"] = (1, 0, _int_term(spec, 0), _int_term(spec, 2))
    value = _app(_constant("pick"), owner)
    updated = _apps(_constant("Span_Write"), _U8, owner, _int_term(spec, offset), _int_term(_INT_SPECS["u8"], 1))
    elab.in_executable_function = True
    elab.ref_parameters.add(cast("int", owner.value))
    elab.entry_env["owner"] = _Binding(owner, span)
    current = {"owner": _Binding(updated, span)}
    if forward:
        elab._check_span_view_use(value, current, {}, use="return")
    else:
        elab._check_span_view_use(_app(_constant("first"), value), current, {}, use="read")


def _public() -> None:
    _projection_probe(2)
    _projection_probe(2, forward=True)
    with raises(HoldFastError) as forwarded:
        _projection_probe(1, forward=True)
    ensure("returned slice is disjoint" in forwarded.exception.message, str(forwarded.exception))
    with raises(HoldFastError) as unknown:
        _projection_probe(2, known=False)
    ensure("Span view read is disjoint" in unknown.exception.message, str(unknown.exception))
    with raises(HoldFastError) as refusal:
        _projection_probe(0)
    ensure("Span view read is disjoint" in refusal.exception.message, str(refusal.exception))
    pair = Window(0, 2, 1), Window(4, 4, 2)
    plan = infer(pair, (1, 0))
    ensure(plan.writable == ((2, 3), (2, 3, 4, 5, 6, 7), tuple(range(8))), "wrong right-first schedule")
    for offset in (0, 1, 4, 7, -1, 8):
        with raises(ValueError):
            check_write(pair, plan, 0, offset)
    check_write(pair, plan, 1, 7)
    with raises(ValueError):
        check_write(pair, replace(plan, writable=(tuple(range(8)),)), 0, 0)
    with raises(ValueError):
        check_write((pair[0], replace(pair[1], index_uses=1)), plan, 0, 2)
    with raises(ValueError):
        infer(pair, (1, 1))
    for view in (Window(1, 2, 1), Window(4, 5, 2), Window(4, 0, 2), Window(4, 4, 0)):
        with raises(ValueError):
            infer((pair[0], view), (0, 1))
    command = commands.BY_NAME["holdfast-borrow-compare"]
    options = compare._argument_parser()
    for preferred, alias, requires_guest in (
        (["--indexed-windows-holdfast"], ["--windows"], True),
        (["--indexed-windows-ante", "checkout"], ["--windows-ante", "checkout"], True),
        (["--indexed-windows-ante=checkout"], ["--windows-ante=checkout"], True),
        (["--indexed-windows-rust"], ["--windows-rust"], False),
        (["--loan-joins", "5"], ["--mfdd", "5"], False),
        (["--loan-origins"], ["--research-origins"], False),
    ):
        ensure(options.parse_args(preferred) == options.parse_args(alias), f"option mismatch for {preferred}")
        for invocation in (preferred, alias):
            ensure(command.guest_only(invocation) == requires_guest, f"incorrect dispatch for {invocation}")
    rust = (TOOLS / "tests/fixtures/indexed_windows.rs").read_text(encoding="utf-8")
    for trial in compare.window_trials("default"):
        for _, marker in trial.expected:
            compare._marker_line(rust, marker)


def _controls() -> None:
    source = (TOOLS / "tests/fixtures/window-provider.hf").read_text(encoding="utf-8")
    client = (TOOLS / "tests/fixtures/window-client.hf").read_text(encoding="utf-8")
    root = TOOLS.parent
    with TemporaryDirectory() as tmp, parser.cached_build(root) as compiled:
        work = Path(tmp)
        direct = (TOOLS / "tests/fixtures/window-consume.hf").read_text(encoding="utf-8")
        prefix, reverse = direct.split("public byte Reverse")
        for order, caller, released, live in (
            ("first", prefix, 0, 4),
            ("second", prefix.split("public byte Consume")[0] + "public byte Reverse" + reverse, 4, 0),
        ):
            indexed_windows._build(root, compiled, work / order, source, caller)
            invalid = caller.replace(f"owner[{released}usize]", f"owner[{live}usize]")
            with raises(HoldFastError) as premature:
                indexed_windows._build(root, compiled, work / f"{order}-premature", source, invalid)
            ensure("Span view read is disjoint" in premature.exception.message, str(premature.exception))
            for offset in (0, 1, 3, 4, 5, 6):
                invalid = caller.replace("owner[2usize]", f"owner[{offset}usize]")
                with raises(HoldFastError) as refusal:
                    indexed_windows._build(root, compiled, work / f"{order}-{offset}", source, invalid)
                ensure("Span view read is disjoint" in refusal.exception.message, str(refusal.exception))
        for name, changed in (
            ("literal", client.replace("(2 + 2)", "4")),
            ("wrong", client.replace("(2 + 2)", "(2 + 3)")),
            ("unused", client.replace("values @ NatExact(1)", "values @ NatExact(0)")),
        ):
            with raises(HoldFastError) as failure:
                indexed_windows._build(root, compiled, work / name, source, changed)
            ensure("fails exact computation demand" in failure.exception.message,
                   f"wrong graded refusal for {name}: {failure.exception}")
        swapped = source.replace("Windows(in a, in b)", "Windows(in b, in a)")
        # Release bytes in the swapped order so the independent proof sees the wrong provider.
        consumers = direct.split("public byte Consume")[1].replace("owner[0usize]", "owner[TEMP]")
        consumers = consumers.replace("owner[4usize]", "owner[0usize]").replace("owner[TEMP]", "owner[4usize]")
        _, path, outputs = indexed_windows._build(
            root, compiled, work / "swapped", swapped, client + "\npublic byte Consume" + consumers,
        )
        pair = indexed_windows._project(root, path, outputs["Windows.Provider"])
        with raises(RuntimeError) as rejection:
            indexed_windows._verify(root, outputs, pair)
        ensure("WindowsBinding.v" in str(rejection.exception) and "Unable to unify" in str(rejection.exception),
               f"wrong projection refusal: {rejection.exception}")


def _packages() -> None:
    replay = indexed_windows.replay(TOOLS.parent)
    callers = set()
    for name in ("development", "boundary"):
        results = cast("dict[str, dict[str, object]]", replay[name])
        for variant in ("original", "alias", "index"):
            result = results[variant]
            callers.add(cast("dict[str, str]", result["sources"])["Windows.Client"])
            proof = cast("dict[str, object]", result["kernel"])
            ensure(proof["axioms"] == [] and len(cast("list[str]", proof["theorems"])) == 22,
                   f"wrong kernel replay: {proof}")
            native = cast("dict[str, object]", result["native"])
            ensure(native["descriptor_bytes"] == 16 and native["gap_alias_detected"] is True, "wrong host layout")
            orders = cast("list[dict[str, object]]", result["orders"])
            ensure([(order["accepted"], order["refused"]) for order in orders] == [(14, 16), (16, 14)],
                   "wrong per-order matrix")
    ensure(len(callers) == 1, "expected one unchanged caller")


def cases() -> list[Case]:
    return [
        Case("public window schedule and stale evidence", _public, lane="any"),
        Case("locked vector and swapped provider refusals", _controls, lane="toolchain"),
        Case("window provider, observer, restoration and C11", _packages, lane="toolchain"),
    ]
