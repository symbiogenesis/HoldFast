# SPDX-License-Identifier: Apache-2.0
"""Contextual syntax and linear exits for bounded ownership loops."""

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    mathematical_authoring,
    ownership_loops,
    ownership_trial,
    parser,
    surface_syntax,
)

SOURCE = (TOOLS / "tests" / "fixtures" / "ownership-loops.hf").read_bytes()


def _contextual_syntax() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        sample = SOURCE.replace(b"left = limit)", b"left = limit,)").replace(
            b"loop (Job", b"loop/* typed */ ( Job"
        ).replace(
            b"if (left == 0", b"Worker.recur(current); if (left == 0"
        ) + b"\npublic Unit Other(Job x){loop(x);while(true){recur(x);break;}}\n"
        formatted = mathematical_authoring.format_syntax(compiled, sample)
        ensure(b"loop /* typed */ (Job" in formatted and b"loop(x);" in formatted, "loop spacing")
        ensure(b"Worker.recur(current);" in formatted, "qualified recur call")
        ensure(mathematical_authoring.format_syntax(compiled, formatted) == formatted, "idempotence")
        tree = parser.parse_source(compiled, formatted, surface=True)
        kinds: dict[str, list[bytes]] = {}
        for item in surface_syntax.nodes(tree):
            span = item["span"]
            if not isinstance(span, list) or not isinstance(span[0], int) or not isinstance(span[1], int):
                raise TypeError(f"invalid byte span {span}")
            kinds.setdefault(str(item["kind"]), []).append(formatted[span[0]:span[1]])
        ensure(len(kinds["ownership_loop"]) == 2 and len(kinds["loop_binding"]) == 4, "header roles")
        ensure(b"left = limit,)" in formatted and b"usize left = limit" in kinds["loop_binding"],
               "header comma must stay outside the binding")
        ensure(kinds["recur"] == [b"recur(move next, left - 1);", b"recur(move restored, left - 1usize);"],
               "ordered repeat steps and spans")
        ensure(kinds["value_break"] == [b"break move current;", b"break Success(move done);",
                                        b"break Retry(error, move restored);"], "value break spans")
        ensure({b"loop(x)", b"recur(x)", b"Worker.recur(current)"} <= set(kinds["call"]), "call roles")
        ensure(kinds["break"] == [b"break;"], "ordinary break is unchanged")
        pure = b"module Context; public Nat loop(Nat recur) { return recur; }"
        ensure(parser.parse_source(compiled, pure)["schema"] == 1, "pure names remain ordinary")
        for before, after in (
            (b"Job current =", b"Job current"),
            (b"left = limit)", b"left = limit,,)"),
            (b"decreases left", b""),
            (b"invariant left <= limit", b""),
            (b"move next, left - 1", b""),
            (b"move next, left - 1", b"current: move next, left - 1"),
        ):
            with raises(HoldFastError) as refusal:
                parser.parse_source(compiled, SOURCE.replace(before, after, 1), surface=True)
            ensure(refusal.exception.kind == "syntax", f"unexpected refusal for {before!r}")


def _transfers() -> None:
    with parser.cached_build(TOOLS.parent) as compiled:
        emitted = ownership_loops.lower(compiled, SOURCE)
        trailing = SOURCE.replace(b"left = limit)", b"left = limit,)").replace(b"left - 1);", b"left - 1,);")
        ensure(ownership_loops.lower(compiled, trailing).c_source == emitted.c_source,
               "trailing commas changed ownership transfers")
        ensure(len(emitted.transfers) == 12, "missing owner transfer or restoration")
        ensure([t["borrow"] for t in emitted.transfers if "borrow" in t] == ["current", "slot"],
               "job and slot loans must end before their branches")
        renamed = SOURCE.replace(b"restored", b"available").replace(
            b"invariant 0usize < left && left <= attempts",
            b"invariant Positive: 0usize < left invariant Remaining: left <= attempts",
        )
        renamed_result = ownership_loops.lower(compiled, renamed)
        ensure(renamed_result.c_source == emitted.c_source, "tracked binders and labels must erase")
        ensure(any(t.get("from") == "available" for t in renamed_result.transfers), "lost transfer identity")
        direct = SOURCE.replace(b"let next = Advance(move current);", b"").replace(
            b"move next", b"Advance(move current)"
        )
        ensure(ownership_loops.lower(compiled, direct).c_source == emitted.c_source,
               "direct transfer must evaluate the call once without another owner slot")
        conflict = direct.replace(b"recur(Advance(move current), left - 1);",
                                  b"let loan = in current; let aliasView = loan; "
                                  b"recur(Advance(move current), Size(in aliasView));")
        with raises(HoldFastError) as refused:
            ownership_loops.lower(compiled, conflict)
        err = refused.exception
        ensure(err.source_span is not None and conflict[slice(*err.source_span)] == b"move current"
               and [conflict[a:b] for a, b in err.related_spans] == [b"in current", b"aliasView"],
               f"expected the move, captured loan origin and last demand: {err.message}")
        for before, after, reason in (
            (b"move initial", b"initial", "unique live Job"),
            (b"usize left = limit", b"usize current = limit", "distinct"),
            (b"usize left = limit", b"usize left = current", "outer scope"),
            (b"Job current", b"usize current", "declaration order"),
            (b"decreases left", b"decreases limit", "measure"),
            (b"left <= limit", b"left < limit", "invariant"),
            (b"left == 0", b"left == 1", "underflow"),
            (b"Done(in current)", b"Done(move current)", "borrows"),
            (b"recur(move next, left - 1);", b"", "fallthrough"),
            (b"move next, left - 1", b"move next", "one argument per binder"),
            (b"move next, left - 1", b"move next, left", "strictly decrease"),
            (b"move next, left - 1", b"move next, left - 2", "strictly decrease"),
            (b"move next, left - 1", b"move next, Step(left)?", "unaccounted"),
            (b"move next", b"ref next", "loan cannot escape"),
            (b"move next", b"move current", "unique live Job"),
            (b"break move current;", b"break;", "jump omits"),
            (b"break move current;", b"continue;", "jump omits"),
            (b"break move current;", b"return ();", "jump omits"),
            (b"break move current;", b"while (true) { break move current; }", "jump target"),
            (b"break move current;", b"using let borrowed = View(in current); break move current;", "cleanup"),
            (b"break move current;", b"open (current) lifts Ready { break move current; }", "open invariant"),
            (b"attempts > 0usize", b"attempts >= 0usize", "positive attempts"),
            (b"writes(slot)", b"reads(slot)", "writes"),
            (b"TryPublish(ref slot", b"TryPublish(in slot", "exclusive"),
            (b"PublishPermit<id,", b"PublishPermit<other,", "signature"),
            (b"Success(move done)", b"Success(move current)", "unique live Published"),
            (b"Retry(error, move restored)", b"Retry(error)", "linear transfer"),
            (b"left == 1usize", b"left == 0usize", "underflow"),
            (b"left == 1usize", b"restored == restored", "invariant"),
            (b"move restored, left - 1usize", b"move restored, move restored", "earlier argument"),
            (b"move restored, left - 1usize", b"move restored, Check()?", "unaccounted"),
        ):
            with raises(HoldFastError) as refusal:
                ownership_loops.lower(compiled, SOURCE.replace(before, after, 1))
            error = refusal.exception
            ensure(error.kind == "ownership" and reason in error.message and error.source_span is not None,
                   f"wrong refusal for {after!r}: {error.kind} {error.message}")
            if reason in {"unaccounted", "earlier argument"}:
                ensure(len(error.related_spans) == 1, "must identify the preceding move")


def _replay() -> None:
    report = ownership_trial.qualify(TOOLS.parent)
    ensure(report["axioms"] == [] and report["execution"] is not None, "replay must include audited laws and C")
    code = str(report["c_source"])
    ensure("permit" not in code.lower() and "current" not in code and code.count("for (;;)") == 2,
           "tracked permission, extra owner or missing back edge")
    baseline = (TOOLS / "tests" / "fixtures" / "ownership-baseline.c").read_bytes()
    for before, after in (
        ("left == 0 || Done(job)", "Done(job) || left == 0"),
        ("if (result.success) return result;", "if (result.success) (void)TryPublish(slot);"),
        ("if (left == 1) return result;", "if (left == 1) return (Result){0, 0};"),
        ("Result result = TryPublish(slot);", "Result result = TryPublish(slot); slot->frame = 0;"),
        # Preserve call order, final values and frame while changing an operand at the call.
        ("job = Advance(job);", "job = Advance(job + 1) - 1;"),
        ("Result result = TryPublish(slot);",
         "if (slot->failures) { ++slot->failures; } Result result = TryPublish(slot); "
         "if (!result.success) { --slot->failures; --result.error; }"),
        ("Result result = TryPublish(slot);",
         "slot->frame ^= 1; Result result = TryPublish(slot); slot->frame ^= 1;"),
    ):
        with raises(ValueError) as refusal:
            ownership_trial.replay_c(code.replace(before, after), baseline)
        ensure("./compare exited" in str(refusal.exception), "fault should compile and fail observation")


def cases() -> list[Case]:
    return [
        Case("Contextual ownership loop syntax and layout", _contextual_syntax, lane="toolchain"),
        Case("Linear loop transfers, effects, exits and progress", _transfers, lane="toolchain"),
        Case("Ownership loop induction, erasure and C11 trace controls", _replay, lane="toolchain"),
    ]
