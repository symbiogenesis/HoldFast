# SPDX-License-Identifier: Apache-2.0
"""Independent wider-syntax expectations. Unknown names, duplicate declarations and invalid
resource use still parse.
"""

from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING, cast

from toolchain import MAX_SOURCE_BYTES, HoldFastError
from toolchain.ast import trivia_end
from toolchain.surface_syntax import nodes

__all__ = ("NEGATIVE", "POSITIVE", "Fixture", "qualify")

if TYPE_CHECKING:
    from toolchain.parser import Json


@dataclass(frozen=True)
class Fixture:
    name: str
    source: str
    kinds: tuple[str, ...]


_OPERATOR_LADDER = "1 ==> 2 <==> 3 || 4 && 5 == 6..7 | 8 ^ 9 & 10 + 11 * 12 |> (13)"

POSITIVE: tuple[Fixture, ...] = (
    Fixture("runtime-syntax-conveniences", """// café: check authored UTF-8 byte spans.
module RuntimeSyntax;
record Inner(Nat Count);
record Outer(Inner First, Nat Count);
union Status { Ready; Failed; Complete; }
public bool IsReady(Status value) => value is not Failed;
public Nat StatusCode(Status value) => match (value) { Ready or Complete => 1, Failed => 0 };
public Nat Retry(Event value) => match (value) { {Event.Timeout, RetryAt}(n) or Delay(n) => n };
public Unit Test(out Nat x) { x = 1; }
public Outer Update(Outer input) {
    Test(out let count);
    using (let h = Open()?) { Inspect(in h); }
    return input with { First.Count = count, Count = 2 };
}
""", ("not_pattern", "or_pattern", "grouped_pattern", "out_variable", "using_block", "field_update")),
    Fixture("expressions-patterns-updates-guards-and-properties", """// café: conditional expressions, labeled patterns, updates, guards and properties.
module Ergonomics;
public record Counter<T>(usize Count, usize Limit, owned Buffer<T, Count> Storage)
    invariant Count <= Limit
{
    public usize Remaining => this.Limit - this.Count;
    public ghost Seq<T> Model
        requires Valid(this)
        ensures result.Count == Nat(this.Count)
        => this.Storage.Model;
}
public Nat Clamp(bool bounded, Nat value, Nat limit)
    requires (if (bounded) limit > 0 else true)
    => if (bounded) if (value < limit) value + 1 else limit else value;
public Counter<T> Advance<T>(owned Counter<T> counter, owned Buffer<T, 1usize> replacement)
{
    let transferred = move counter with { Count = 1usize, Storage = move replacement, };
    let chained = transferred with { Count = 1usize } with { Limit = 2usize };
    return chained;
}
public Nat Extract(Option<Delivery> candidate, Nat fallback)
{
    let Some(Accepted(packet: p, receipt: r,)) = candidate else
    {
        return fallback;
    }
    var Accepted(packet: mutablePacket, beta) = Wrap(p, r) else
    {
        return if (candidate is Some(Cancelled(packet: c))) c.Length else fallback;
    }
    let chosen = (if (candidate is Some(_)) p.Length else fallback) + 1;
    let matched = match (candidate)
    {
        Some(Accepted(packet: item, receipt: token)) => item.Length,
        _ => chosen,
    };
    if (candidate is Some(Accepted(packet: observed, receipt: _)))
    {
        return observed.Length + matched;
    }
    return matched;
}
""", ("record", "property", "if_expression", "with_expression", "field_update",
      "labeled_pattern", "let_else", "var_else", "is", "match_expression")),
    Fixture("familiar-generic-calls-and-expression-arms", """// café: token shape fixes every generic application.
module Familiar;
import Core.Types;
alias Count = i32;
alias Qualified = Core.Types.Word;
definition T Identity<T>(T value) => value;
definition Nat Choose(Option<Nat> option) => match (option) {
    Some(value) => Identity<Nat>(value), None => 0,
};
Unit Calls() {
    let genericSingle = Outer(F<A, B>(7));
    let comparisons = Outer(F /* unsuccessful probe */ <
        A, B > 7);
    let ambiguous = f /* comment */ < n > (x);
    let groupedComparison = (f < n) > x;
    let memberCall = Library.F<List<T>, (a < b), 'input, type (T, U),>(x);
    let computedCall = factory()<T>(x);
    let staticMember = Foo<List<T>> /* café */ .Bar;
    let angleValue = Apply(Identity<Nat>, value);
    let standaloneValue = Identity<Nat>;
    let indexed = Values<Nat>[0];
    let propagated = None<Nat>?;
    let patternTest = None<bool> is None;
    let lower = Limit<Nat> < value;
    let atLeast = Limit<bool>>=value;
    let greater = (Limit<Nat>) > value;
    let negative = Outer(F < A, B > -value);
    let hole = Outer(F < A, B > ?choice);
    let bitwise = Outer(F<A, B> & value);
    let groupedBorrow = Outer((F < A), B > &value);
    let format = $"{Identity<Nat>:tag}/{Foo<T>}";
    let nestedValue = Choose<(Identity<T>(value))>(x);
    let typed = Build<type[Family<T>(true)]>(x);
    let Box<type[Family<T>(true)]> annotated = value;
    let callback = (Box<type[Family<T>(true)]> item) => item;
}
""", ("definition", "generic_application", "match_expression", "expression_case", "binary",
      "member", "computed_type", "type_argument", "lifetime")),
    Fixture("bounded-collection-iteration", """// café: modes, type annotations and range compatibility are syntax facts.
module Iteration;
Unit Visit<Source, Target>(ref Target target, in Source source)
    where Source : ISequenceModel<byte>
    where Target : IBoundedIterable<byte>
    requires source.Model.All(x => x > 0)
    requires source.Model.Any(x => x == 1) && source.Model.Contains(1)
    ensures target.Model.Take(1).Skip(0).Slice(0, 1).Count == 1
{
    foreach (let copied in source) { Inspect(copied); }
    foreach (let byte typed in source) invariant Valid(source) { continue; }
    foreach (in borrowed in source) { Inspect(in borrowed); break; }
    foreach (in Core.Byte<byte> shared in source) { Inspect(in shared); }
    foreach (ref selected in target) { Update(ref selected); }
    foreach (ref Core.Byte<byte> exclusive in target)
        invariant Valid(target) decreases Remaining(target)
    {
        foreach (let inner in source) { Inspect(inner); }
        return;
    }
    foreach (let index in 0..target.Length) { continue; }
    foreach (let grouped in ((0..target.Length))) { break; }
    foreach (let usize explicitRange in 0..target.Length) {}
    foreach (ref loanRange in 0..target.Length) {}
    foreach (let invalidCopy in owners) { Consume(move invalidCopy); Consume(move invalidCopy); }
    foreach (ref invalidLoan in sharedSource) { Escape(ref invalidLoan); }
}
""", ("foreach", "foreach_collection", "type_constraint", "contract", "break", "continue", "return", "range", "unary")),
    Fixture("raw-strings-and-checked-formatting", r'''// café: raw strings and buffer-writing format templates keep exact byte spans.
module CheckedFormatting;
public const Span<byte> SingleRaw = """exact "quoted" \raw café""";
public const Span<byte> MultiRaw = """
    VERSION 1
    MODE "STRICT" \raw
    """;
public Result<usize, CapacityError> WriteHeader<ghost Nat capacity>(
    ref TextBuilder<capacity> builder, ref Span<byte> scratch, usize id, byte tag)
    ~> writes(builder), writes(scratch)
{
    let first = builder.Write($"packet[{id}]={{tag:{tag:x2}}}")?;
    let second = scratch.Write(template: $"id={Identity<usize>(id)}")?;
    let matched = match (SingleRaw) {
        """"matched """ \raw"""" => first + second,
        _ => 0usize,
    };
    let invalidStandaloneHeap = $"allocated {id}";
    let invalidReceiverRead = builder.Write($"len={builder.Length}");
    return Ok(matched);
}
''', ("constant", "function", "effects", "call", "propagate", "string",
      "string_pattern", "interpolated_string", "match_expression")),
    Fixture("numeric-separator-values-patterns-and-indices", """// café: retain every authored digit and separator.
module NumericSeparators;
public const usize Capacity = 1_024usize;
public definition Nat Scale(Nat count) => count + 1_000;
public alias Sized = Buffer<byte, 1_024>;
public byte Classify(byte value) => match (value) {
    0b1010_0011byte => 0xA_3u8,
    0xFF_FFu16 => 1_0,
};
""", ("constant", "definition", "alias", "nat", "nat_pattern", "match_expression")),
    Fixture("callable-list-boundaries", """module CallableLists;
public Unit Forms() {
    let noParameters = () => Zero();
    let oneParameter = (single) => single;
    let manyParameters = (left, right) => Pair(left, right);
    let trailingParameter = (last,) => last;
    let noClauses = handle (Empty()) {};
    let oneClause = handle (Single()) { return item => item };
    let manyClauses = handle (Multiple()) {
        Choose(chosen) with k => resume k(chosen), return answer => answer
    };
    let trailingClause = rehandle shallow (Trailing()) { return final => final, };
    let arguments = Apply(/* café */ Input(), label: Nested(inner: value,),);
}
""", ("lambda", "lambda_parameter", "handle", "rehandle", "operation_clause",
      "return_clause", "argument", "resume")),
    Fixture("concise-authoring-syntax", """// caf?: omitted syntax retains exact binder and expression locations.
module Concise;
alias Nested<T,> = Pair<T, List<Nat,>,>;
record Package<T,>(T Value,);
union Decision<T,> { Some(T Value,); None; }
public Nat Increment(Nat value,) => value + 1;
public Nat Checked(Nat value,)
    requires Allowed(value)
    ensures Good(result)
    ~> Inspect(item => item)
    => Increment(value,);
public Nat Grouped(Nat value)
    requires (let copy = value in Good(copy))
    ensures (forall (Nat item) => item == item)
    => value;
public Fn(Nat) -> Nat Build() requires (ready) => (item) => item;
public Unit Use() {
    let identity = item => item;
    let grouped = (value) => value;
    let combine = (left, right,) => left + right;
    let typed = (Nat amount,) => amount;
    let graded = (scoped ref byte slot @ NatExact(1),) => Read(in slot);
    let instance = Build<Nat,>(1,);
    let (owner, receipt) = pair;
    var Some((nested, _),) = candidate;
    match (candidate) {
        Some(payload,) => Consume(payload);
        None => Empty();
        fallback => Inspect(fallback);
    }
}
public Nat OperatorContract() requires (+) => 0;
public Nat ResumeContract() requires resume k(value) => 0;
public Unit StructuralPatterns() {
    let eliminated = match (value) {
        () => 0,
        (left, right) => left,
        (Some(item)) => item,
    };
    let Fn() -> usize ~> Choose score = () => Score();
}
public Unit InvalidMeaning() => move owner;
""", ("lambda", "lambda_parameter", "expression_body", "generic_parameter",
      "generic_application", "binding_pattern", "constructor_pattern", "wildcard_pattern",
      "tuple_pattern", "let_pattern", "var_pattern", "group", "quantifier", "let_expression", "let")),
    Fixture("generic-binders-and-typed-initializers", """// café: generic roles and initializer owners retain original byte spans.
module BinderComposition;
alias Family<T : Type<u>, U, ghost Nat extent, region 'scope, effect E, captures C,
    grade q : NatExact> =
    Fn<region 'call, grade uses : NatExact>(scoped in<'call> T item @ uses) -> Vec<U, extent>
    captures C ~> E with { requires Repeatable(C, uses); };
public Unit Bind<T, ghost Nat n, region 'input, captures Env, grade allowance : NatExact>(
    scoped in<'input> Vec<T, n> input, in Fn(T) -> T captures Env mapper) {
    let Vec<T, n> direct @ NatExact(n) = input;
    let scoped in<'input> Vec<T, n> immutable @ allowance = input;
    var Vec<T, n> mutable @ allowance = direct;
    let computed = let Vec<T, n> chosen @ allowance = direct in chosen;
    let ungraded = let Vec<T, n> plain = direct in plain;
    let inferred = input;
    let Some(payload) = Fetch(input);
}
""", ("alias", "generic_parameter", "function_type", "modified_type", "contract",
      "let", "var", "let_expression", "let_pattern")),
    Fixture("binder-initializer-errors-remain-syntax", """module InvalidBinderMeaning;
alias Bad<ghost Nat duplicate, effect duplicate, captures C, grade q : UnknownDomain> =
    Fn(owned Packet<duplicate> item @ q) -> Packet<duplicate> captures C;
public Unit Invalid<ghost Nat n, grade q : UnknownDomain>(owned Packet<n> owner) {
    let Packet<n> shared @ NatExact(0) = move owner;
    let Packet<n> copied @ q = move owner;
    var FnOnce() -> Packet<n> repeated @ NatExact(2) = () => move owner;
    let escaped = let ghost Nat runtime = Read() in runtime;
}
""", ("generic_parameter", "function_type", "let", "var", "unary", "let_expression")),
    Fixture("explicit-values-loans-and-options", """// café: binding, parameter and absence roles keep original byte spans.
module ExplicitValues;
alias Initializer = Fn<region 'slot>(out<'slot> Nat slot) -> Unit;
public Unit Modes<region 'slot>(Nat value, in Nat read, ref Nat write,
    out<'slot> Nat output, owned Packet packet) {
    let frozen = value;
    let Nat defaultFrozen = value;
    var mutable = value;
    let out<'slot> Nat annotatedOutput = output;
    let callback = (out Nat destination) => Initialize(out destination);
    Apply(value, in read, ref write, out output, move packet);
    let present = Some(Some(value));
    let absent = None;
    let propagated = ReadOption()?;
    let hole = ?proof;
    let words = "null ?? ?. out";
    // null ?? ?. out stay comment text.
}
definition Nat Consume(Option<Option<Nat>> choice) => match (choice) {
    Some(Some(n)) => n,
    Some(None) => 0,
    None => 0,
};
""", ("modified_type", "unary", "let", "var", "lambda",
      "call", "match_expression", "constructor_pattern", "propagate", "hole", "string")),
    Fixture("explicit-pointer-operators", """// café: symbolic prefixes never change operator values.
module PointerOperators;
public Unit Pointers(Ptr<Nat> p, Nat i, Nat n) {
    let address = &p[i];
    let read = *p[i];
    let nested = *&p[i];
    let offset = *(p + n);
    let advance = p + n * 2;
    let difference = p - other;
    let arithmetic = *p * n & mask;
    let bitwise = flags & *p;
    let field = (*p).Value;
    let multiply = (*);
    let conjunction = (&);
    let apply = (*)(2, 3);
    let derived = (&)(p);
    *p = n;
    *p += 1;
    *p &= mask;
    *p |= field;
    *p ^= flags;
}
""", ("unary", "binary", "index", "group", "member", "operator", "call", "assignment")),
    Fixture("explicit-values-errors-remain-syntax", """module ExplicitErrors;
public Unit Invalid(in Nat shared, ref Nat exclusive, out Nat output, owned Packet packet) {
    let frozen = 1;
    let Nat alsoFrozen = 1;
    frozen = 2;
    alsoFrozen += 1;
    let u8 narrow = 300u64;
    let mixed = 1u8 + 2u64;
    let bool truthy = 1;
    let Option<Nat> lifted = 1;
    let Nat extracted = Some(1);
    Apply(shared, exclusive, output, packet);
    Apply(ref shared, in exclusive, ref output, move packet);
    Overlap(ref exclusive, ref exclusive);
    shared = 1;
    SharedCell.Write(ref shared);
    let invalidAddress = &1;
    let invalidRead = *1;
    let uninitialized = output;
    return;
}
definition Nat Partial(Option<Nat> choice) => match (choice) {
    Some(value) => value,
};
""", ("let", "assignment", "unary", "call", "match_expression")),
    Fixture("expression-local-bindings", """// café: expression bindings retain initializer and body scopes separately.
module LocalExpressions;
universe u;
definition Type<u> Family<T : Type<u>>(bool pair) =>
    let chosen = Select<T>(pair) in chosen;
alias Shared = type[let chosen = Family<Nat>(true) in chosen];
definition Type<u> Inject<T : Type<u>>(bool pair) =>
    let chosen = Select<T>(pair) in type type[chosen];
public Nat Read(scoped in<'source> Nat source)
    requires (let amount = Limit(source) in amount <= 10)
    ensures (let expected = old(source) in result == expected)
{
    let result = let borrowed = in source in Inspect(borrowed);
    let annotated = let Nat value @ (let demand = 1 in demand) = 7 in value;
    let inferredGraded = let value @ q = Compute() in value;
    let deconstructed = let Ready((owner, receipt)) = Prepare() in Finish(owner, receipt);
    let product = let (left, right) = Pair() in left + right;
    let grouped = (let value = 1 in value) + 2;
    let applied = (let callable = (+) in callable)(1, 2);
    let projected = (let item = Build() in item).Value;
    let callback = (Nat input) => let doubled = input + input in doubled;
    let matched = match (ready) {
        Ready(loan) => let borrowed = in loan in Inspect(borrowed),
    };
    return let outer = 1 in let inner = outer + 1 in inner;
}
definition Nat Shadow(Nat value) =>
    let value = value in let value = value + 1 in value;
definition Fn(Nat value) -> Nat Callback() =>
    Fn(Nat value) -> Nat with { requires (let valid = Valid(value) in valid); }
    => let copied = value in copied;
""", ("let_expression", "let", "let_pattern", "computed_type", "type_expression", "contract",
      "constructor_pattern", "tuple_pattern", "lambda", "typed_lambda", "match_expression")),
    Fixture("expression-binding-errors-remain-syntax", """module InvalidExpressionBindings;
definition T Duplicate(owned T owner) => let retained = move owner in (owner, retained);
definition T Missing() => let value = value in value;
definition T Refutable() => let Some(value) = None in value;
definition T Dropped(tracked T token) => let value @ 0 = Effectful(move token) in ();
definition in<'local> T Escape() => let owner = Local() in in owner;
""", ("let_expression", "let_pattern", "modified_type", "unary", "tuple", "unit")),
    Fixture("shared-syntax-primitives", """// café: shared forms preserve byte spans and syntax roles.
module SyntaxPrimitives;
alias Product = (Unit, (Core.Value));
alias Generic = Box<type (Unit, (Core.Value))>;
public Unit Compose() {
    let (Unit, (Core.Value)) local = seed;
    let callback = ((Unit, (Core.Value)) input) => input;
    let empty = () => ();
    let values = (0007, 0xAfu8, "café", '\\n', true, false);
    match (token) {
        0007 => return;
        0xAfu8 => return;
        "café" => return;
        '\\n' => return;
        true => return;
        false => return;
    }
}
definition bool Nested() => forall (Nat outer) => exists (Nat inner) => outer == inner;
""", ("tuple_type", "type", "group_type", "let", "lambda", "quantifier",
      "nat", "string", "character", "bool", "nat_pattern", "string_pattern", "character_pattern", "bool_pattern")),
    Fixture("shared-operator-values", """// café: operators retain symbol and expression spans independently.
module SharedOperators;
definition Fn(Nat x, Nat y) -> Nat Addition() => (+);
alias Computed = type[Family((+))];
public Nat Use(Nat left, Nat right) requires Law((+)) {
    let all = ((+), (-), (*), (/), (%), (<), (<=), (>), (>=), (==), (!=),
               (&&), (||), (&), (|), (^), (==>), (<==>), (!), (~));
    let direct = (+)(left, right);
    let projected = (*).Apply(left, right);
    let specialised = (%)<Nat>(left, right);
    let higher = Fold((+), 0, values);
    let callback = (Nat item) => (-)(item);
    let directGeneric = Apply<(+)>();
    let groupedGeneric = Apply<((+))>();
    return direct;
}
domain Arithmetic {
    carrier Nat;
    zero 0;
    one 1;
    add (+);
    mul (*);
    admits (<=);
    interpret Identity;
    laws ArithmeticLaws;
}
""", ("operator", "function_type", "computed_type", "tuple", "member", "generic_application", "lambda", "domain")),
    Fixture("shared-operator-precedence", f"""module OperatorPrecedence;
definition Nat Ladder()
    requires {_OPERATOR_LADDER}
    => {_OPERATOR_LADDER};
definition Nat Additive() => 20 - 6 + 2;
definition Nat Multiplicative() => 24 / 4 % 3 * 2;
definition Nat Disjunction() => 1 || 2 || 3;
definition Nat Conjunction() => 1 && 2 && 3;
definition Nat BitOr() => 1 | 2 | 3;
definition Nat BitXor() => 1 ^ 2 ^ 3;
definition Nat BitAnd() => 1 & 2 & 3;
definition Nat Implication() => 1 ==> 2 ==> 3;
definition Nat Equivalence() => 1 <==> 2 <==> 3;
definition Nat Prefixes() => !~-1;
definition Nat Grouping() => (-1) + (2 + 3);
""", ("binary", "range", "unary", "group")),
    Fixture("recursive-local-patterns", """// caf\u00e9: constructors and groups retain distinct pattern roles.
module LocalPatterns;
public Unit Eliminate() {
    let Some(value) = optional;
    var Ready((owner, receipt)) = outcome;
    let Result.Empty = absent;
    let (Some((nested))) = wrapped;
    let Outer(Inner(deep), (item, ())) = tree;
    let ((grouped)) = source;
    let inferred = optional;
    var mutable @ q = source;
    let sharedLoan = (in ref value);
    let exclusiveLoan = (ref ref value);
    let Core.Box<Nat> annotated = source;
    let Core.Box<Nat> bareAnnotated = source;
    var Core.Box<Nat> mutableAnnotated @ q = source;
    let ref<'source> Core.Box<Nat> loanAnnotated = source;
    let Core.Result.Ready(qualified) = source;
    match (optional) { (Some((matched))) => return; }
    let tested = optional is (Some((testedValue)));
    return;
}
public Unit InvalidMeaning() {
    let Missing(duplicate, duplicate) = true;
    var Ready(missing) = 0;
    let Some(_) = trackedToken;
    let applyWrongArity = (+)();
    let nonCallable = (~).Missing<bool>(true, false);
}
""", ("let_pattern", "var_pattern", "constructor_pattern", "group_pattern", "tuple_pattern", "unit_pattern", "wildcard_pattern", "match", "is", "let", "var")),
    Fixture("computed-types-and-family-application", """// café: computed types retain their expression and original byte span.
module ComputedTypes;
universe u;
alias Selected<ghost bool choose> = type[ChooseType(choose)];
alias Wrapped = Box<type[PayloadType(true)]>;
alias Structural = (owned type[OwnerType()], tracked type[ReceiptType()]);
definition Type<u> Reinject() => type type[ReifiedType()];
alias Conditional = type[match (flag) {
    true => type owned Packet,
    false => type Unit,
}];
interface Family<T : type[KindOf()]> {
    type Item : type[UniverseOf(T)] = type[MemberType(T)];
}
record Packed(bool Enabled, type[FieldType(Enabled)] Value);
public type[ResultType(value)] Select(type[InputType()] value) {
    let type[LocalType(value)] local @ NatExact(1) = value;
    var type[MutableType(value)] changed = local;
    let callback = (scoped ref<'value> type[LoanType(value)] loan @ q) => loan;
    let typed = Fn(type[CallbackInput()] selected) -> type[OutputType(selected)]
        with { restores Closed(selected); } => selected;
    let Box<type[GenericType(value)]> boxed = source;
    let Box<type[match (flag) { true => type Nat, false => type bool, }]> choiceBox = source;
    let nestedCallback = (Box<type[match (callbackFlag) { true => type Nat, false => type bool, }]> item) => item;
    let generic = Apply<type[CallType(value)]>(local);
    return local;
}
""", ("computed_type", "match_expression", "type_expression", "let", "lambda", "typed_lambda", "generic_application")),
    Fixture("alias-and-effect-family-contracts", """// café: aliases and effect families own laws independently of their members.
module FamilyContracts;
alias Borrowed<T, region 'r> requires Stable(T) requires Available(T) = ref<'r> T;
alias Reusable<T, grade q : NatExact> requires Admits(T, q) ~> reads(T) =
    Fn(T value @ q) -> T ~> Read
        with { requires Open(value); restores Closed(value); };
alias Plain<T> = T;
effect Exchange<T, grade q : NatExact>
    requires ExchangeLaw(T, q)
    invariant Closed(this)
    ~> calls(Storage)
{
    owned T Replace(owned T replacement @ q) resumes(0..1)
        requires ReplacementReady(replacement)
        ensures ReplyReady(result)
        restores ReplacementClosed(result);
    ref<'input> T Borrow(ref T input) requires BorrowReady(input);
}
effect PlainEffect { Nat Read(); }
""", ("alias", "effect", "contract", "effects", "function_type", "effect_operation", "range")),
    Fixture("literal-patterns-and-dependent-branches", r"""// café: patterns preserve literal spelling rather than decoding it.
module LiteralPatterns;
definition Nat Classify(char marker) => match (marker) as token : Nat {
    'x' => 1,
    '\n' => 2,
    _ => 3,
};
definition Nat Parse(Text text) => match (text) {
    "ready" => 4,
    "// {\"}" => 5,
    _ => 6,
};
public Unit Inspect(Text text) {
    match (text) {
        "" => return;
        '\\' => return;
        Token(('(', "closed")) => return;
    }
}
""", ("character_pattern", "string_pattern", "match_expression", "match", "tuple_pattern", "constructor_pattern")),
    Fixture("empty-dependent-elimination", """// café: expression and statement eliminators keep distinct roles.
module EmptyElimination;
inductive Never {}
definition T Absurd<T>(Never impossible) => match (impossible) as whole : T {};
alias EmptyFamily<ghost Never empty> = type[match (empty) as witness : Type<u> {}];
public T Eliminate<T>(Never absent) { return match (absent) {}; }
public Unit Use(Never missing, Never last) {
    let nested = Apply((match (missing) {}));
    let callback = (Never denied) => (match (denied) as dead : Unit {});
    match (missing) {}
    match (missing) {};
    match (missing) {} (missing);
    match (missing) {} -1;
    match (missing) {} { return; }
    let combined = (match (last) {}).Member(0) + 1;
}
""", ("inductive", "group", "match_expression", "match_motive", "computed_type", "lambda", "match")),
    Fixture("family-type-errors-remain-syntax", """module InvalidFamilies;
alias Invalid requires false = type[17];
effect Impossible<grade q : NatExact> requires false { tracked Permit Read() ensures false; }
definition Type<u> Erased(ghost bool erased) => type type[RuntimeRead(erased)];
public async Unit Invalid(ref Buffer buffer, tracked Permit permit) {
    let type[buffer.CurrentType()] stale = move permit;
    buffer.Replace(replacement);
    let escaping = (scoped ref type[Unknown()] loan) => { await Ready(); return loan; };
    let impossible = (match (true) {});
    Use(move stale, move stale);
}
""", ("computed_type", "effect", "contract", "lambda", "match_expression", "modified_type", "unary")),
    Fixture("local-grades-and-evaluation", """// café: local allowances do not absorb initializer effects.
module LocalGrades;
public Unit Bind<grade q : NatExact>(ref Buffer source) {
    let inferred @ q = Input.Read();
    var mutable @ NatExact(2) = 0;
    let byte annotated @ q = 1byte;
    var scoped ref<'source> byte loan @ NatExact(1) = ref source[0];
    let scoped ref<'source> byte direct @ q = ref source[1];
    let callback @ Grade.Of(Fn(Nat probe) -> Nat => probe) = Fn(Nat item) -> Nat => item;
    let Nat dormant @ NatExact(0) = Effects.Read();
    let Nat genericGrade @ Grade.Of<T, U>() = source;
    let Nat typeGrade @ type Box<Fn() -> Nat with { requires Ready(); }, U> = source;
    let plain = 7;
    let (left, right) = Pair();
}
""", ("let", "var", "modified_type", "typed_lambda", "let_pattern")),
    Fixture("local-grade-errors-remain-syntax", """module InvalidLocalGrades;
public async Unit Invalid(tracked Permit permit, ref Buffer source) {
    let duplicated @ NatExact(1) = move permit;
    Use(move duplicated, move duplicated);
    let erased @ NatExact(0) = Effectful(move permit);
    let escaping @ NatExact(1) = FnOnce(scoped ref byte loan) -> byte => {
        await Ready();
        return loan;
    };
    var stale @ NatExact(0) = source.Snapshot();
    source.Replace(replacement);
    Use(source[stale.Length]);
}
""", ("typed_lambda", "unary", "index", "let", "var")),
    Fixture("domain-dictionaries-and-product-laws", """// café: dictionary members use ordinary paths, products and callbacks.
module DomainDictionaries;
domain Product<A : GradeDomain, B : GradeDomain>
    requires Compatible(A, B)
    ~> calls(A.interpret, B.interpret)
{
    carrier (A.carrier, B.carrier);
    zero (A.zero, B.zero);
    one (A.one, B.one);
    add Fn((A.carrier, B.carrier) left, (A.carrier, B.carrier) right)
        -> (A.carrier, B.carrier)
        with { requires CompatibleValues(left, right); } => PairAdd(left, right);
    mul ProductMultiply;
    admits ProductAdmits;
    interpret Fn((A.carrier, B.carrier) demand) -> Nat ~> Read => InterpretPair(demand);
    laws ProductLaws(A.laws, B.laws);
}
domain Legacy {
    carrier Nat;
    zero 0; one 1; add (+); mul (*);
    admits (==); interpret Use.Exact; laws ExactLaws;
}
alias Associated = Library.NatExact.carrier;
definition Nat add(Nat zero, Nat one) => zero + one;
definition NatExact.carrier AddZero(NatExact.carrier value) => NatExact.add(value, NatExact.zero);
public Unit Inspect<grade q : NatExact>() {
    let NatExact.carrier selected @ q = NatExact.one;
    let identity = (NatExact.carrier operand) => operand;
    let multiply = NatExact.mul(selected, selected);
    let permitted = NatExact.admits(selected, selected);
    let interpreted = NatExact.interpret(selected);
    let lawsValue = NatExact.laws;
}
""", ("domain", "generic_parameter", "contract", "effects", "tuple_type", "typed_lambda", "member", "lambda")),
    Fixture("disposal-clause-lifecycles", """// café: operation, return and disposal bodies retain separate owners.
module DisposalClauses;
public Nat Run() {
    let deep = handle (Read()) as active {
        Choose() with k => resume k(true),
        return done => done,
        dispose cancelled => { Cleanup(cancelled); return (); },
    };
    let outerHandler = handle shallow (Work()) {
        Choose() with outer => rehandle shallow (resume outer(true)) as forwarded {
            return nested => nested,
            dispose innerReason => Cleanup(innerReason),
        },
        dispose shallowReason => { dispose continuation; return (); },
    };
    return deep;
}
""", ("handle", "rehandle", "operation_clause", "return_clause", "disposal_clause", "dispose")),
    Fixture("disposal-errors-remain-syntax", """module InvalidDisposal;
public Unit Invalid() {
    let duplicate = handle (Run()) as forbidden {
        dispose first => forbidden.Choose(),
        dispose second => { resume missing(true); dispose missing; return (); },
        return result => result,
    };
}
""", ("handle", "disposal_clause", "resume", "dispose", "member")),
    Fixture("generic-callable-annotation-composition", """// café: callable arrows and contract braces never close generic arguments.
module GenericCallableAnnotations;
public Unit Bind<T, grade q : NatExact>() {
    let Box<Fn(Nat n) -> Vec<T, n>> direct @ q = source;
    let Result<owned Box<FnOnce<region 'r>(scoped ref<'r> T item @ q) -> T
        captures Environment ~> Read
        with { requires Valid(item); restores Closed(item); }>, Error> nested = source;
    let callback = (Box<FnMut(T item) -> Unit ~> Write
        with { restores Closed(item); }> box @ q, Nat index) => box;
    let Box<Fn() -> (Fn(T) -> T)> higher = source;
    let Index<(Fn(Nat sample) -> Nat => sample), (left <==> right)> computed = source;
    let Index<("-> >")> literal = source;
    let comparisons = (left < right, low > high);
}
""", ("let", "function_type", "generic_parameter", "contract", "modified_type", "lambda", "typed_lambda", "binary")),
    Fixture("kinded-telescopes-and-associated-families", """// café: kinds have spans distinct from their binders.
module KindedFamilies;
universe u;
alias Scoped<T : Type<u>, region 'loan> = Fn(scoped ref<'loan> T value) -> Unit;
alias Plain<U> = U;
interface Family<T : Type<u>> {
    type Value<U : Type<u>> : Type<u> requires Formed(U);
    type Selected : Type<u> requires Stable(T) = T;
    type Legacy;
    definition bool Readable(T value) requires Ready(value) => Stable(value);
    bool Closed(T value) requires Law(T);
}
""", ("generic_parameter", "associated_type", "definition", "function", "contract", "function_type")),
    Fixture("type-valued-dependent-matches", """// café: structural types stay inside explicit type expressions.
module TypeFamilies;
universe u;
definition Type<u> LoanType<T : Type<u>>(bool exclusive) requires Stable(T) =>
    match (exclusive) as mode : Type<u> {
        true => type ref T,
        false => type in T,
    };
definition Type<u> Product<T>() => type (owned T, tracked Receipt);
definition Type<u> UnitType() => type Unit;
definition Type<u> Callback<T>() => type (Fn<region 'local>(
    scoped ref<'local> T value @ NatExact(1)) -> Unit
    with { restores Valid(value); });
public Unit Inspect() { Compare((type Nat), (type bool)); }
""", ("definition", "type_expression", "match_expression", "match_motive", "tuple_type", "type")),
    Fixture("callable-kinds-and-contract-effect-ownership", """// café: grouping fixes which interface owns each effect.
module CallableKinds;
universe u;
alias Higher<F : (Fn(Type<u> value) -> Type<u>)> = F;
interface Kinded<T : Type<u>> {
    type Build : (Fn(Type<u>) -> Type<u>) requires Formed(T);
}
union Factories<T> {
    Bare(Fn() -> T callback) : Fn() -> T ~> Read requires Available(callback);
    Grouped : (Fn() -> T ~> Read) ~> writes(Storage);
}
public Unit RequiresType()
    requires (type (Fn() -> bool ~> Read))
    ~> writes(Storage);
""", ("generic_parameter", "group_type", "function_type", "constructor", "type_expression", "effects")),
    Fixture("effect-arrow-bounds", """module EffectArrows;
alias Empty = Fn() -> Nat ~> none;
alias Multiple = Fn() -> Nat ~> (Read, Write);
alias Product = Fn() -> Nat ~> ((Read, Write));
alias Nested = Pair<Fn() -> Nat ~> Read, Write>;
public Unit Copy<T>(in T src, ref T dst) requires Ready<T>
    ~> reads(src), writes(dst), !RawIO
{
    let Pair<Fn() -> Nat ~> Read, Write> callbacks = source;
}
""", ("function_type", "tuple_type", "generic_application", "effects", "call", "unary", "let")),
    Fixture("typed-callable-values-and-scoped-loans", """// café: a callable value reuses its annotation's exact resource roles.
module CallableValues;
universe u;
public Unit Use<T : Type<u>, captures C, grade q : NatExact>(in Cell<T> cell) {
    let update = FnMut<region 'r>(scoped ref<'r> T slot @ q) -> Unit
        captures C ~> Write
        with { requires Valid(slot); restores Closed(final(slot)); }
        => { Mutate(ref slot); return; };
    cell.WithWrite(update);
    let consume = FnOnce(owned T item @ NatExact(1)) -> T
        with { ensures Returned(result); } => move item;
    let classify = Fn(bool flag) -> Type<u> =>
        match (flag) { true => type T, false => type Unit, };
}
""", ("typed_lambda", "function_type", "modified_type", "contract", "type_expression", "match_expression")),
    Fixture("typed-callable-expression-composition", """// café: explicit signatures compose wherever values occur.
module CallableComposition;
public Unit Compose() {
    Fn(Nat n) -> Nat => n;
    Apply(Fn(Nat x) -> Nat => x + 1, FnOnce() -> Unit => { return; });
    let Fn(Nat) -> Nat annotated = Fn(Nat item) -> Nat => item;
    let returning = Fn() -> (Fn(Nat) -> Nat) => Fn(Nat value) -> Nat => value;
    let graded = Fn(Nat input @ Grade.Of(Fn(Nat sample) -> Nat => sample)) -> Nat => input;
    let inferred = (Nat value @ Grade.Of(Fn() -> Nat => { return 1; })) => value;
}
""", ("typed_lambda", "function_type", "expression_statement", "let", "lambda", "group_type")),
    Fixture("indexed-family-and-constructor-contracts", """// café: family and constructor laws retain different owners.
module IndexedFamilies;
universe u;
union Outcome<T : Type<u>> requires Separated(T) {
    Ready(owned T value @ NatExact(1)) : Outcome<T> ensures Retained(value);
    Rejected(tracked Receipt receipt) : Outcome<T> restores Closed(receipt);
    Empty;
}
inductive Vec<T : Type<u>, ghost Nat n> requires Admissible(T) {
    Nil : Vec<T, 0> ensures EmptyVector(result);
    Cons(T head, Vec<T, n> tail) : Vec<T, (n + 1)> requires Bounded(n);
}
coinductive Stream<T> requires Guarded(T) {
    More(T head, Stream<T> tail) : Stream<T> ensures Productive(result);
}
definition Nat Count<T>(in Outcome<T> value) requires Available(value)
    ensures Stable(result) => 0;
union Legacy { Done; }
definition Nat Zero() => 0;
""", ("union", "inductive", "coinductive", "constructor", "contract", "definition")),
    Fixture("stable-literal-generic-arguments", """// café: generic literal spelling is not normalized.
module StableArguments;
alias Flags = FlagsOf<true, false>;
alias Label = Named<"wire", 'x', ?missing>;
alias Mixed = Indexed<0002usize, true, (n + 1), type (owned Packet, tracked Receipt)>;
public Unit Use() { Select<true, "tag", 'z', ?choice>(value); }
""", ("bool", "string", "character", "hole", "type_argument", "generic_application")),
    Fixture("typed-resource-errors-remain-syntax", """module InvalidTypedResources;
universe u;
alias NonType<T : Nat> = T;
definition Type<u> ErasedChoice(ghost bool flag) =>
    match (flag) { true => type Packet, false => type Unit, };
public async Unit Invalid(owned Packet packet, tracked Receipt receipt) {
    let duplicate = Fn(owned Packet p @ NatExact(0)) -> (Packet, Packet)
        => (move p, move p);
    let escape = Fn<region 'local>(scoped ref<'local> Packet p) -> ref<'local> Packet
        => ref p;
    let suspended = FnOnce(scoped ref Packet p) -> Unit
        => { await Ready(); return; };
    Use(move receipt, move receipt);
}
""", ("generic_parameter", "type_expression", "typed_lambda", "unary", "tuple")),
    Fixture("effect-operation-resource-contracts", """// café: contract and grade spans use original UTF-8 bytes.
module ResourceEffects;
public effect Exchange<T, ghost Nat n> {
    owned Buffer<T, n> Replace(owned Buffer<T, n> replacement @ NatExact(1),
        tracked Permit<n> permit) resumes(0..1)
        requires Available(replacement)
        ensures Returned(result)
        restores Closed(result)
        ~> writes(replacement);
    ref<'input> T Borrow(ref Buffer<T, n> input) resumes(1)
        requires HasEntry: Nonempty(input)
        ensures PointsInside: Contains(input, result)
        restores WriteBack: Preserved(input, final(result));
    Unit Observe() requires ObserverReady();
    Unit Plain();
}
""", ("effect", "effect_operation", "generic_parameter", "modified_type", "contract", "effects")),
    Fixture("container-resource-contracts", """// café: container obligations stay outside their members.
module ResourceContainers;
public record LocalCell<T, grade q : NatExact>
    requires Shape(T)
    invariant Closed(this)
{
    private T Value @ q;
    public Unit Close() requires Opened(this) ensures Closed(this);
}
public record BoundedBuffer<T, ghost Nat capacity>
    invariant LengthBound: Nat(this.length) <= capacity
    invariant InitializedPrefix: LivePrefix(this.slots, 0usize, this.length)
    invariant VacantSuffix: VacantRange(this.slots, this.length, capacity)
{
    private usize length;
    private Slots<T, capacity> slots;
    public Unit RelocateInto<ghost Nat targetCapacity>(ref BoundedBuffer<T, targetCapacity> destination)
        requires capacity <= targetCapacity && destination.length == 0usize
        ~> writes(this), writes(destination)
        ensures destination.length == old(this.length) && this.length == 0usize
    {
        open (ref this, ref destination) lifts InitializedPrefix, VacantSuffix {
            CopyRepresentation(source: in this.slots, destination: ref destination.slots, count: this.length);
            TransferType<T>(source: ref this.slots, destination: ref destination.slots, count: this.length);
            destination.length = this.length;
            this.length = 0usize;
        }
        open (ref this) lifts LengthBound, {
            Touch(in this.length);
        }
        scope (ref destination) {
            Touch(in destination.length);
        }
    }
}
public interface Storage requires StorageLaw(This) {
    This Read() requires Readable(this) ensures Stable(result);
    record Nested invariant InnerLaw() {}
}
public interface IRepeatable<grade q : NatExact> requires Admits(This, q) {
    public (Box<This, q>, Box<This, q>) Split(owned Box<This, q> value)
        requires Dup(value);
}
public machine Counter invariant Bounded(value) {
    state Nat value = 0;
    transition Step() when (value < 10) { next value = value + 1; }
}
public hardware Clocked requires PhysicalLaw() invariant Bounded(count) {
    register Nat count = 0;
    rule Tick() { next count = count + 1; }
}
private record Empty {}
""", ("record", "interface", "machine", "hardware", "contract", "field", "function", "open_invariant", "scope")),
    Fixture("named-handler-capabilities", """// café: repeated names retain distinct binding spans.
module NamedHandlers;
public Nat Nested() {
    return handle (handle (inner.Read()) as inner {
        Read() with nested => resume nested(outer.Read()),
        return x => x,
    }) as outer {
        Read() with k => resume k(0),
        return value => value,
    };
}
public Nat Reinstall() {
    let restored = handle shallow (current.Read()) as current {
        Read() with k => rehandle (resume k(1)) as replacement {
            Read() with resumed => resume resumed(2),
            return raw => raw,
        },
        return done => done,
    };
    let unnamed = handle (Pure()) { return value => value, };
    return restored;
}
public Nat Shadow() {
    return handle (handle (same.Read()) as same { return inner => inner, })
        as same { return outer => outer, };
}
""", ("handle", "rehandle", "resume", "call", "member")),
    Fixture("effect-resource-errors-remain-syntax", """module InvalidEffectResources;
public effect Unsafe<T> {
    owned T Duplicate(owned T value @ NatExact(0)) resumes(0..2)
        requires Missing(value) restores Unproved(result);
}
public record Broken invariant false { tracked Permit Debt; }
public Nat Escape(ref BorrowCell<byte> cell) {
    return handle (chosen.Read()) as chosen {
        Read() with k => {
            let stolen = chosen;
            cell.WithTryWrite((scoped ref byte loan) => {
                await Ready();
                return chosen.Read();
            });
            dispose k;
            return resume k(0);
        },
        return value => chosen,
    };
}
""", ("effect_operation", "record", "handle", "lambda", "dispose", "resume")),
    Fixture("dependent-match-expressions-and-motives", """// café: motive and field locations are original UTF-8 bytes.
module Elimination;
public Vec<byte, packet.Length> Unpack(owned Packed packet) {
    return match (move packet) as packed : Vec<byte, packed.Length> {
        Packed(count, bytes) => bytes,
    };
}
public Nat Inspect(owned Selection selected) {
    match (move selected) as choice : Nat {
        Ready(payload) => return payload.Length;
        Rejected(debt) => { Close(move debt); return 0; },
    }
}
public Nat Nested(bool flag) {
    return 2 + match (flag) {
        true => match (other) { false => 3, true => 4, },
        false => 5,
    } * 3;
}
public Result<ref<'workspace.bytes> byte, Error> Borrow(ref Workspace workspace) {
    return Wrap(match (Find(ref workspace)) as outcome : LoanResult<outcome> {
        Ok(selected) => Ok(selected),
        Err(error) => Err(error),
    });
}
""", ("match_expression", "expression_case", "match_motive", "match", "case", "modified_type")),
    Fixture("graded-struct-fields", """// café: grades have spans separate from initializers.
module GradedFields;
public record Box<T, grade q : NatExact> {
    public T Value @ q;
    private tracked Permit Debt @ NatExact(1);
    public Nat Count @ (q + 1) = 0;
    private Nat Plain;
}
""", ("record", "field", "generic_parameter", "modified_type")),
    Fixture("generic-library-implementations", """module GenericInstances;
public impl<T, grade q : NatExact> Box<T, q> : IDuplicate
    where T : Core.IRepeatable<q>, IDuplicate
    requires Available(T)
{
    public (Box<T, q>, Box<T, q>) Split(owned Box<T, q> box)
        ensures SplitLaw(old(box), result);
}
private impl (Fn() -> Nat ~> Read) : ICallable requires Reusable(Read) {}
""", ("impl", "generic_parameter", "type_constraint", "contract", "function", "tuple_type")),
    Fixture("locally-quantified-callable-contracts", """// café: callback and enclosing contracts remain distinct.
module ScopedCallbacks;
alias Update<T, captures C> = Fn<region 'loan, grade q : NatExact>(
    scoped ref<'loan> T value @ q) -> Unit captures C ~> Write
    with { requires Valid(value); restores Valid(final(value)); };
public Unit Apply<T>(in Fn<region 'local>(scoped ref<'local> T selected) -> Unit
    with { requires CallbackReady(selected); restores CallbackClosed(selected); } callback)
    requires CallerReady(callback)
    ensures CallerClosed(callback);
alias Plain = Fn(byte) -> byte;
""", ("alias", "function_type", "generic_parameter", "modified_type", "contract")),
    Fixture("dependent-elimination-errors-remain-syntax", """module InvalidElimination;
public async Nat Bad(ref BorrowCell<byte> cell, tracked Permit permit) {
    let incompatible = match (cell.TryWrite()) as observed : Bytes<observed.Length> {
        Acquired(writer, debt) => (move permit, move permit),
        BorrowConflict => 0,
    };
    let escaping = match (incompatible) as erased : Never<missing> {
        _ => (scoped ref byte loan) => { await Ready(); return loan; },
    };
    return escaping;
}
""", ("match_expression", "match_motive", "tuple", "lambda", "wildcard_pattern", "unary")),
    Fixture("dependent-callable-telescopes", """// café: positions below count original UTF-8 bytes.
module CallableTypes;
alias Dependent<captures C, grade q : NatExact> =
    Fn(Nat n, in Span<byte, n> bytes @ q) -> Vec<byte, n> captures C ~> Read;
alias Unnamed = Fn(byte) -> byte;
alias Consuming = FnOnce(owned Buffer storage, tracked Permit permit) -> (owned Buffer, tracked Permit);
alias Higher = Fn(in Fn(Nat width) -> Vec<byte, width> build, Nat count) -> (Vec<byte, count>, Unit);
public Unit Use<grade q : NatExact>(in Fn(Nat count) -> Vec<byte, count> build) {
    let project = (Nat n @ q, byte value @ NatExact(1)) => (n, value);
    Apply((scoped ref byte selected @ NatExact(1)) => { selected = 0byte; });
}
""", ("alias", "function_type", "parameter", "lambda_parameter", "tuple_type", "tuple")),
    Fixture("product-types-values-and-patterns", """module Products;
alias Pair<T, U> = (T, U,);
alias Group = (Nat);
alias Empty = Unit;
public (owned Buffer, (tracked Permit, Unit)) Package(owned Buffer buffer, tracked Permit permit) {
    return (move buffer, (move permit, ()));
}
public Unit Consume((owned Buffer, (tracked Permit, Unit)) package) {
    let (owner, (receipt, ())) = package;
    var (
        left,
        right,
    ) = (1, 2,);
    match ((move owner, (move receipt, ()))) {
        (live, (token, ())) =>
            Finish(move live, move token);
    }
    match (left) { _ => return (); }
}
""", ("tuple_type", "group_type", "type", "tuple", "unit", "tuple_pattern",
      "unit_pattern", "wildcard_pattern", "let_pattern", "var_pattern")),
    Fixture("grade-and-comparison-boundaries", """module GradedClosures;
public Unit Use() {
    let first = (Nat x @ (left < right)) => x;
    let second = (Core.Byte x @ Grade.Combine(q, r), Nat y @ q * r + s) => y;
    let third = (Core.Box<(')')> x @ q) => x;
    let comparison = (left < right, low > high);
    let dormant = () => ();
}
""", ("lambda", "lambda_parameter", "binary", "tuple", "unit")),
    Fixture("callback-expressions-in-grades", """module CallbackGrades;
public Unit Declared(Nat x @ Grade.Of((Nat n) => {
    let marker = "}; ) @";
    let delimiter = '}';
    /* }; ) @ */ return n;
}));
public Unit Use() {
    let callback = (Nat x @ Grade.Of((Nat n) => {
        let marker = "}; ) @";
        let delimiter = '}';
        /* }; ) @ */ return n;
    })) => x;
}
""", ("parameter", "lambda_parameter", "lambda", "block", "string", "character", "return")),
    Fixture("explicit-structural-type-arguments", """module TypeArguments;
alias Returned = Result<type (owned Packet, tracked Receipt), Error>;
alias Function = Box<type Fn(Nat n) -> Vec<byte, n>>;
alias Grouped = Box<type (Nat)>;
alias UnitBox = Box<Unit>;
alias Value = Indexed<((a, b))>;
public Unit Use() { Construct<type (Nat, bool)>(value); }
""", ("tuple_type", "function_type", "group_type", "type", "tuple", "generic_application")),
    Fixture("structural-local-and-lambda-annotations", """module StructuralAnnotations;
public Unit Use(ref Span<byte> text) {
    let ref<'this.text> (Span<byte>) local = ref text;
    let (owned Packet, tracked Receipt) package = source;
    let Unit empty = ();
    let pairIdentity = ((owned Packet, tracked Receipt) pair) => pair;
    let unitIdentity = (Unit value) => value;
    let groupedIdentity = ((Nat) number) => number;
}
""", ("let", "modified_type", "group_type", "tuple_type", "type", "lambda")),
    Fixture("unbraced-conditionals-and-annotation-lookahead", """module Unbraced;
public Unit Bare(bool ready) { if (ready) value = 1; }
public Unit Paired(bool ready) { if (ready) value = 1; else value = 2; }
public Unit Nearest(bool ready, bool permitted) {
    if (ready) if (permitted) value = 1; else value = 2;
}
public Unit Chain(bool ready, bool permitted) {
    if (ready) value = 1; else if (permitted) value = 2; else value = 3;
}
public Unit Trivia(bool ready) { if /* (not a type) */ (ready) value = 1; }
""", ("if", "assignment")),
    Fixture("dependent-resources-and-borrow-restoration", """module Resources;
public record Packed<T>(usize Length, owned Buffer<T, Length> Storage,
    ghost Bounded<Length> Evidence);
public union Initialized<ghost Nat n> {
    Ready(owned Buffer<byte, n, Full> buffer, tracked PreparationClosed receipt);
    Rejected(owned Buffer<byte, n, Empty> buffer, tracked PreparationClosed receipt);
}
public Result<ref<'workspace.bytes> byte, Error> Select(ref Workspace workspace)
    ~> writes(workspace.bytes), writes(workspace.audit)
    restores result is Ok(slot) ==> workspace.bytes.Model == old(workspace.bytes.Model).Update(0, final(slot))
{
    let ref Span<byte> parent = ref workspace.bytes;
    let ref byte child = ref parent[0usize];
    child = 1byte;
    workspace.audit = 1;
    return Ok(child);
}
public Initialized<n> Prepare<ghost Nat n>(owned Buffer<byte, n, Empty> buffer,
    tracked PreparationOpen obligation) {
    let initialized = Initialize(move buffer);
    let receipt = Finish(move obligation);
    return Ready(move initialized, move receipt);
}
public Unit Inspect(owned Packed<byte> packet) {
    match (packet) {
        Packed(length, storage, evidence) => {
            Observe(length, in storage);
            Dispose(move storage);
        },
    }
}
""", ("record", "union", "modified_type", "lifetime", "contract", "is", "let")),
    Fixture("library-cells-and-guard-release", """module Cells;
public Result Update(ref BorrowCell<byte> cell, byte value) {
    let outcome = cell.WithTryWrite((scoped ref byte selected) => {
        selected = value;
        return ();
    });
    match (outcome) {
        Updated(()) => return Ok();
        BorrowConflict => return Err(Conflict);
        CapacityExhausted => return Err(Capacity);
    }
}
private Result WithWrite(ref BorrowCell<byte> cell,
    in Fn(scoped ref byte selected) -> Unit callback) {
    match (cell.TryWrite()) {
        Acquired(writer, debt) => {
            callback(ref writer.Value);
            cell.ReleaseWrite(move writer, move debt);
            return Ok();
        },
        BorrowConflict => return Err(Conflict);
    }
}
public Unit Replace(ref LocalCell<Buffer> cell, owned Buffer replacement) {
    let displaced = cell.Replace(move replacement);
    Dispose(move displaced);
}
""", ("function_type", "lambda", "type", "unit", "unit_pattern", "match", "call")),
    Fixture("library-modalities-and-obligations", """module Modalities;
public domain Presence {
    carrier bool;
    zero false; one true; add (||); mul (&&);
    admits (==); interpret Use.Presence; laws PresenceLaws;
}
public record Box<T, grade q : NatExact>(T Value @ q);
public (Box<T, q>, Box<T, q>) Duplicate<T, grade q : NatExact>(owned Box<T, q> value)
    requires Dup(value)
    ensures Split(old(value), result);
public Unit Close<T>(owned T value) requires Dispose(value);
public async T SuspendValue<T>(owned T value)
    requires Suspend(value)
    ensures Preserved(old(value), result)
{
    await Checkpoint();
    return move value;
}
on cancel { Close(move value); }
""", ("record", "parameter", "tuple_type", "contract", "function")),
    Fixture("resource-errors-remain-syntax", """module InvalidResources;
public async Unit Invalid(ref BorrowCell<Buffer> cell, tracked Permit permit) {
    let copied = (move permit, move permit);
    match (copied) { _ => return; }
    let ghost Nat oldLength = cell.Snapshot().Length;
    let changed = cell.Replace(move replacement);
    Use(cell[oldLength]);
    cell.WithTryWrite((scoped ref Buffer loan) => {
        await Ready();
        return loan;
    });
    cell.ReleaseWrite(move writer, move debt);
    cell.ReleaseWrite(move writer, move debt);
}
""", ("tuple", "wildcard_pattern", "let", "lambda", "unary")),
    Fixture("modules-and-abstraction", """module Library.Storage;
import Core.Buffers;
import Storage.Devices as Devices;
import Storage.Flags { State, Busy as Occupied, Idle, };
public Nat Advance(Nat state, Nat register, Nat transition, Nat rule, Nat whenVal,
                   Nat next, Nat schedule, Nat cycle, Nat machine, Nat hardware) {
    let result = state + register + transition + rule + whenVal + next + schedule + cycle + machine + hardware;
    return result;
}
alias Word = u64;
namespace Internal {
    public interface Storage {
        type Handle;
        bool Owns(Handle target);
        Unit Read();
        lemma ReadLaw(Handle target) ensures Owns(target);
    }
    public interface Eq { bool Equal(This other); }
    public impl u64 : Eq { public bool Equal(u64 other) { return true; } }
}
""", ("import", "alias", "namespace", "interface", "lemma", "impl")),
    Fixture("dependent-data-and-lifetimes", """module Packets;
public record Packet<region 'source>(
    usize Length, in<'source> Span<byte> Data, ghost Nat Count)
    invariant Length == Count;
public union Delivery<ghost Nat n> {
    Accepted(owned Packet<n> packet, tracked Permit<n> receipt);
    Cancelled(owned Packet<n> packet);
}
public record Log<T, ghost Nat capacity> {
    private usize length;
    private Slots<T, capacity> slots;
    public view Entries = slots[0..length];
    public view Tail = slots[length], length grows;
    public Unit Push(ref this.Tail, T item)
        requires this.Length < capacity
        ensures this.Model == old(this.Model).Append(item);
}
""", ("record", "union", "record", "view", "generic_parameter", "modified_type")),
    Fixture("function-types-grades-and-contracts", """module Maps;
public Result<ref<'table> Value, Error> Find<ghost Nat n, captures C, grade q : NatExact>(
    ref Table<Key, Value, n> table,
    in Fn(byte) -> byte captures C ~> Choose transform @ q)
    requires Duplicable(C)
    requires n > 0
    ~> reads(C), writes(table)
    ensures result is Ok(slot) ==> slot == old(table.Model).Get(0)
    restores result is Ok(slot) ==> table.Model == old(table.Model).Set(0, final(slot));
public Unit Use(owned Packet packet, tracked Permit permit, scoped ref byte selected);
""", ("function_type", "generic_parameter", "parameter", "modified_type")),
    Fixture("control-loans-and-proof", """module Fill;
public Unit Fill(ref Span<byte> target) {
    var seen = 0usize;
    let ref byte first = ref target[0usize];
    foreach (let i in 0usize..target.Length)
        invariant i <= target.Length
    {
        target[i] = 0byte;
        seen += 1;
        proof { ?step; }
    }
    while (seen < target.Length) decreases target.Length - seen {
        seen += 1;
        if (seen == 3) { continue; } else { break; }
    }
    match (Parse(in target)) {
        Ok(packet) => Forward(in packet.Data);
        Err(error) => Report(error);
    }
    if (true) return;
    return;
}
""", ("foreach", "while", "match", "proof", "hole", "if", "return")),
    Fixture("typed-locals-and-scoped-callbacks", """module ScopedLoans;
public Unit Lend(ref Span<byte> target, byte value) {
    let Span<byte> local = target;
    let ghost Seq<byte> before = target.Model;
    let Result<Span<byte>, Error> nested = parsed;
    WithElement(ref target, 0, (scoped ref byte selected) => { selected = value; });
    Apply(ref target, (ref Span<byte> selected) => { selected[0usize] = 0byte; });
}
""", ("let", "lambda", "modified_type", "type", "call")),
    Fixture("annotation-and-comparison-boundaries", """module AnnotationBoundaries;
public Unit Mix(ref Core.Span<byte> target) {
    let less = a < b;
    let Core.Span< /* annotation comment */
        byte> local = target;
    let Result<Core.Span<byte>, Error> nested = parsed;
    Call(a < b, c > d);
    let pair = (a < b, c > d);
    Apply((ref Core.Span< /* callback comment */ byte> selected) => {
        selected[0usize] = 0byte;
    });
}
""", ("let", "lambda", "tuple", "binary", "modified_type")),
    Fixture("literal-sensitive-lambda-annotations", r"""module LiteralAnnotations;
public Unit F() {
    let direct = (Nat x, V<(')')> y) => x;
    let escaped = (Nat x, V<('\\')> y) => x;
}
""", ("lambda", "lambda_parameter", "type", "character")),
    Fixture("expressions-and-closures", """module Expressions;
public Unit Compute() {
    let tuple = (0001usize, true, false);
    let mapped = Map<byte>(input, (byte x) => x + 1);
    let dormant = (() => Ready());
    let selected = input[1..4];
    let result = (Read()?).Value;
    let logical = !false && 1 + 2 * 3 <= 7 || false ==> true;
    let signed = -4 + 8 / 2 - 3 % 2;
    let bits = ~mask & other | third ^ fourth;
    let text = "// { await }";
    let character = 'x';
}
""", ("tuple", "lambda", "binary", "unary", "call", "index", "nat")),
    Fixture("lawful-grade-domain", """module Grades;
public domain NatExact {
    carrier Nat;
    zero 0; one 1; add (+); mul (*);
    admits (==);
    interpret Use.Exact;
    laws NatExactLaws;
}
""", ("domain",)),
    Fixture("generic-effect-families", """module EffectFamilies;
public effect State<T> {
    T Get();
    Unit Put(T value);
}
public Nat Run<effect E>(in Fn() -> Nat ~> E body) {
    return body();
}
""", ("effect", "generic_parameter", "function_type")),
    Fixture("effects-handlers-and-disposal", """module Effects;
public effect Choose { bool Choose() resumes(0..2); }
public effect Reject { never Reject(Error error); }
public usize Pick(in Fn() -> usize body) {
    let chosen = handle (body()) {
        Choose() with k => Max(resume k(false), resume k(true)),
        return score => score,
    };
    let checked = handle shallow (Validate()) {
        Reject(error) with k => { dispose k; return Err(error); },
        return _ => Ok(),
    };
    let forwarded = handle shallow (body()) {
        Choose() with k => rehandle (resume k(true)) {
            Choose() with nested => resume nested(false),
            return inner => inner,
        },
        return outer => outer,
    };
    return chosen;
}
""", ("effect", "handle", "rehandle", "resume", "dispose")),
    Fixture("structured-tasks-and-cleanup", """module Tasks;
public async Delivery<n> Accept<ghost Nat n>(
    owned Packet<n> packet, in Counter counter, tracked Permit<n> allowance)
    ~> reads(packet), calls(Forward, counter.Add)
{
    await Forward(in packet);
    let receipt = commit counter.Add(move allowance, packet.Length);
    return Accepted(move packet, receipt);
}
on cancel { return Cancelled(move packet); }
public async Result Serve(ref Frames frames, owned Packet packet) {
    scope (ref frames) {
        let dormant = Accept(move packet);
        match (spawn dormant) {
            Spawned(task) => return Ok(await task);
            Full(unstarted, verdict) => return Err(move unstarted);
        }
    }
}
""", ("function", "scope", "match", "unary", "return")),
    Fixture("mathematical-definitions-and-proofs", """module Mathematics;
universe u;
public definition Nat Twice(Nat x) => x + x;
public definition Type<u> Identity<T>(T value) => T;
public inductive Natural { Zero; Succ(Natural predecessor); }
public inductive Vec<T, ghost Nat n> {
    Nil : Vec<T, 0>;
    Cons(ghost Nat m, T head, Vec<T,m> tail) : Vec<T,(m+1)>;
}
public coinductive Stream<T> { More(T head, Stream<T> tail); }
public lemma Reflexive(Nat n)
    requires n >= 0
    ensures forall (Nat x) => x == x
    proof {
        assert n == n;
        assert n == n by Reflexivity(n);
        assert n == n by { assert n + 0 == n; }
        ?step;
    }
public theorem Witness() ensures exists (Nat n) => n == 0;
""", ("universe", "definition", "inductive", "coinductive", "lemma", "theorem", "quantifier", "assert", "hole")),
    Fixture("proof-calculations", """// café
module Calculations;
definition Nat calc(Nat x) => x;
lemma Bound(Nat n) ensures n < 9 proof {
    calc /* link */ { calc(n); == n; < n + 1 by Step(n); <= 9 by { assert n + 1 <= 9; } }
    calc { 9; >= n + 1; > n; }
    calc { (n < 9); == true; }
}
""", ("calc", "calc_step", "group", "binary", "call", "assert")),
    Fixture("guarded-quantifiers", """module GuardedQuantifiers;
public Unit Inspect(Slice<Nat> items, bool enabled)
    ensures (forall (usize i) when i < items.Length => Valid(items[i]))
    ensures (exists (bool flag) when flag => enabled)
    ensures (forall (Nat x) => x == x)
{}
public theorem Present() ensures exists (Option<Nat> item) when item is Some(n) && n > 0 => n >= 1;
""", ("quantifier", "index", "binary", "is")),
    Fixture("represented-numeric-patterns", """module Patterns;
public bool IsLow(byte value) {
    match (value) {
        0u8 => return true;
        0b01 => return false;
    }
}
""", ("match", "return")),
    Fixture("machine-and-hardware", """module Machine;
public machine Counter {
    state Nat value = 0;
    transition Step() when (value < 10) { next value = value + 1; }
}
public hardware RegisterCounter {
    register u64 count = 0;
    rule Tick() when (count < 10) { next count = count + 1; }
    rule Copy() { next bank.cells[i].Count = bank.cells[i].Count; }
    schedule Main { Tick; }
    cycle 1;
}
""", ("machine", "hardware", "state", "register", "transition", "rule", "schedule", "cycle", "next")),
    Fixture("type-modifier-depth-boundary", "module M; alias A = " + "owned " * 253 + "T;", ("modified_type",)),
    Fixture("required-static-constants", """// café: declaration order and constant spans are original bytes.
module Constants;
public Nat Square(Nat value) => value * value;
public const Nat Limit = Square(value: 4);
public const bool Ready = Limit == 16;
public record Bounds<T> {
    public const usize Capacity = 8usize;
    private const Nat Doubled = Limit + Limit;
    public Unit Use(Nat runtime) {
        const Nat Local = Limit + 1;
        const Nat Invalid = runtime;
        const ghost Nat Erased = runtime;
        Consume(Local);
    }
}
""", ("constant", "constant_local", "type", "argument", "modified_type")),
    Fixture("compositional-constant-callables", """// café: const has declaration and telescope roles.
module StaticCalls;
public const Nat Square(Nat value) => value * value;
public Nat Scale(const Nat factor, Nat value) {
    const Nat multiplier = Square(factor);
    return multiplier * value;
}
const internal Nat Hidden(Nat value) => Square(value);
alias StaticMap = Fn(const Nat dimension, Nat item) -> Nat;
definition StaticMap Build() => (const Nat coefficient, Nat element) => coefficient * element;
definition StaticMap Explicit() => Fn(const Nat axis, Nat entry) -> Nat => axis * entry;
interface StaticProvider {
    public const Nat Select(const Nat selector);
}
""", ("function", "parameter", "constant_local", "function_type", "lambda_parameter", "typed_lambda", "interface")),
    Fixture("canonical-readable-calls", """// café: labels and explicit modes have separate spans.
module Readable;
alias Outcome = Result<Unit, Error>;
public Unit Use(ref Span<byte> bytes) requires Valid(this) {
    Fill(target: ref bytes, value: 0byte);
    Forward(in bytes, count: bytes.Length);
    Transfer(input: in source, target: ref bytes, output: out nextSlot, owner: move packet);
    let exact = Fn(Nat n, Vec<byte, n> values) -> Vec<byte, n> => values;
    let selected = exact(n: 1, values: Singleton());
    foreach (let index in 0usize..bytes.Length)
        invariant Valid(this)
    {
        let ref byte selected = ref bytes[index];
        if (index == 0usize) { continue; }
        if (index == 1usize) { break; }
        if (index == 2usize) { return; }
        selected = 0byte;
    }
}
""", ("argument", "function_type", "typed_lambda", "foreach", "type", "unary")),
    Fixture("semantic-errors-are-syntax", """module InvalidMeaning;
public UnknownType F(ghost Nat n) {
    let copied = (move authority, move authority);
    await n;
    return true + 1;
}
public UnknownType F() { return missing; }
""", ("function", "binary", "tuple")),
    Fixture("graded-patterns-shared-ref-and-gats", """// café: graded patterns/motives/loops, shared ref borrows, FnMut/FnOnce, and GATs.
module GradedBorrowAndGat;
public interface LendingIterator {
    type Item<region 'next>;
    type Plain;
    shared ref<'next> This.Item<'next> Next<region 'next>(ref<'next> This self);
}
public impl<T> SliceIter<T> : LendingIterator {
    type Item<region 'next> = ref<'next> byte;
    type SharedItem<region 'next> = shared ref<'next> T;
    type Plain = T;
}
public record GradedFields<grade s : NatExact, grade r : NatExact, grade q : NatExact> {
    Nat tupleGrade @ (s, r);
    Nat sumGrade @ q + r;
    Nat prodGrade @ q * r;
    Nat wildGrade @ _;
    Nat callGrade @ Domain(s, r);
    Nat shared;
}
alias MutCb<T> = FnMut<region 'a>(shared ref<'a> T item @ q) -> shared ref<'a> byte;
alias OnceCb<T> = FnOnce<region 'a>(owned T item, shared ref<'a> byte slot) -> Unit;
public shared ref<'a> byte BorrowAndMatch<region 'a, grade k : NatExact, grade s : NatExact, grade r : NatExact, grade q : NatExact>(
    shared ref<'a> Vec<byte, 4> vec @ (s, r),
    shared ref byte plainLoan @ q + r,
    Nat prodParam @ q * r,
    Nat wildParam @ _,
    Nat domainParam @ Domain(s, r),
    Box<byte> boxed,
    Pair<byte, byte> pair,
) {
    let shared ref<'a> byte typedShared = shared ref vec[0];
    let inferredShared = shared ref vec;
    let indexedShared = shared ref vec[1];
    let shared = 1;
    let Nat a @ (s, r) = shared;
    let Nat b @ q + r = shared;
    let Nat c @ q * r = shared;
    let Nat d @ _ = shared;
    let Nat e @ Domain(s, r) = shared;
    let cb = (Nat p1 @ (s, r), Nat p2 @ q + r, Nat p3 @ q * r, Nat p4 @ _, Nat p5 @ Domain(s, r)) => p1;
    let mutCb = FnMut<region 'b>(shared ref<'b> byte slot) -> Unit => { return; };
    foreach (let elem @ q in vec) {
        Inspect(in elem);
    }
    foreach (let idx @ (s, r) in 0..4) {
        Inspect(idx);
    }
    let matched = match (boxed) as whole @ k : byte {
        Box(inner @ q) => inner,
    };
    let pairMatched = match (pair) {
        Pair(left @ s, right @ r) => left,
    };
    let tupleMatched = match (pair) {
        (first @ (s, r), second @ Domain(s, r)) => first,
    };
    let bareMatched = match (matched) {
        bound @ _ => bound,
    };
    if (boxed is Box(tested @ q) && shared > 0) {
        return typedShared;
    }
    return inferredShared;
}
""", ("interface", "impl", "associated_type", "modified_type", "function_type",
      "typed_lambda", "foreach", "foreach_collection", "match_expression",
      "match_motive", "binding_pattern", "unary", "is")),
    Fixture("zena-distinct-pipeline-and-using", """// café: distinct wrappers, explicit-placeholder pipelines, and using scopes.
module ZenaConcepts;
public distinct Port = u16;
public distinct Tagged<T> = T invariant this.Value == this.Value {
    public T Unwrap => this.Value;
}
public distinct FnAlias = (Fn(Nat x) -> Nat);
public Nat UseZena(Nat seed, Nat right) {
    let chained = seed |> $ + 1 |> Identity<Nat>($);
    let bool compared = seed |> $ + 1 |> Double($) == right;
    let nested = seed |> ($ + (right |> Double($)));
    let fieldPipe = Tagged<Nat>(seed) |> $.Value;
    let labeledPipe = seed |> Clamp(min: 0, value: $, max: 10);
    let genericPipe = Identity<Nat> |> $(seed);
    using let h = Open();
    Read(in h);
    {
        using var Port p = Port(80u16);
        Touch(ref p);
    }
    return chained;
}
""", ("distinct", "pipe", "pipe_placeholder", "using", "generic_application", "unary")),
    Fixture("flow-effects-sets-cancellation-and-blocks", """// café: named effect sets, wrapping cancellation, and local effects blocks.
module FlowEffectsSyntax;
public effect Console { Unit Print(); }
public effect RawPrint = calls(Print);
public effect RawIO = RawPrint | calls(ReadFile, WriteFile) canceled by calls(SafeLog);
public Unit Run(ref Nat x)
    ~> !RawIO, !writes(x)
{
    effect (!writes(x), !calls(RawPrint),) {
        let copy = x;
    }
    return;
}
""", ("effect", "effect_operation", "effect_set", "effects", "effects_block", "unary", "binary")),
    Fixture("pin-patterns-and-match-guards", """// café: pin equality patterns and match-arm when guards keep exact byte spans.
module PinAndGuardSyntax;
public Nat Decode(Header hdr, Nat expected, Nat limit) {
    let tag = match (hdr) {
        Header(== Protocol.Magic, len) when len > 0 => len,
        Header(== expected, len) when (len > 0) => len + 1,
        Header(Version: == (expected + 1), Length: len) when hdr is Header(_, v) && v > 0 => v,
        _ when Valid(limit) => limit,
        _ => 0,
    };
    match (hdr) {
        Header(== -1i32, _) => return 1;
        Header(ver, len) when ver == expected => { return len; },
        (== expected, y) => return y;
        _ => return tag;
    }
}
public Nat UseGuards(Option<Nat> opt, Nat expected, Nat limit) {
    let == expected = expected else { return 0; }
    let Header(== expected, len) = hdr else { return 0; }
    if (hdr is Header(== expected, len) && len > 0) {
        return len;
    }
    let test = opt is == Some(expected);
    return match (limit) {
        threshold when threshold == 1 => threshold,
        _ => 0,
    };
}
""", ("pin_pattern", "match", "case", "match_expression", "expression_case",
      "labeled_pattern", "tuple_pattern", "let_else", "is")),
    Fixture("as-patterns-whole-and-parts", """\
module AsPatterns;
public Nat Extract<grade q : Exact>(Option<Result<Packet, Nat>> item, Nat expected) {
    let tag = match (item) {
        Some(Ok(Packet(head: Header(v, l) as hdr, body: == expected as bodyVal) as pkt) as res) as whole => pkt.length + hdr.version + bodyVal,
        Some(Some(x) as inner @ q) => x,
        Some(_) => 0,
        None => 1,
    };
    let (a, b) as pair = (expected, tag);
    let Some((x, y) as xy) as opt = item else { return UsePair(pair) + a + b; }
    if (item is Some(v) as matched && matched != None) {
        match (item) {
            Some(Packet(h, p) as pkt) when pkt.length > 0 => { return x + y + v; }
            _ => { return 0; }
        }
    }
    return 0;
}
""", ("as_pattern", "match_expression", "match", "let_pattern", "let_else",
      "tuple_pattern", "labeled_pattern", "pin_pattern", "is")),
    Fixture("chained-relational-comparisons", """\
module ChainedComparisons;
public bool CheckRanges(Nat a, Nat b, Nat c, Nat d, Nat x, Nat y, Nat z, ref TextBuilder<64> buf)
    requires 0 <= a <= b < d && d >= c >= b > 0
    ensures x == y == z ==> 0 < Identity<Nat>(x) <= y
{
    let singleOk = a < d;
    let asc = 0 <= (a + b) < c == c;
    let desc = d >= c == b > 0;
    let eqOnly = x == y == z;
    buf.Write($"in={0 <= x < y}");
    if (asc && desc && eqOnly) {
        return singleOk || 0 < F<Nat>(x) <= y;
    }
    while (0 <= a < b) {
        return false;
    }
    return 0 <= a < b < c < d;
}
""", ("comparison_chain", "binary", "generic_application", "interpolated_string", "contract")),
)


NEGATIVE: tuple[tuple[str, bytes, str], ...] = (
    ("negated-pattern-binding", b"module M; bool F(T x) => x is not Some(value);", "syntax"),
    ("alternative-pattern-binding", b"module M; Nat F(T x) => match (x) { Some(v) or None => 0 };", "syntax"),
    ("alternative-pattern-binding-nested", b"module M; Nat F(T x) => match (x) { Some((1, v)) or None => 0 };", "syntax"),
    ("malformed-alternative", b"module M; Nat F(T x) => match (x) { None or => 0 };", "syntax"),
    ("malformed-scoped-using", b"module M; Unit F() { using (let h = Open()) return; }", "syntax"),
    ("legacy-definition-body", b"module M; definition Nat F() = 0;", "syntax"),
    ("combined-definition-bodies", b"module M; definition Nat F() = => 0;", "syntax"),
    ("legacy-expression-arms", b"module M; Nat F() => match (x) { case _ => 0; };", "syntax"),
    ("next-call-target", b"module M; Unit F() { next bank.cells(i).Count = x; }", "syntax"),
    ("next-propagation-target", b"module M; Unit F() { next bank.cells[i]? = x; }", "syntax"),
    ("next-generic-target", b"module M; Unit F() { next bank<T>.Count = x; }", "syntax"),
    ("type-modifier-depth", b"module M; alias A = " + b"owned " * 254 + b"T;", "limit"),
    ("legacy-guard-clause", b"module M; public machine Counter { transition Step() guard true {} }", "syntax"),
    ("legacy-parenthesized-generic-callable", b"module M; alias A = Box<(Fn() -> Nat)>;", "syntax"),
    ("expression-arm-semicolons", b"module M; Nat F() => match (x) { _ => 0; };", "syntax"),
    ("expression-arms-empty-comma", b"module M; Nat F() => match (x) { , };", "syntax"),
    ("expression-arms-double-comma", b"module M; Nat F() => match (x) { _ => 0,, };", "syntax"),
    ("selected-generic-call-incomplete", b"module M; Nat F() => f<T>(;", "syntax"),
    ("collection-missing-binder", b"module M; Unit F() { foreach (let in values) {} }", "syntax"),
    ("collection-missing-in", b"module M; Unit F() { foreach (let item values) {} }", "syntax"),
    ("collection-missing-source", b"module M; Unit F() { foreach (in item in) {} }", "syntax"),
    ("collection-out-binder", b"module M; Unit F() { foreach (out item in values) {} }", "syntax"),
    ("collection-move-binder", b"module M; Unit F() { foreach (move item in values) {} }", "syntax"),
    ("collection-var-binder", b"module M; Unit F() { foreach (var item in values) {} }", "syntax"),
    ("collection-incomplete-type", b"module M; Unit F() { foreach (ref Box<T item in values) {} }", "syntax"),
    ("collection-unbraced-body", b"module M; Unit F() { foreach (let item in values) Consume(item); }", "syntax"),
    ("assert-missing-by-justification", b"module M; Unit F() { assert x == x by; }", "syntax"),
    ("assert-by-expression-missing-semicolon", b"module M; Unit F() { assert x == x by Lemma(x) }", "syntax"),
    ("assert-double-by", b"module M; Unit F() { assert x == x by Lemma(x) by Other(x); }", "syntax"),
    ("by-remains-reserved", b"module M; Unit F() { let by = 1; }", "syntax"),
    ("repeated-const-function", b"module M; public const const Nat F() => 1;", "syntax"),
    ("repeated-const-parameter", b"module M; Nat F(const const Nat value) => value;", "syntax"),
    ("repeated-const-lambda-parameter", b"module M; Nat F() => (const const Nat value) => value;", "syntax"),
    ("const-parameter-missing-type", b"module M; Nat F(const) => 0;", "syntax"),
    ("const-general-type-qualifier", b"module M; alias X = const Nat;", "syntax"),
    ("const-non-callable-declaration", b"module M; const record X {}", "syntax"),
    ("constant-missing-type", b"module M; public const Limit = 1;", "syntax"),
    ("constant-missing-initializer", b"module M; public const Nat Limit;", "syntax"),
    ("constant-missing-value", b"module M; public const Nat Limit = ;", "syntax"),
    ("constant-local-missing-type", b"module M; Unit F() { const Limit = 1; }", "syntax"),
    ("empty-parenthesized-type", b"module M; alias Empty = ();", "syntax"),
    ("noncanonical-range-loop", b"module M; Unit F() { for (let index in 0..count) {} }", "syntax"),
    ("missing-named-argument-value", b"module M; Nat F() => Call(value:);", "syntax"),
    ("missing-named-argument-label", b"module M; Nat F() => Call(: 1);", "syntax"),
    ("arrow-missing-expression", b"module M; Nat F() => ;", "syntax"),
    ("arrow-missing-semicolon", b"module M; Nat F() => 1", "syntax"),
    ("arrow-double-arrow", b"module M; Nat F() => => 1;", "syntax"),
    ("empty-parameter-trailing-comma", b"module M; Nat F(,) => 1;", "syntax"),
    ("double-parameter-comma", b"module M; Nat F(Nat value,,) => value;", "syntax"),
    ("empty-call-trailing-comma", b"module M; Nat F() => Call(,);", "syntax"),
    ("double-call-comma", b"module M; Nat F() => Call(1,,);", "syntax"),
    ("empty-generic-trailing-comma", b"module M; alias X<,> = Nat;", "syntax"),
    ("double-generic-comma", b"module M; alias X<T,,> = T;", "syntax"),
    ("empty-generic-arguments-comma", b"module M; alias X = Box<,>;", "syntax"),
    ("double-lambda-comma", b"module M; Nat F() => (left,,right) => left;", "syntax"),
    ("empty-lambda-comma", b"module M; Nat F() => (,) => 0;", "syntax"),
    ("empty-handler-comma", b"module M; Nat F() => handle (Run()) { , };", "syntax"),
    ("double-handler-comma", b"module M; Nat F() => handle (Run()) { return x => x,, };", "syntax"),
    ("grouped-singleton-not-product", b"module M; Nat F() => (value,);", "syntax"),
    ("typed-singleton-not-product", b"module M; alias X = (Nat,);", "syntax"),
    ("nullary-constructor-pattern-parentheses", b"module M; Unit F() { match (x) { None() => return; } }", "syntax"),
    ("qualified-nullary-constructor-pattern-parentheses", b"module M; Unit F() { match (x) { Result.None() => return; } }", "syntax"),
    ("lowercase-constructor-declaration", b"module M; public union Flag { ready; }", "syntax"),
    ("nullary-constructor-empty-parens", b"module M; public union Flag { Ready(); }", "syntax"),
    ("lowercase-constructor-pattern", b"module M; Unit F() { match (x) { some(y) => return; } }", "syntax"),
    ("qualified-lowercase-pattern", b"module M; Unit F() { match (x) { Result.none => return; } }", "syntax"),
    ("redundant-pattern-let", b"module M; Unit F() { let (let left, let right) = pair; }", "syntax"),
    ("typed-binder-in-contract-operand", b"module M; Nat F() requires ready && (Nat x) => x;", "syntax"),
    ("arithmetic-in-lambda-binder", b"module M; Nat F() => (x + 1) => x;", "syntax"),
    ("contract-let-needs-grouping", b"module M; Nat F() requires let x = 1 in x == 1 => 1;", "syntax"),
    ("contract-quantifier-needs-grouping", b"module M; Nat F() requires forall (Nat n) => n == n => 1;", "syntax"),
    ("quantifier-missing-guard", b"module M; theorem F() ensures forall (Nat n) when => true;", "syntax"),
    ("quantifier-missing-arrow", b"module M; theorem F() ensures exists (bool flag) when flag;", "syntax"),
    ("lambda-probe-comment-depth", b"module M; Nat F() => (" + b"/*" * 257 + b"*/" * 257 + b"x) => x;", "limit"),
    ("lambda-probe-delimiter-depth", b"module M; Nat F() => (" + b"(" * 257 + b"x" + b")" * 257 + b") => x;", "limit"),
    ("ghost-generic-missing-name", b"module M; alias A<ghost Nat> = Nat;", "syntax"),
    ("region-generic-missing-lifetime", b"module M; alias A<region r> = Nat;", "syntax"),
    ("effect-generic-missing-name", b"module M; alias A<effect> = Nat;", "syntax"),
    ("captures-generic-missing-name", b"module M; alias A<captures> = Nat;", "syntax"),
    ("grade-generic-missing-colon", b"module M; alias A<grade q NatExact> = Nat;", "syntax"),
    ("grade-generic-missing-domain", b"module M; alias A<grade q :> = Nat;", "syntax"),
    ("null-literal", b"module M; Unit F() { let value = null; }", "syntax"),
    ("null-binder", b"module M; Unit F() { let null = value; }", "syntax"),
    ("nullable-type", b"module M; alias A = Nat?;", "syntax"),
    ("nullable-parameter", b"module M; Unit F(Nat? value) {}", "syntax"),
    ("nullable-local", b"module M; Unit F() { let Nat? value = None; }", "syntax"),
    ("null-forgiving", b"module M; definition T F() => value!;", "syntax"),
    ("null-coalescing", b"module M; definition T F() => value??other;", "syntax"),
    ("null-conditional", b"module M; definition T F() => value?.Member;", "syntax"),
    ("pointer-declarator", b"module M; alias A = Nat*;", "syntax"),
    ("pointer-parameter-declarator", b"module M; Unit F(Nat* p) {}", "syntax"),
    ("pointer-member-arrow", b"module M; definition T F() => p->Member;", "syntax"),
    ("out-missing-type", b"module M; Unit F(out) {}", "syntax"),
    ("out-missing-argument", b"module M; Unit F() { Apply(out); }", "syntax"),
    ("out-incomplete-lifetime", b"module M; Unit F(out<'slot Nat value) {}", "syntax"),
    ("out-incomplete-local", b"module M; Unit F() { let out Nat = value; }", "syntax"),
    ("dereference-missing-operand", b"module M; definition T F() => *;", "syntax"),
    ("address-missing-operand", b"module M; definition T F() => &;", "syntax"),
    ("pointer-prefix-incomplete-group", b"module M; definition T F() => *(;", "syntax"),
    ("out-prefix-depth", b"module M; definition T F() => " + b"out " * 257 + b"value;", "limit"),
    ("pointer-prefix-depth", b"module M; definition T F() => " + b"*&" * 129 + b"value;", "limit"),
    ("expression-binding-missing-name", b"module M; definition T F() => let = value in value;", "syntax"),
    ("expression-binding-missing-initializer", b"module M; definition T F() => let value = in value;", "syntax"),
    ("expression-binding-missing-delimiter", b"module M; definition T F() => let value = source value;", "syntax"),
    ("expression-binding-missing-body", b"module M; definition T F() => let value = source in;", "syntax"),
    ("expression-binding-statement-terminator", b"module M; definition T F() => let value = source; in value;", "syntax"),
    ("expression-binding-mutable-keyword", b"module M; definition T F() => var value = source in value;", "syntax"),
    ("expression-binding-missing-annotation-name", b"module M; definition T F() => let ref T = source in value;", "syntax"),
    ("expression-binding-incomplete-grade", b"module M; definition T F() => let value @ = source in value;", "syntax"),
    ("expression-binding-incomplete-pattern", b"module M; definition T F() => let Some(let) = source in value;", "syntax"),
    ("expression-binding-pattern-grade", b"module M; definition T F() => let Some(x) @ q = source in x;", "syntax"),
    ("expression-binding-body-depth", b"module M; definition T F() => " + b"let value = source in " * 257 + b"value;", "limit"),
    ("expression-binding-initializer-depth", b"module M; definition T F() => " + b"let value = " * 257
     + b"source" + b" in value" * 257 + b";", "limit"),
    ("operator-value-missing-close", b"module M; definition T F() => (+;", "syntax"),
    ("operator-value-mixed-symbols", b"module M; definition T F() => (+*);", "syntax"),
    ("operator-value-plus-operand", b"module M; definition T F() => (+ 1);", "syntax"),
    ("operator-value-assignment", b"module M; definition T F() => (=);", "syntax"),
    ("operator-value-range", b"module M; definition T F() => (..);", "syntax"),
    ("operator-value-propagation", b"module M; definition T F() => (?);", "syntax"),
    ("operator-value-keyword", b"module M; definition T F() => (await);", "syntax"),
    ("operator-generic-missing-close", b"module M; definition T F() => Apply<(+>();", "syntax"),
    ("operator-generic-doubled-comma", b"module M; definition T F() => Apply<(+),,>();", "syntax"),
    ("operator-group-depth", b"module M; definition T F() => " + b"(" * 257
     + b"(+)" + b")" * 257 + b";", "limit"),
    ("local-constructor-incomplete-argument", b"module M; Unit F() { let Some(let) = value; }", "syntax"),
    ("local-constructor-doubled-comma", b"module M; Unit F() { var Some(x,,) = value; }", "syntax"),
    ("local-constructor-missing-initializer", b"module M; Unit F() { let Some(x) = ; }", "syntax"),
    ("local-constructor-grade", b"module M; Unit F() { let Some(x) @ q = value; }", "syntax"),
    ("local-nullary-constructor-pattern-parentheses", b"module M; Unit F() { let Empty() = value; }", "syntax"),
    ("local-qualified-nullary-constructor-pattern-parentheses", b"module M; Unit F() { let Result.Empty() = value; }", "syntax"),
    ("local-lowercase-constructor-pattern", b"module M; Unit F() { let some(x) = value; }", "syntax"),
    ("local-pattern-incomplete-group", b"module M; Unit F() { let (let x = value; }", "syntax"),
    ("local-pattern-group-trailing-comma", b"module M; Unit F() { let ((x),) = value; }", "syntax"),
    ("group-pattern-missing-close", b"module M; Unit F() { match (x) { (Some(value) => return; } }", "syntax"),
    ("local-constructor-pattern-depth", b"module M; Unit F() { let " + b"Some(" * 257
     + b"value" + b")" * 257 + b" = source; }", "limit"),
    ("local-group-pattern-depth", b"module M; Unit F() { let " + b"(" * 257
     + b"value" + b")" * 257 + b" = source; }", "limit"),
    ("local-pattern-syntax-depth", b"module M; Unit F() { let " + b"Some((" * 126
     + b"value" + b"))" * 126 + b" = source; }", "limit"),
    *((f"nonassociative-{name}", b"module M; definition T F() => 1 " + symbol
       + b" 2 " + symbol + b" 3;", "syntax")
      for name, symbol in (("unequal", b"!="), ("range", b".."))),
    ("computed-type-missing-value", b"module M; alias A = type[];", "syntax"),
    ("computed-type-missing-close", b"module M; alias A = type[Family();", "syntax"),
    ("computed-type-wrong-delimiter", b"module M; alias A = type(Family());", "syntax"),
    ("computed-type-generic-missing-value", b"module M; alias A = Box<type[]>;", "syntax"),
    ("computed-type-local-missing-binder", b"module M; Unit F() { type[Family()] = value; }", "syntax"),
    ("computed-type-lambda-missing-binder", b"module M; Unit F() { let f = (type[Family()]) => value; }", "syntax"),
    ("computed-type-lookahead-depth", b"module M; Unit F() { type[" + b"(" * 257
     + b"Family()" + b")" * 257 + b"] local = value; }", "limit"),
    ("alias-missing-law", b"module M; alias A<T> requires = T;", "syntax"),
    ("alias-law-after-definition", b"module M; alias A = T requires Law(T);", "syntax"),
    ("alias-missing-effect", b"module M; alias A ~> = T;", "syntax"),
    ("effect-family-missing-law", b"module M; effect E<T> requires { Nat Get(); }", "syntax"),
    ("effect-family-missing-invariant", b"module M; effect E invariant { Nat Get(); }", "syntax"),
    ("effect-family-law-semicolon", b"module M; effect E requires Ready(); { Nat Get(); }", "syntax"),
    ("literal-pattern-missing-arrow", b'module M; Nat F() { return match (x) { "ready" 1, }; }', "syntax"),
    ("literal-pattern-unterminated-string", b'module M; Nat F() { return match (x) { "ready => 1, }; }', "syntax"),
    ("literal-pattern-empty-character", b"module M; Unit F() { match (x) { '' => return; } }", "syntax"),
    ("empty-match-missing-group-close", b"module M; definition T F() => (match (x) {};", "syntax"),
    ("empty-match-missing-motive-name", b"module M; definition T F() => (match (x) as : T {});", "syntax"),
    ("empty-match-missing-motive-type", b"module M; definition T F() => (match (x) as p : {});", "syntax"),
    ("empty-match-missing-motive-colon", b"module M; definition T F() => (match (x) as p T {});", "syntax"),
    ("empty-match-ungrouped-operator", b"module M; definition Nat F() => match (x) {} + 1;", "syntax"),
    ("empty-match-ungrouped-postfix", b"module M; definition Nat F() => match (x) {}.Member();", "syntax"),
    ("local-inferred-missing-grade", b"module M; Unit F() { let value @ = Make(); }", "syntax"),
    ("local-var-missing-grade", b"module M; Unit F() { var Nat value @ = Make(); }", "syntax"),
    ("local-bare-missing-grade", b"module M; Unit F() { Nat value @ = Make(); }", "syntax"),
    ("local-grade-after-initializer", b"module M; Unit F() { let value = Make() @ q; }", "syntax"),
    ("local-grade-without-initializer", b"module M; Unit F() { let value @ q; }", "syntax"),
    ("local-pattern-grade", b"module M; Unit F() { let (x, y) @ q = Pair(); }", "syntax"),
    ("nullary-pattern-grade", b"module M; Nat F() => match (x) { None @ q => 0, };", "syntax"),
    ("wildcard-pattern-grade", b"module M; Nat F() => match (x) { _ @ q => 0, };", "syntax"),
    ("constructor-pattern-grade", b"module M; Nat F() => match (x) { Box(y) @ q => 0, };", "syntax"),
    ("incomplete-pattern-grade", b"module M; Nat F() => match (x) { Box(y @) => 0, };", "syntax"),
    ("incomplete-motive-grade", b"module M; Nat F() => match (x) as whole @ : Nat { _ => 0, };", "syntax"),
    ("incomplete-foreach-grade", b"module M; Unit F() { foreach (let x @ in xs) {} }", "syntax"),
    ("shared-ref-missing-operand", b"module M; Unit F() { let x = shared ref; }", "syntax"),
    ("shared-ref-missing-type", b"module M; Unit F(shared ref) {}", "syntax"),
    ("bare-shared-type-modifier", b"module M; Unit F(shared T x) {}", "syntax"),
    ("local-grade-lookahead-depth", b"module M; Unit F() { Nat value @ " + b"(" * 257
     + b"q" + b")" * 257 + b" = Make(); }", "limit"),
    ("domain-incomplete-telescope", b"module M; domain Product<A,,> {}", "syntax"),
    ("domain-incomplete-law", b"module M; domain Product<A> requires {}", "syntax"),
    ("domain-missing-carrier-member", b"module M; alias A = D.;", "syntax"),
    ("domain-member-without-value", b"module M; Unit F() { D.add(); let value = D.; }", "syntax"),
    ("disposal-clause-missing-binder", b"module M; Unit F() { handle (Run()) { dispose => Cleanup(); }; }", "syntax"),
    ("disposal-clause-missing-arrow", b"module M; Unit F() { handle (Run()) { dispose reason Cleanup(reason), }; }", "syntax"),
    ("disposal-clause-missing-body", b"module M; Unit F() { handle (Run()) { dispose reason =>, }; }", "syntax"),
    ("disposal-clause-semicolon-separator", b"module M; Unit F() { handle (Run()) { dispose reason => Cleanup(reason); }; }", "syntax"),
    ("disposal-clause-body-depth", b"module M; Unit F() { handle (Run()) { dispose reason => "
     + b"{" * 257 + b"return ();" + b"}" * 257 + b", }; }", "limit"),
    ("generic-callable-missing-result", b"module M; Unit F() { let Box<Fn() ->> value = source; }", "syntax"),
    ("generic-callable-broken-arrow", b"module M; Unit F() { let Box<Fn() - > Nat> value = source; }", "syntax"),
    ("generic-callable-missing-contract-value", b"module M; Unit F() { let Box<Fn() -> Nat with { restores; }> value = source; }", "syntax"),
    ("generic-callable-contract-lookahead-depth", b"module M; Unit F() { Box<Fn() -> Nat with "
     + b"{" * 257 + b"requires Ready();" + b"}" * 257 + b"> value = source; }", "limit"),
    ("bare-scalar-local", b"module M; public Unit F() { Nat local = 1; }", "syntax"),
    ("bare-generic-local", b"module M; public Unit F(Span<byte> target) { Span<byte> local = target; }", "syntax"),
    ("bare-structural-local", b"module M; public Unit F() { (owned Packet, tracked Receipt) package = source; }", "syntax"),
    ("ungrouped-callable-kind", b"module M; alias A<F : Fn() -> Nat> = F;", "syntax"),
    ("ungrouped-associated-callable-kind", b"module M; interface F { type A : Fn() -> Nat; }", "syntax"),
    ("ungrouped-callable-type-expression", b"module M; definition Type<u> F() => type Fn() -> Nat;", "syntax"),
    ("typed-callable-statement-missing-body", b"module M; Unit F() { Fn() -> Nat =>; }", "syntax"),
    ("typed-callable-argument-missing-body", b"module M; Unit F() { Apply(Fn() -> Nat =>); }", "syntax"),
    ("typed-callable-return-missing-body", b"module M; Unit F() { let f = Fn() -> (Fn() -> Nat) =>; }", "syntax"),
    ("type-binder-missing-kind", b"module M; alias Box<T :> = T;", "syntax"),
    ("type-binder-missing-name", b"module M; alias Box<: Type<u>> = T;", "syntax"),
    ("associated-missing-kind", b"module M; interface F { type Value :; }", "syntax"),
    ("associated-missing-law", b"module M; interface F { type Value : Type<u> requires; }", "syntax"),
    ("associated-kind-after-law", b"module M; interface F { type Value requires Stable(T) : Type<u>; }", "syntax"),
    ("type-expression-missing-type", b"module M; definition Type<u> F() => type;", "syntax"),
    ("type-expression-missing-component", b"module M; definition Type<u> F() => type (T,);", "syntax"),
    ("type-expression-incomplete-callable", b"module M; definition Type<u> F() => type Fn(T) ->;", "syntax"),
    ("typed-lambda-missing-result", b"module M; Unit F() { let f = Fn(T x) -> => x; }", "syntax"),
    ("typed-lambda-missing-arrow", b"module M; Unit F() { let f = Fn(T x) -> T x; }", "syntax"),
    ("typed-lambda-missing-body", b"module M; Unit F() { let f = FnOnce(T x) -> T =>; }", "syntax"),
    ("typed-lambda-missing-local-region", b"module M; Unit F() { let f = Fn<region>(T x) -> T => x; }", "syntax"),
    ("typed-lambda-incomplete-law", b"module M; Unit F() { let f = Fn(T x) -> T with { restores; } => x; }", "syntax"),
    ("typed-lambda-undelimited-law", b"module M; Unit F() { let f = Fn(T x) -> T requires Valid(x) => x; }", "syntax"),
    ("sum-missing-law", b"module M; union Result<T> requires { Ok(T value); }", "syntax"),
    ("constructor-missing-law", b"module M; union Result { Ok : Result ensures; }", "syntax"),
    ("constructor-result-after-law", b"module M; union Result { Ok ensures Ready() : Result; }", "syntax"),
    ("definition-missing-law", b"module M; definition Nat F() requires => 0;", "syntax"),
    ("predicate-removed", b"module M; predicate P(Nat n) = true;", "syntax"),
    ("calc-legacy-assert", b"module M; lemma L() ensures true proof { calc { assert true == true; } }", "syntax"),
    ("calc-wrong-keyword", b"module M; lemma L() ensures true proof { chain { n; == n; } }", "syntax"),
    ("calc-missing-step", b"module M; lemma L() ensures true proof { calc { n; } }", "syntax"),
    ("calc-missing-separator", b"module M; lemma L() ensures true proof { calc { n == n; } }", "syntax"),
    ("calc-unequal", b"module M; lemma L() ensures true proof { calc { a; != b; } }", "syntax"),
    ("calc-turn", b"module M; lemma L() ensures true proof { calc { a; < b; == c; >= d; } }", "syntax"),
    ("calc-ungrouped-comparison", b"module M; lemma L() ensures true proof { calc { a; == b == c; } }", "syntax"),
    ("calc-extra-terminator", b"module M; lemma L() ensures true proof { calc { a; == b; }; }", "syntax"),
    ("calc-placeholder", b"module M; lemma L() ensures true proof { calc { a; _ == b; } }", "syntax"),
    ("calc-assignment", b"module M; lemma L() ensures true proof { calc { a; = b; } }", "syntax"),
    ("literal-generic-missing-neighbor", b"module M; alias A = Indexed<true,,>;", "syntax"),
    ("typed-callable-generic-depth", b"module M; Unit F() { let f = Fn<T : "
     + b"Box<" * 257 + b"T" + b">" * 257 + b">() -> T => value; }", "limit"),
    ("effect-missing-precondition", b"module M; effect E { Nat Get() requires; }", "syntax"),
    ("effect-missing-restoration", b"module M; effect E { Nat Get() resumes(1) restores; }", "syntax"),
    ("effect-missing-effects", b"module M; effect E { Nat Get() ~>; }", "syntax"),
    ("effect-missing-contract-terminator", b"module M; effect E { Nat Get() ensures Ready(result) }", "syntax"),
    ("effect-resumes-after-contract", b"module M; effect E { Nat Get() requires Ready() resumes(1); }", "syntax"),
    ("container-missing-law", b"module M; interface Repeatable<T> requires {}", "syntax"),
    ("container-missing-invariant", b"module M; record Cell<T> invariant {}", "syntax"),
    ("container-contract-semicolon", b"module M; interface I requires Law(); {}", "syntax"),
    ("handler-missing-capability", b"module M; Nat F() { return handle (Read()) as {}; }", "syntax"),
    ("handler-capability-before-expression", b"module M; Nat F() { return handle as chosen (Read()) {}; }", "syntax"),
    ("handler-capability-type-annotation", b"module M; Nat F() { return handle (Read()) as chosen : E {}; }", "syntax"),
    ("shallow-missing-capability", b"module M; Nat F() { return handle shallow (Read()) as {}; }", "syntax"),
    ("rehandle-missing-capability", b"module M; Nat F() { return rehandle (resume k(0)) as {}; }", "syntax"),
    ("handler-double-capability", b"module M; Nat F() { return handle (Read()) as first as second {}; }", "syntax"),
    ("missing-match-motive-binder", b"module M; public Nat F() { return match (x) as : Nat { _ => 0, }; }", "syntax"),
    ("missing-match-motive-colon", b"module M; public Nat F() { return match (x) as p Nat { _ => 0, }; }", "syntax"),
    ("missing-match-motive-type", b"module M; public Nat F() { return match (x) as p : { _ => 0, }; }", "syntax"),
    ("empty-expression-match-missing-body", b"module M; public Nat F() { return match (x); }", "syntax"),
    ("expression-match-colon-arm", b"module M; public Nat F() { return match (x) { case _ : 0; }; }", "syntax"),
    ("expression-match-mixed-arms", b"module M; public Nat F() { return match (x) { true => 0, case false : 1; }; }", "syntax"),
    ("statement-match-case-colon-arm", b"module M; public Unit F() { match (x) { case Ok(v): return; } }", "syntax"),
    ("statement-match-case-arrow-arm", b"module M; public Unit F() { match (x) { case Ok(v) => return; } }", "syntax"),
    ("statement-match-colon-arm", b"module M; public Unit F() { match (x) { Ok(v): return; } }", "syntax"),
    ("expression-match-missing-value", b"module M; public Nat F() { return match (x) { _ => , }; }", "syntax"),
    ("expression-match-missing-comma", b"module M; public Nat F() { return match (x) { true => 0 false => 1 }; }", "syntax"),
    ("match-motive-depth", b"module M; public Nat F() { return match (x) as p : "
     + b"Box<" * 257 + b"Nat" + b">" * 257 + b" { _ => 0, }; }", "limit"),
    ("field-missing-grade", b"module M; record Box { Nat Value @; }", "syntax"),
    ("field-grade-after-initializer", b"module M; record Box { Nat Value = 0 @ q; }", "syntax"),
    ("impl-incomplete-telescope", b"module M; impl<T,,> T : Dup {}", "syntax"),
    ("impl-incomplete-contract", b"module M; impl<T> T : Dup requires {}", "syntax"),
    ("impl-ungrouped-callable", b"module M; impl Fn() -> Nat ~> Read : ICallable requires Reusable(Read) {}", "syntax"),
    ("callable-incomplete-telescope", b"module M; alias F = Fn<region>() -> Nat;", "syntax"),
    ("callable-incomplete-law-block", b"module M; alias F = Fn() -> Nat with { requires Ready() };", "syntax"),
    ("effect-arrow-empty-declaration", b"module M; Unit F() ~> ;", "syntax"),
    ("retired-declaration-effects", b"module M; Unit F() effects reads(x), writes(y);", "syntax"),
    ("retired-callable-effects", b"module M; alias F = Fn() -> Nat effects(Read, Write);", "syntax"),
    ("retired-empty-callable-effects", b"module M; alias F = Fn() -> Nat effects();", "syntax"),
    ("effect-label-on-declaration", b"module M; Unit F() effect: reads(x), writes(y);", "syntax"),
    ("effect-arrow-split", b"module M; Unit F() ~ > none;", "syntax"),
    ("effect-arrow-empty-callable", b"module M; alias F = Fn() -> Nat ~> ();", "syntax"),
    ("effect-arrow-ungrouped-comma", b"module M; alias F = Fn() -> Nat ~> Read, Write;", "syntax"),
    ("effect-arrow-expression", b"module M; Nat F() => 1 ~> none;", "syntax"),
    ("callable-law-without-delimiter", b"module M; alias F = Fn() -> Nat with requires Ready();", "syntax"),
    ("incomplete-callable-binder", b"module M; alias F = Fn(Nat n,, ) -> Nat;", "syntax"),
    ("incomplete-callable-grade", b"module M; alias F = Fn(Nat n @) -> Nat;", "syntax"),
    ("incomplete-lambda-grade", b"module M; public Unit F() { let f = (Nat n @) => n; }", "syntax"),
    ("incomplete-generic-alias", b"module M; alias F<T,,> = T;", "syntax"),
    ("singleton-product-type", b"module M; alias P = (Nat,);", "syntax"),
    ("singleton-product-value", b"module M; public Unit F() { let p = (1,); }", "syntax"),
    ("singleton-product-pattern", b"module M; public Unit F() { let (x,) = p; }", "syntax"),
    ("inline-product-comma", b"module M; Unit F() { let (x, y,) = p; }", "syntax"),
    ("multiline-product-no-comma", b"module M; Unit F() { var (x,\n y) = p; }", "syntax"),
    ("incomplete-product-binding", b"module M; public Unit F() { let (x, let) = p; }", "syntax"),
    ("missing-product-value", b"module M; public Unit F() { let (x, y) = ; }", "syntax"),
    ("product-type-depth", b"module M; alias P = " + b"(Nat," * 257
     + b"Nat" + b")" * 257 + b";", "limit"),
    ("product-pattern-depth", b"module M; public Unit F() { match (p) { "
     + b"(x," * 257 + b"()" + b")" * 257 + b" => return; } }", "limit"),
    ("graded-lambda-lookahead-depth", b"module M; public Unit F() { let f = (Nat n @ "
     + b"(" * 257 + b"q" + b")" * 257 + b") => n; }", "limit"),
    ("grade-callback-block-lookahead-depth", b"module M; public Unit F() { let f = (Nat x @ Grade.Of((Nat n) => "
     + b"{" * 257 + b"return n;" + b"}" * 257 + b")) => x; }", "limit"),
    ("grouped-type-lookahead-depth", b"module M; public Unit F() { "
     + b"(" * 257 + b"Nat" + b")" * 257 + b" local = value; }", "limit"),
    ("missing-generic-argument", b"module M; public Result<Packet,,> Parse();", "syntax"),
    ("incomplete-record", b"module M; public record Packet(Nat Count", "syntax"),
    ("incomplete-handler", b"module M; public Nat F() { return handle (G()) { return x =>", "syntax"),
    ("missing-effect-result", b"module M; public effect E { Choose() resumes(1); }", "syntax"),
    ("missing-match-colon", b"module M; public Unit F() { match (x) { Ok(x) return; } }", "syntax"),
    ("incomplete-cancel", b"module M; public async Nat F() { return 0; } on cancel", "syntax"),
    ("unterminated-string", b'module M; public Unit F() { let text = "unterminated', "syntax"),
    ("unterminated-raw-string", b'module M; public Unit F() { let text = """unterminated ""; }', "syntax"),
    ("raw-string-excess-closing-quotes", b'module M; public Unit F() { let text = """raw""""; }', "syntax"),
    ("raw-string-opening-line-text", b'module M; public Unit F() { let text = """text\n"""; }', "syntax"),
    ("raw-string-closing-not-own-line", b'module M; public Unit F() { let text = """\n  text """; }', "syntax"),
    ("raw-string-underindented-content", b'module M; public Unit F() { let text = """\n  short\n    """; }', "syntax"),
    ("unterminated-interpolated-string", b'module M; public Unit F() { b.Write($"unterminated); }', "syntax"),
    ("interpolated-empty-hole", b'module M; public Unit F() { b.Write($"empty {}"); }', "syntax"),
    ("interpolated-chained-comparison", b'module M; public Unit F() { b.Write($"{a < b > c}"); }', "syntax"),
    ("interpolated-whitespace-hole", b'module M; public Unit F() { b.Write($"empty {   }"); }', "syntax"),
    ("interpolated-empty-specifier", b'module M; public Unit F() { b.Write($"spec {x:}"); }', "syntax"),
    ("interpolated-whitespace-specifier", b'module M; public Unit F() { b.Write($"spec {x: x2}"); }', "syntax"),
    ("interpolated-unescaped-close-brace", b'module M; public Unit F() { b.Write($"bad }"); }', "syntax"),
    ("interpolated-unclosed-hole", b'module M; public Unit F() { b.Write($"bad {x"); }', "syntax"),
    ("interpolated-pattern-disallowed", b'module M; public Unit F() { match (x) { $"bad {y}" => return; } }', "syntax"),
    ("interpolated-hole-delimiter-limit", b'module M; public Unit F() { b.Write($"{'
     + b"(" * 256 + b"x" + b")" * 256 + b'}"); }', "limit"),
    ("unterminated-comment", b"module M; /* unterminated {", "syntax"),
    ("non-monotonic-lt-gt", b"module M; public bool F() { return a < b > c; }", "syntax"),
    ("non-monotonic-le-ge", b"module M; public bool F() { return a <= b >= c; }", "syntax"),
    ("non-monotonic-gt-lt", b"module M; public bool F() { return a > b < c; }", "syntax"),
    ("non-monotonic-eq-lt-gt", b"module M; public bool F() { return a == b < c > d; }", "syntax"),
    ("chained-ne-all", b"module M; public bool F() { return a != b != c; }", "syntax"),
    ("chained-eq-ne", b"module M; public bool F() { return a == b != c; }", "syntax"),
    ("chained-lt-ne", b"module M; public bool F() { return a < b != c; }", "syntax"),
    ("chained-ne-lt", b"module M; public bool F() { return a != b < c; }", "syntax"),
    ("chained-lt-is", b"module M; public bool F() { return a < b is Some(_); }", "syntax"),
    ("generic-looking-comparison-group", b"module M; public bool F() { return (a < b > c); }", "syntax"),
    ("generic-looking-comparison-argument", b"module M; public Unit F() { Call(a < b > c, x); }", "syntax"),
    ("bare-generic-before-greater", b"module M; public bool F() { return Identity<Nat> > value; }", "syntax"),
    ("bare-generic-before-plus", b"module M; public Nat F() { return Identity<Nat> + value; }", "syntax"),
    ("incomplete-bare-generic-member", b"module M; public Nat F() { return Identity<Nat>.; }", "syntax"),
    ("retired-generic-call", b"module M; public Nat F() { return Identity::<Nat>(value); }", "syntax"),
    ("retired-generic-member", b"module M; public Nat F() { return Identity::<Nat>.Value; }", "syntax"),
    ("retired-interface-constraint-call", b"module M; T F<T>(T x) where ISized(type T) => x;", "syntax"),
    ("retired-proposition-where", b"module M; Nat F(Nat x) where x > 0 => x;", "syntax"),
    ("constraint-omits-binder", b"module M; T F<T>(T x) where ISized<T> => x;", "syntax"),
    ("constraint-missing-bound", b"module M; T F<T>(T x) where T : => x;", "syntax"),
    ("constraint-trailing-comma", b"module M; T F<T>(T x) where T : ISized, => x;", "syntax"),
    ("constraint-uses-conjunction", b"module M; T F<T>(T x) where T : ISized && ICopy => x;", "syntax"),
    ("constraint-on-loop", b"module M; Unit F<T>() { while (true) where T : ISized {} }", "syntax"),
    ("if-expression-missing-else", b"module M; definition Nat F(bool c) => if (c) 1;", "syntax"),
    ("if-expression-missing-condition", b"module M; definition Nat F() => if () 1 else 2;", "syntax"),
    ("if-expression-missing-then", b"module M; definition Nat F(bool c) => if (c) else 2;", "syntax"),
    ("if-expression-unparenthesized-condition", b"module M; definition Nat F(bool c) => if c 1 else 2;", "syntax"),
    ("labeled-pattern-missing-pattern", b"module M; Unit F() { let Some(value:) = x; }", "syntax"),
    ("labeled-pattern-missing-label", b"module M; Unit F() { let Some(: value) = x; }", "syntax"),
    ("with-expression-empty-updates", b"module M; definition S F(S s) => s with {};", "syntax"),
    ("with-expression-missing-value", b"module M; definition S F(S s) => s with { Count = };", "syntax"),
    ("with-expression-missing-equal", b"module M; definition S F(S s) => s with { Count : 1 };", "syntax"),
    ("let-else-bare-identifier", b"module M; Unit F() { let x = source else { return; } }", "syntax"),
    ("let-else-unbraced-body", b"module M; Unit F() { let Some(x) = source else return; }", "syntax"),
    ("let-else-missing-body", b"module M; Unit F() { let Some(x) = source else; }", "syntax"),
    ("property-async-modifier", b"module M; record S { public async usize Length => 0usize; }", "syntax"),
    ("property-const-modifier", b"module M; record S { public const usize Length => 0usize; }", "syntax"),
    ("property-effects-clause", b"module M; record S { public usize Length ~> reads(this) => 0usize; }", "syntax"),
    ("property-missing-body", b"module M; record S { public usize Length => ; }", "syntax"),
    ("named-invariant-missing-name", b"module M; record S invariant : Valid(this) {}", "syntax"),
    ("named-invariant-missing-value", b"module M; record S invariant Clause: {}", "syntax"),
    ("named-requires-missing-value", b"module M; Unit F() requires Clause: {}", "syntax"),
    ("named-ensures-missing-name", b"module M; Unit F() ensures : true {}", "syntax"),
    ("open-lifts-missing-clauses", b"module M; Unit F(ref S s) { open (ref s) lifts {} }", "syntax"),
    ("open-lifts-leading-comma", b"module M; Unit F(ref S s) { open (ref s) lifts , Clause {} }", "syntax"),
    ("open-lifts-double-comma", b"module M; Unit F(ref S s) { open (ref s) lifts A,, B {} }", "syntax"),
    ("open-without-lifts", b"module M; Unit F(ref S s) { open (ref s) { Touch(in s); } }", "syntax"),
    ("scope-lifts-retired", b"module M; Unit F(ref S s) { scope (ref s) lifts Clause { Touch(in s); } }", "syntax"),
    ("lifts-remains-reserved", b"module M; Unit F() { let lifts = 1; }", "syntax"),
    ("open-is-reserved", b"module M; Unit F() { let open = 1; }", "syntax"),
    ("legacy-trait-keyword-refused", b"module M; public trait Eq<T> { bool Equal(T other); }", "syntax"),
    ("legacy-operation-keyword-refused", b"module M; public interface Storage { operation This Read(); }", "syntax"),
    ("legacy-proof-signature-refused", b"module M; public interface Storage { proof ReadLaw; }", "syntax"),
    ("legacy-theorem-colon-refused", b"module M; public theorem T(): true;", "syntax"),
    ("external-parameter-label-removed", b"module M; Nat Read(Nat index as offset) => index;", "syntax"),
    ("legacy-lemma-colon-refused", b"module M; public lemma L(Nat n): n == n proof { assert n == n; }", "syntax"),
    ("theorem-missing-ensures", b"module M; public theorem T(Nat n) requires n > 0;", "syntax"),
    ("theorem-requires-after-ensures", b"module M; public theorem T(Nat n) ensures n > 0 requires n > 0;", "syntax"),
    ("handle-keyword-parameter-refused", b"module M; public Unit F(Handle handle);", "syntax"),
    ("struct-retired", b"module M; public struct Empty {}", "syntax"),
    ("retired-plural-effect-set", b"module M; public effects Raw = calls(Print);", "syntax"),
    ("retired-plural-effect-block", b"module M; Unit F() { effects (!Raw) { return; } }", "syntax"),
    ("retired-plural-effect-identifier", b"module M; Nat F(Nat effects) => effects;", "syntax"),
    ("void-retired", b"module M; public void F() {}", "syntax"),
    ("trailing-input", b"module M; public Unit F(); garbage", "syntax"),
    ("distinct-missing-type", b"module M; public distinct Port = ;", "syntax"),
    ("distinct-missing-equal", b"module M; public distinct Port u16;", "syntax"),
    ("distinct-const-modifier", b"module M; public const distinct Port = u16;", "syntax"),
    ("using-empty-header", b"module M; Unit F() { using () {} }", "syntax"),
    ("using-paren-var-refused", b"module M; Unit F() { using (var h = Open()) { Read(in h); } }", "syntax"),
    ("pipe-missing-rhs", b"module M; Nat F(Nat x) => x |> ;", "syntax"),
    ("match-guard-missing-expression", b"module M; Nat F(Option<Nat> x) => match (x) { Some(v) when => v, None => 0 };", "syntax"),
    ("when-as-identifier", b"module M; Nat F(Nat when) => when;", "syntax"),
    ("irrefutable-let-pin-pattern", b"module M; Unit F(Nat x, Nat expected) { let == expected = x; }", "syntax"),
    ("pin-pattern-missing-expression", b"module M; Nat F(Nat x) => match (x) { == => 0, _ => 1 };", "syntax"),
    ("pin-pattern-with-grade", b"module M; Nat F(Nat x, Nat expected) => match (x) { == expected @ q => 0, _ => 1 };", "syntax"),
    ("match-guard-unparenthesized-lambda", b"module M; Nat F(Option<Nat> x) => match (x) { Some(v) when y => y + 1 => v, None => 0 };", "syntax"),
    ("as-pattern-wildcard-binder", b"module M; Nat F(Option<Nat> x) => match (x) { Some(v) as _ => v, None => 0 };", "syntax"),
    ("as-pattern-uppercase-binder", b"module M; Nat F(Option<Nat> x) => match (x) { Some(v) as Whole => v, None => 0 };", "syntax"),
    ("as-pattern-qualified-binder", b"module M; Nat F(Option<Nat> x) => match (x) { Some(v) as Mod.whole => v, None => 0 };", "syntax"),
    ("as-pattern-bare-local-binder", b"module M; Unit F(Nat x) { let y as z = x; }", "syntax"),
    ("invalid-utf8", b"// invalid \xff\nmodule M; public Unit F();", "encoding"),
    ("literal-limit", b"module M; public Nat F() { return " + b"9" * 257 + b"; }", "limit"),
    ("hex-literal-limit", b"module M; public Nat F() { return 0x" + b"f" * 257 + b"; }", "limit"),
    ("binary-literal-limit", b"module M; public Nat F() { return 0b" + b"1" * 257 + b"; }", "limit"),
    ("delimiter-limit", b"module M; public Nat F() { return " + b"(" * 2000 + b"0" + b")" * 2000 + b"; }", "limit"),
    ("generic-annotation-lookahead-limit", b"module M; public Unit F() { " + b"Box<" * 257
     + b"Nat" + b">" * 257 + b" local = value; }", "limit"),
    ("syntax-depth-limit", b"module M; public Nat F() { return " + b" + ".join([b"1"] * 2000) + b"; }", "limit"),
    ("source-limit", b" " * (MAX_SOURCE_BYTES + 1), "limit"),
)


def _object(value: Json, description: str) -> dict[str, Json]:
    if not isinstance(value, dict):
        raise TypeError(f"surface fixture lacks {description}")
    # Payload-role oracles inspect expressions; _argument_roles independently
    # validates every located wrapper before these assertions run.
    if value.get("kind") == "argument":
        return _object(value.get("value"), description)
    return value


def _argument_roles(source: bytes, result: dict[str, Json]) -> None:
    """Independently bind each call's labels, payloads and delimiters to bytes."""
    for call in nodes(result.get("ast")):
        if call.get("kind") != "call":
            continue
        arguments = _sequence(call.get("arguments"), "located call arguments")
        raw_callee = call.get("callee")
        if not isinstance(raw_callee, dict):
            raise TypeError("surface call has no callee")
        callee_span = _sequence(raw_callee.get("span"), "callee span")
        call_span = _sequence(call.get("span"), "call span")
        cursor = trivia_end(source, cast("int", callee_span[1]), block_comments=True)
        if source[cursor:cursor + 1] != b"(":
            raise ValueError("surface call opening differs from source")
        cursor = trivia_end(source, cursor + 1, block_comments=True)
        for index, raw in enumerate(arguments):
            if not isinstance(raw, dict) or set(raw) != {"kind", "span", "label", "value"} or raw.get("kind") != "argument":
                raise ValueError("surface call argument lost its located label/value role")
            span = _sequence(raw.get("span"), "argument span")
            value = raw.get("value")
            if not isinstance(value, dict):
                raise TypeError("surface argument has no value")
            value_span = _sequence(value.get("span"), "argument value span")
            if span[0] != cursor or span[1] != value_span[1]:
                raise ValueError("surface call leaves argument bytes uncovered")
            label = raw.get("label")
            if label is None:
                if span != value_span:
                    raise ValueError("surface positional argument span differs")
            else:
                if not isinstance(label, dict) or set(label) != {"text", "span"}:
                    raise ValueError("surface argument label lost its name role")
                label_span = _sequence(label.get("span"), "argument label span")
                if (label_span[0] != span[0]
                        or source[cast("int", label_span[0]):cast("int", label_span[1])].decode() != label.get("text")):
                    raise ValueError("surface argument label differs from source")
                colon = trivia_end(source, cast("int", label_span[1]), block_comments=True)
                if (source[colon:colon + 1] != b":"
                        or trivia_end(source, colon + 1, block_comments=True) != value_span[0]):
                    raise ValueError("surface argument label delimiter differs")
            cursor = trivia_end(source, cast("int", span[1]), block_comments=True)
            if index < len(arguments) - 1:
                if source[cursor:cursor + 1] != b",":
                    raise ValueError("surface call argument separator differs")
                cursor = trivia_end(source, cursor + 1, block_comments=True)
        if arguments and source[cursor:cursor + 1] == b",":
            cursor = trivia_end(source, cursor + 1, block_comments=True)
        if source[cursor:cursor + 1] != b")" or cursor != cast("int", call_span[1]) - 1:
            raise ValueError("surface call closing differs or leaves uncovered arguments")


def _readable_call_roles(result: dict[str, Json]) -> None:
    calls = [node for node in nodes(result.get("ast")) if node.get("kind") == "call"]
    transfer = next(node for node in calls if _texts(node.get("callee")) == ["Transfer"])
    arguments = _sequence(transfer.get("arguments"), "explicit loan arguments")
    if len(arguments) != 4:
        raise ValueError("surface labeled transfer changed its arity")
    for raw, label, mode in zip(arguments, ("input", "target", "output", "owner"), ("in", "ref", "out", "move"), strict=True):
        if not isinstance(raw, dict) or _texts(raw.get("label")) != [label]:
            raise ValueError("surface argument label changed resolved-slot spelling")
        value = _object(raw.get("value"), "loan argument")
        if value.get("kind") != "unary" or _texts(value.get("operator")) != [mode]:
            raise ValueError("surface argument label removed its explicit loan/transfer mode")
    loops = [node for node in nodes(result.get("ast")) if node.get("kind") == "foreach"]
    if len(loops) != 1 or _texts(loops[0].get("name")) != ["index"]:
        raise ValueError("surface bounded foreach lost its immutable binder")
    exits = {node.get("kind") for node in nodes(loops[0])}
    if not {"break", "continue", "return", "contract", "assignment"} <= exits:
        raise ValueError("surface foreach lost a loan/contract exit role")


def _compositional_constant_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = _object(result.get("ast"), "constant callable root")
    for name, modifiers in (("Square", ["public", "const"]), ("Scale", ["public"]),
                            ("Hidden", ["const", "internal"]), ("Select", ["public", "const"])):
        function = _named(tree, "function", name)
        if function.get("modifiers") != modifiers or "const" in function:
            raise ValueError("constant function qualifier changed its declaration role")
    for owner_kind, owner_name, parameter_kind, name, spelling in (
            ("function", "Scale", "parameter", "factor", b"const Nat factor"),
            ("alias", "StaticMap", "parameter", "dimension", b"const Nat dimension"),
            ("definition", "Build", "lambda_parameter", "coefficient", b"const Nat coefficient"),
            ("definition", "Explicit", "parameter", "axis", b"const Nat axis"),
            ("function", "Select", "parameter", "selector", b"const Nat selector")):
        parameter = _named(_named(tree, owner_kind, owner_name), parameter_kind, name)
        if parameter.get("const") is not True or parameter.get("grade") is not None:
            raise ValueError("required-static parameter lost its Boolean qualifier or acquired a grade")
        _exact_span(source, parameter, spelling)
        annotation = _object(parameter.get("type"), "static parameter annotation")
        start = source.index(spelling) + len(b"const ")
        if annotation.get("span") != [start, start + len(b"Nat")]:
            raise ValueError("const entered the parameter type rather than qualifying the binder")
    for name in ("value", "item", "element", "entry"):
        for parameter in nodes(tree):
            if (parameter.get("kind") in {"parameter", "lambda_parameter"}
                    and _texts(parameter.get("name")) == [name] and "const" in parameter):
                raise ValueError("ordinary parameter acquired a required-static qualifier")
    local = _named(tree, "constant_local", "multiplier")
    if _object(local.get("value"), "static initializer").get("kind") != "call":
        raise ValueError("syntax parser evaluated a symbolic constant initializer")


def _required_static_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = _object(result.get("ast"), "constant declaration root")
    declarations = _sequence(tree.get("declarations"), "ordered declarations")
    if [_texts(_object(value, "declaration").get("name")) for value in declarations] != [["Square"], ["Limit"], ["Ready"], ["Bounds"]]:
        raise ValueError("surface constants changed authored declaration order")
    for name, kind, spelling, annotation in (
            ("Limit", "constant", b"public const Nat Limit = Square(value: 4);", "Nat"),
            ("Ready", "constant", b"public const bool Ready = Limit == 16;", "bool"),
            ("Capacity", "constant", b"public const usize Capacity = 8usize;", "usize"),
            ("Doubled", "constant", b"private const Nat Doubled = Limit + Limit;", "Nat"),
            ("Local", "constant_local", b"const Nat Local = Limit + 1;", "Nat")):
        declaration = _named(tree, kind, name)
        _exact_span(source, declaration, spelling)
        _type_head(declaration.get("type"), annotation, 0)
        expected = {"kind", "span", "name", "type", "value"}
        if kind == "constant":
            expected.add("modifiers")
            if declaration.get("modifiers") != ["private" if name == "Doubled" else "public"]:
                raise ValueError("surface constant lost its source visibility")
        if set(declaration) != expected:
            raise ValueError("surface constant acquired unexpected callable/grade fields")
    initializer = _object(_named(tree, "constant", "Limit").get("value"), "unreduced initializer")
    if initializer.get("kind") != "call" or _texts(initializer.get("callee")) != ["Square"]:
        raise ValueError("surface parser evaluated a required-static initializer")
    invalid = _named(tree, "constant_local", "Invalid")
    if _object(invalid.get("value"), "runtime initializer").get("kind") != "name":
        raise ValueError("surface parser hid a runtime constant dependency")
    erased = _object(_named(tree, "constant_local", "Erased").get("type"), "erased constant annotation")
    if erased.get("kind") != "modified_type" or erased.get("modifier") != "ghost":
        raise ValueError("surface constant erased its unsupported phase annotation")


def _named(value: Json, kind: str, name: str) -> dict[str, Json]:
    matches: list[dict[str, Json]] = []
    for node in nodes(value):
        candidate = node.get("name")
        if node.get("kind") == kind and isinstance(candidate, dict) and candidate.get("text") == name:
            matches.append(node)
    if len(matches) != 1:
        raise ValueError(f"surface oracle expected one {kind} named {name}")
    return matches[0]


def _texts(value: Json) -> list[str]:
    if isinstance(value, dict):
        text = value.get("text")
        if isinstance(text, str):
            return [text]
        return [text for child in value.values() for text in _texts(child)]
    if isinstance(value, list):
        return [text for child in value for text in _texts(child)]
    return []


def _explicit_shape(value: Json) -> Json:
    expression = _object(value, "explicit value expression")
    kind = expression.get("kind")
    if kind == "name":
        return _object(expression.get("name"), "value name").get("text")
    if kind == "nat":
        return ["nat", expression.get("value"), expression.get("suffix")]
    if kind in {"unary", "binary"}:
        symbol = _object(expression.get("operator"), "value operator").get("text")
        if kind == "unary":
            return ["unary", symbol, _explicit_shape(expression.get("value"))]
        return ["binary", symbol, _explicit_shape(expression.get("left")),
                _explicit_shape(expression.get("right"))]
    if kind in {"group", "propagate"}:
        return [kind, _explicit_shape(expression.get("value"))]
    if kind == "index":
        return ["index", _explicit_shape(expression.get("value")), _explicit_shape(expression.get("index"))]
    if kind == "member":
        return ["member", _explicit_shape(expression.get("value")),
                _object(expression.get("name"), "member name").get("text")]
    if kind == "call":
        return ["call", _explicit_shape(expression.get("callee")),
                [_explicit_shape(argument) for argument in _sequence(expression.get("arguments"), "arguments")]]
    if kind == "operator":
        return ["operator", _object(expression.get("name"), "operator name").get("text")]
    raise ValueError(f"unexpected explicit-value AST role: {kind}")


def _binder_initializer_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    family = _named(tree, "alias", "Family")
    generics = _sequence(family.get("generics"), "shared generic telescope")
    expected = (("type", "T", b"T : Type<u>", "Type", 1),
                ("type", "U", b"U", None, 0),
                ("ghost", "extent", b"ghost Nat extent", "Nat", 0),
                ("region", "'scope", b"region 'scope", None, 0),
                ("effect", "E", b"effect E", None, 0),
                ("captures", "C", b"captures C", None, 0),
                ("grade", "q", b"grade q : NatExact", "NatExact", 0))
    if len(generics) != len(expected):
        raise ValueError("surface generic modes lost a binder or fabricated a helper")
    for raw, (mode, name, spelling, head, arity) in zip(generics, expected, strict=True):
        binder = _object(raw, "shared generic binder")
        if (set(binder) != {"kind", "span", "mode", "name", "type"}
                or binder.get("kind") != "generic_parameter" or binder.get("mode") != mode
                or _texts(binder.get("name")) != [name]):
            raise ValueError("surface generic binder lost its mode/name/type roles")
        _exact_span(source, binder, spelling)
        first = source.index(spelling) + spelling.index(name.encode())
        if _object(binder.get("name"), "generic name").get("span") != [first, first + len(name)]:
            raise ValueError("surface generic name lost its original-byte span")
        if head is None:
            if binder.get("type") is not None:
                raise ValueError("surface untyped generic fabricated a type")
        else:
            _type_head(binder.get("type"), head, arity)
    callable_type = _object(family.get("type"), "shared callable type")
    nested = _sequence(callable_type.get("generics"), "callable generic telescope")
    if [(_object(value, "callable binder").get("mode"), _texts(value)) for value in nested] != [
            ("region", ["'call"]), ("grade", ["uses", "NatExact"])]:
        raise ValueError("surface nested callable changed its generic modes")
    for raw, spelling in zip(nested, (b"region 'call", b"grade uses : NatExact"), strict=True):
        _exact_span(source, _object(raw, "callable binder"), spelling)
    if _texts(callable_type.get("captures")) != ["C"] or _texts(callable_type.get("effects")) != ["E"]:
        raise ValueError("surface generic modes conflated captures and effects")
    _contract_roles(callable_type, ["requires"])
    function = _named(tree, "function", "Bind")
    for kind, name, spelling, initializer in (
            ("let", "direct", b"let Vec<T, n> direct @ NatExact(n) = input;", "input"),
            ("let", "immutable", b"let scoped in<'input> Vec<T, n> immutable @ allowance = input;", "input"),
            ("var", "mutable", b"var Vec<T, n> mutable @ allowance = direct;", "direct")):
        local = _named(function, kind, name)
        _exact_span(source, local, spelling)
        if _texts(local.get("value")) != [initializer]:
            raise ValueError("surface typed initializer changed its value")
        annotation = _object(local.get("type"), "typed initializer annotation")
        if name == "immutable":
            loan = _object(annotation.get("type"), "scoped initializer loan")
            if (annotation.get("modifier") != "scoped" or loan.get("modifier") != "in"
                    or _texts(loan.get("lifetime")) != ["'input"]):
                raise ValueError("surface typed initializer changed its loan ancestry")
            annotation = _object(loan.get("type"), "initializer base type")
        arguments = _type_head(annotation, "Vec", 2)
        if [_texts(value) for value in arguments] != [["T"], ["n"]]:
            raise ValueError("surface typed initializer changed its dependent indices")
        if name != "direct" and _texts(local.get("grade")) != ["allowance"]:
            raise ValueError("surface typed initializer changed its allowance")
    direct_grade = _object(_named(function, "let", "direct").get("grade"), "direct allowance")
    _exact_span(source, direct_grade, b"NatExact(n)")
    for local_name, bound, spelling, graded in (
            ("computed", "chosen", b"let Vec<T, n> chosen @ allowance = direct", True),
            ("ungraded", "plain", b"let Vec<T, n> plain = direct", False)):
        expression = _object(_named(function, "let", local_name).get("value"), "initializer expression")
        binding = _object(expression.get("binding"), "expression-owned initializer")
        if (expression.get("kind") != "let_expression" or binding.get("kind") != "let"
                or _texts(binding.get("name")) != [bound] or _texts(expression.get("body")) != [bound]
                or _texts(binding.get("value")) != ["direct"]):
            raise ValueError("surface expression initializer lost its binding/body roles")
        _exact_span(source, binding, spelling)
        _exact_span(source, expression, spelling + b" in " + bound.encode())
        _type_head(binding.get("type"), "Vec", 2)
        grade = binding.get("grade")
        if (graded and _texts(grade) != ["allowance"]) or (not graded and grade is not None):
            raise ValueError("surface expression initializer fabricated or lost its grade")
    if _named(function, "let", "inferred").get("type") is not None:
        raise ValueError("surface inferred initializer acquired an annotation")
    pattern = next(node for node in nodes(function) if node.get("kind") == "let_pattern")
    if "grade" in pattern or "type" in pattern:
        raise ValueError("surface pattern initializer acquired whole-pattern type/grade fields")


def _binder_initializer_error_roles(result: dict[str, Json]) -> None:
    tree = result.get("ast")
    bad = _named(tree, "alias", "Bad")
    generics = [_object(value, "invalid generic") for value in _sequence(bad.get("generics"), "invalid telescope")]
    if ([_texts(value.get("name")) for value in generics[:2]] != [["duplicate"], ["duplicate"]]
            or [value.get("mode") for value in generics[:2]] != ["ghost", "effect"]):
        raise ValueError("surface syntax repaired duplicate names across generic modes")
    _type_head(generics[-1].get("type"), "UnknownDomain", 0)
    function = _named(tree, "function", "Invalid")
    for kind, name in (("let", "shared"), ("let", "copied")):
        value = _object(_named(function, kind, name).get("value"), "duplicate owner initializer")
        if value.get("kind") != "unary" or _texts(value.get("operator")) != ["move"] or _texts(value.get("value")) != ["owner"]:
            raise ValueError("surface syntax repaired repeated owner consumption")
    repeated = _named(function, "var", "repeated")
    if _object(repeated.get("type"), "repeated callable type").get("mode") != "FnOnce":
        raise ValueError("surface syntax repaired an invalid repeated callable allowance")
    runtime = _named(function, "let", "runtime")
    if (_object(runtime.get("type"), "erased runtime type").get("modifier") != "ghost"
            or _texts(_object(runtime.get("value"), "effectful erased initializer").get("callee")) != ["Read"]):
        raise ValueError("surface syntax erased an effectful initializer or repaired its phase")


def _explicit_value_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    function = _named(tree, "function", "Modes")
    parameters = _sequence(function.get("parameters"), "explicit-mode parameters")
    expected = (("value", None, "Nat"), ("read", "in", "Nat"),
                ("write", "ref", "Nat"), ("output", "out", "Nat"), ("packet", "owned", "Packet"))
    if len(parameters) != len(expected):
        raise ValueError("surface explicit parameter modes lost their arity")
    for raw, (name, mode, head) in zip(parameters, expected, strict=True):
        parameter = _object(raw, "explicit-mode parameter")
        annotation = _object(parameter.get("type"), "explicit-mode type")
        if _texts(parameter.get("name")) != [name]:
            raise ValueError("surface explicit parameter names changed")
        if mode is not None:
            if annotation.get("kind") != "modified_type" or annotation.get("modifier") != mode:
                raise ValueError("surface parameter mode was inferred, lost or changed")
            if mode == "out":
                if _texts(annotation.get("lifetime")) != ["'slot"]:
                    raise ValueError("surface out parameter lost its named lifetime")
                start = source.index(b"out<'slot> Nat output")
                if annotation.get("span") != [start, start + len(b"out<'slot> Nat")]:
                    raise ValueError("surface out parameter original-byte span differs")
            annotation = _object(annotation.get("type"), "underlying parameter type")
        _type_head(annotation, head, 0)
    for kind, name, spelling in (("let", "frozen", b"let frozen = value;"),
                                 ("let", "defaultFrozen", b"let Nat defaultFrozen = value;"),
                                 ("var", "mutable", b"var mutable = value;")):
        binding = _named(tree, kind, name)
        _exact_span(source, binding, spelling)
        if _explicit_shape(binding.get("value")) != "value":
            raise ValueError("surface default mutability changed its initializer")
    annotated = _object(_named(tree, "let", "annotatedOutput").get("type"), "out local annotation")
    start = source.index(b"out<'slot> Nat annotatedOutput")
    if annotated.get("span") != [start, start + len(b"out<'slot> Nat")]:
        raise ValueError("surface out local original-byte span differs")
    if annotated.get("modifier") != "out" or _texts(annotated.get("lifetime")) != ["'slot"]:
        raise ValueError("surface local out modifier/lifetime differs from parameter syntax")
    callback = _object(_named(tree, "let", "callback").get("value"), "out callback")
    parameter = _object(_sequence(callback.get("parameters"), "out callback parameters")[0], "out callback parameter")
    callback_type = _object(parameter.get("type"), "out callback type")
    if callback_type.get("modifier") != "out" or _texts(parameter.get("name")) != ["destination"]:
        raise ValueError("surface callback lost explicit out mode")
    initializer = _object(_named(tree, "alias", "Initializer").get("type"), "initializer callable")
    argument = _object(_sequence(initializer.get("parameters"), "initializer parameters")[0], "initializer parameter")
    if _object(argument.get("type"), "initializer out type").get("modifier") != "out":
        raise ValueError("surface callable type lost out mode")
    calls = [node for node in nodes(function) if node.get("kind") == "call"
             and _texts(node.get("callee")) == ["Apply"]]
    expected_call: Json = ["call", "Apply", ["value", ["unary", "in", "read"],
        ["unary", "ref", "write"], ["unary", "out", "output"], ["unary", "move", "packet"]]]
    if len(calls) != 1 or _explicit_shape(calls[0]) != expected_call:
        raise ValueError("surface call-site modes were lost or inserted")
    for symbol, spelling in (("in", b"in read"), ("ref", b"ref write"),
                             ("out", b"out output"), ("move", b"move packet")):
        unary = next(node for node in nodes(calls[0]) if node.get("kind") == "unary"
                     and _texts(node.get("operator")) == [symbol])
        _exact_span(source, unary, spelling)
        start = source.index(spelling)
        if _object(unary.get("operator"), "call-site keyword span").get("span") != [start, start + len(symbol)]:
            raise ValueError("surface call-site keyword original-byte span differs")
    consume = _named(tree, "definition", "Consume")
    parameter = _object(_sequence(consume.get("parameters"), "option parameters")[0], "option parameter")
    _type_head(_type_head(_type_head(parameter.get("type"), "Option", 1)[0], "Option", 1)[0], "Nat", 0)
    match = _object(consume.get("value"), "option match")
    cases = _sequence(match.get("cases"), "option cases")
    patterns: list[Json] = [
        ["constructor", "Some", [["constructor", "Some", [["bind", "n"]]]]],
        ["constructor", "Some", [["constructor", "None", []]]], ["constructor", "None", []],
    ]
    if match.get("kind") != "match_expression" or len(cases) != len(patterns):
        raise ValueError("surface option elimination lost a tagged branch")
    for raw, expected_pattern, spelling in zip(cases, patterns,
            (b"Some(Some(n))", b"Some(None)", b"None"), strict=True):
        pattern = _object(_object(raw, "option case").get("pattern"), "option pattern")
        if _recursive_pattern_shape(pattern) != expected_pattern:
            raise ValueError("surface nested option cases were flattened or changed")
        start = source.index(spelling + b" =>")
        if pattern.get("span") != [start, start + len(spelling)]:
            raise ValueError("surface nested option pattern original-byte span differs")
    for name, shape in (("present", ["call", "Some", [["call", "Some", ["value"]]]]),
                        ("absent", "None"),
                        ("propagated", ["propagate", ["call", "ReadOption", []]])):
        if _explicit_shape(_named(tree, "let", name).get("value")) != shape:
            raise ValueError("surface option construction/propagation acquired an implicit operation")
    hole = _object(_named(tree, "let", "hole").get("value"), "named proof hole")
    _exact_span(source, hole, b"?proof")
    if hole.get("kind") != "hole":
        raise ValueError("surface named hole became optional syntax")


def _explicit_error_roles(result: dict[str, Json]) -> None:
    tree = result.get("ast")
    for name, shape in (("narrow", ["nat", "300", "u64"]),
                        ("mixed", ["binary", "+", ["nat", "1", "u8"], ["nat", "2", "u64"]]),
                        ("truthy", ["nat", "1", ""]), ("lifted", ["nat", "1", ""]),
                        ("extracted", ["call", "Some", [["nat", "1", ""]]]),
                        ("invalidAddress", ["unary", "&", ["nat", "1", ""]]),
                        ("invalidRead", ["unary", "*", ["nat", "1", ""]])):
        if _explicit_shape(_named(tree, "let", name).get("value")) != shape:
            raise ValueError("surface semantic-error fixture acquired a conversion or permission repair")
    calls = [node for node in nodes(tree) if node.get("kind") == "call"
             and _texts(node.get("callee")) == ["Apply"]]
    expected: list[Json] = [
        ["call", "Apply", ["shared", "exclusive", "output", "packet"]],
        ["call", "Apply", [["unary", "ref", "shared"], ["unary", "in", "exclusive"],
            ["unary", "ref", "output"], ["unary", "move", "packet"]]],
    ]
    if [_explicit_shape(call) for call in calls] != expected:
        raise ValueError("surface missing/mismatched call modes were repaired or rejected")
    partial = _object(_named(tree, "definition", "Partial").get("value"), "partial option elimination")
    cases = _sequence(partial.get("cases"), "partial option cases")
    if len(cases) != 1 or _recursive_pattern_shape(_object(cases[0], "partial case").get("pattern")) != [
            "constructor", "Some", [["bind", "value"]]]:
        raise ValueError("surface partial option match was completed or changed")
    assignments = [node for node in nodes(tree) if node.get("kind") == "assignment"]
    if [_explicit_shape(node.get("target")) for node in assignments] != ["frozen", "alsoFrozen", "shared"]:
        raise ValueError("surface immutable/shared assignments lost their source obligations")


def _next_projection_roles(source: bytes, result: dict[str, Json]) -> None:
    rule = _named(result.get("ast"), "rule", "Copy")
    update, = (node for node in nodes(rule) if node.get("kind") == "next")
    after = 0
    for field in ("target", "value"):
        projection = _object(update.get(field), field)
        if _explicit_shape(projection) != ["member", ["index", ["member", "bank", "cells"], "i"], "Count"]:
            raise ValueError(f"surface next {field} lost its member/index projections")
        after = _exact_span(source, projection, b"bank.cells[i].Count", after=after)


def _propagation_member_role(result: dict[str, Json]) -> None:
    value = _named(result.get("ast"), "let", "result").get("value")
    if _explicit_shape(value) != ["member", ["group", ["propagate", ["call", "Read", []]]], "Value"]:
        raise ValueError("surface explicit propagation/member grouping differs")


def _pointer_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    indexed: Json = ["index", "p", "i"]
    dereferenced: Json = ["unary", "*", "p"]
    expected: tuple[tuple[str, Json, bytes], ...] = (
        ("address", ["unary", "&", indexed], b"&p[i]"),
        ("read", ["unary", "*", indexed], b"*p[i]"),
        ("nested", ["unary", "*", ["unary", "&", indexed]], b"*&p[i]"),
        ("offset", ["unary", "*", ["group", ["binary", "+", "p", "n"]]], b"*(p + n)"),
        ("advance", ["binary", "+", "p", ["binary", "*", "n", ["nat", "2", ""]]], b"p + n * 2"),
        ("difference", ["binary", "-", "p", "other"], b"p - other"),
        ("arithmetic", ["binary", "&", ["binary", "*", dereferenced, "n"], "mask"], b"*p * n & mask"),
        ("bitwise", ["binary", "&", "flags", dereferenced], b"flags & *p"),
        ("field", ["member", ["group", dereferenced], "Value"], b"(*p).Value"),
        ("multiply", ["operator", "*"], b"(*)"),
        ("conjunction", ["operator", "&"], b"(&)"),
        ("apply", ["call", ["operator", "*"], [["nat", "2", ""], ["nat", "3", ""]]], b"(*)(2, 3)"),
        ("derived", ["call", ["operator", "&"], ["p"]], b"(&)(p)"),
    )
    for name, shape, spelling in expected:
        expression = _object(_named(tree, "let", name).get("value"), "pointer expression")
        if _explicit_shape(expression) != shape:
            raise ValueError(f"surface pointer/operator precedence differs for {name}")
        _exact_span(source, expression, spelling)
    for name, symbol in (("multiply", "*"), ("conjunction", "&")):
        _operator_value(source, _named(tree, "let", name).get("value"), symbol)
    for unary in (node for node in nodes(tree) if node.get("kind") == "unary"):
        symbol = _object(unary.get("operator"), "pointer prefix")
        span = _sequence(unary.get("span"), "pointer prefix expression span")
        if (len(span) != 2 or type(span[0]) is not int
                or symbol.get("span") != [span[0], span[0] + 1]
                or source[span[0]:span[0] + 1] != str(symbol.get("text")).encode()):
            raise ValueError("surface pointer prefix original-byte span differs")
    assignments = [node for node in nodes(tree) if node.get("kind") == "assignment"]
    operators = ["=", "+=", "&=", "|=", "^="]
    if [_texts(node.get("operator")) for node in assignments] != [[op] for op in operators]:
        raise ValueError("surface dereference assignments lost their operation")
    offset = source.index(b"*p =")
    for assignment, op in zip(assignments, operators, strict=True):
        offset = _exact_span(source, _object(assignment.get("operator"), "assignment operator"), op.encode(), after=offset)
        if _explicit_shape(assignment.get("target")) != dereferenced:
            raise ValueError("surface pointer assignment target lost its dereference")


def _callable_list_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    for local, names, spelling in (
            ("noParameters", [], b"() => Zero()"),
            ("oneParameter", ["single"], b"(single) => single"),
            ("manyParameters", ["left", "right"], b"(left, right) => Pair(left, right)"),
            ("trailingParameter", ["last"], b"(last,) => last")):
        value = _object(_named(tree, "let", local).get("value"), "list-boundary lambda")
        parameters = [_object(raw, "list-boundary parameter")
                      for raw in _sequence(value.get("parameters"), "list-boundary parameters")]
        if value.get("kind") != "lambda" or [_texts(item.get("name")) for item in parameters] != [[name] for name in names]:
            raise ValueError("surface lambda list changed its parameter count or order")
        _exact_span(source, value, spelling)
        for parameter, name in zip(parameters, names, strict=True):
            _exact_span(source, parameter, name.encode())
            if (parameter.get("span") != _object(parameter.get("name"), "lambda name").get("span")
                    or parameter.get("type") is not None or parameter.get("grade") is not None):
                raise ValueError("surface inferred parameter includes absent annotations or delimiters")
    for local, kind, shallow, clause_kinds, spelling in (
            ("noClauses", "handle", False, [], b"handle (Empty()) {}"),
            ("oneClause", "handle", False, ["return_clause"], b"handle (Single()) { return item => item }"),
            ("manyClauses", "handle", False, ["operation_clause", "return_clause"],
             b"handle (Multiple()) {\n        Choose(chosen) with k => resume k(chosen), return answer => answer\n    }"),
            ("trailingClause", "rehandle", True, ["return_clause"],
             b"rehandle shallow (Trailing()) { return final => final, }")):
        value = _object(_named(tree, "let", local).get("value"), "list-boundary handler")
        clauses = [_object(raw, "list-boundary clause")
                   for raw in _sequence(value.get("clauses"), "list-boundary clauses")]
        if (value.get("kind") != kind or value.get("shallow") is not shallow
                or [clause.get("kind") for clause in clauses] != clause_kinds):
            raise ValueError("surface handler list changed mode, clause count or order")
        _exact_span(source, value, spelling)
    call = _object(_named(tree, "let", "arguments").get("value"), "nested labeled call")
    arguments = _sequence(call.get("arguments"), "outer call arguments")
    if len(arguments) != 2:
        raise ValueError("surface argument list changed its arity")
    positional, labeled = arguments
    if not isinstance(positional, dict) or not isinstance(labeled, dict):
        raise TypeError("surface fixture lacks outer argument wrappers")
    if positional.get("label") is not None or _texts(labeled.get("label")) != ["label"]:
        raise ValueError("surface argument list changed its positional and labeled roles")
    _exact_span(source, positional, b"Input()")
    _exact_span(source, labeled, b"label: Nested(inner: value,)")
    nested = _object(labeled.get("value"), "nested labeled argument value")
    nested_arguments = _sequence(nested.get("arguments"), "nested arguments")
    if nested.get("kind") != "call" or len(nested_arguments) != 1:
        raise ValueError("surface nested trailing comma changed its arity")
    inner = nested_arguments[0]
    if not isinstance(inner, dict) or _texts(inner.get("label")) != ["inner"]:
        raise ValueError("surface nested trailing comma changed its labeled argument")
    _exact_span(source, inner, b"inner: value")


def _concise_authoring_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    increment = _named(tree, "function", "Increment")
    body = _object(increment.get("body"), "concise function body")
    if set(body) != {"kind", "span", "value"} or body.get("kind") != "expression_body":
        raise ValueError("surface expression body fabricated a block or lost its value")
    _exact_span(source, body, b"=> value + 1;")
    if _explicit_shape(body.get("value")) != ["binary", "+", "value", ["nat", "1", ""]]:
        raise ValueError("surface expression body changed its arithmetic or evaluation")
    checked = _named(tree, "function", "Checked")
    clauses = [_object(item, "checked contract") for item in _sequence(checked.get("contracts"), "checked contracts")]
    if [item.get("role", item.get("kind")) for item in clauses] != ["requires", "ensures", "effects"]:
        raise ValueError("surface concise function lost its contract ownership")
    effect = _object(_sequence(clauses[-1].get("values"), "effect values")[0], "effect call")
    callback = _object(_sequence(effect.get("arguments"), "effect arguments")[0], "effect callback")
    if callback.get("kind") != "lambda" or _texts(callback.get("body")) != ["item"]:
        raise ValueError("surface body arrow swallowed the nested effect-expression lambda")
    _exact_span(source, _object(checked.get("body"), "checked body"), b"=> Increment(value,);")
    grouped = _named(tree, "function", "Grouped")
    for clause, expected in zip(_contract_roles(grouped, ["requires", "ensures"]),
                                ("let_expression", "quantifier"), strict=True):
        group = _object(clause.get("value"), "full-form contract grouping")
        if group.get("kind") != "group" or _object(group.get("value"), "full-form contract").get("kind") != expected:
            raise ValueError("surface contract root lost its explicit full-expression grouping")
    built = _named(tree, "function", "Build")
    condition = _object(_contract_roles(built, ["requires"])[0].get("value"), "grouped name contract")
    body = _object(built.get("body"), "returned lambda body")
    callback = _object(body.get("value"), "returned lambda")
    if (_explicit_shape(condition) != ["group", "ready"] or body.get("kind") != "expression_body"
            or callback.get("kind") != "lambda" or _texts(callback.get("parameters")) != ["item"]
            or _explicit_shape(callback.get("body")) != "item"):
        raise ValueError("surface grouped predicate and lambda parameter lost their distinct roles")
    _exact_span(source, condition, b"(ready)")
    _exact_span(source, body, b"=> (item) => item;")
    _exact_span(source, callback, b"(item) => item")
    function = _named(tree, "function", "Use")
    for local, names in (("identity", ["item"]), ("grouped", ["value"]),
                          ("combine", ["left", "right"])):
        value = _object(_named(function, "let", local).get("value"), "inferred callable")
        parameters = _sequence(value.get("parameters"), "inferred telescope")
        if value.get("kind") != "lambda" or [_texts(_object(item, "inferred parameter").get("name")) for item in parameters] != [[name] for name in names]:
            raise ValueError("surface concise lambda lost parameter identities or list boundaries")
        for parameter in parameters:
            item = _object(parameter, "inferred parameter")
            if set(item) != {"kind", "span", "type", "name", "grade"} or item.get("type") is not None or item.get("grade") is not None:
                raise ValueError("surface omitted lambda annotation fabricated a type or grade")
            name = _object(item.get("name"), "inferred parameter name")
            if item.get("span") != name.get("span"):
                raise ValueError("surface inferred lambda binder span covers absent syntax")
    typed = _object(_named(function, "let", "typed").get("value"), "typed callback")
    _type_head(_object(_sequence(typed.get("parameters"), "typed telescope")[0], "typed parameter").get("type"), "Nat", 0)
    graded = _object(_named(function, "let", "graded").get("value"), "graded callback")
    slot = _object(_sequence(graded.get("parameters"), "graded telescope")[0], "graded slot")
    if not _texts(slot.get("grade")) or _object(slot.get("type"), "scoped callback type").get("modifier") != "scoped":
        raise ValueError("surface concise syntax removed explicit callback resource annotations")
    instance = _object(_named(function, "let", "instance").get("value"), "trailing-comma call")
    applied = _object(instance.get("callee"), "trailing-comma generic application")
    if len(_sequence(instance.get("arguments"), "call arguments")) != 1 or len(_sequence(applied.get("arguments"), "generic arguments")) != 1:
        raise ValueError("surface trailing comma fabricated a call or generic argument")
    bindings = [node for node in nodes(function) if node.get("kind") == "binding_pattern"]
    if sorted(_texts(node.get("name"))[0] for node in bindings) != ["fallback", "nested", "owner", "payload", "receipt"]:
        raise ValueError("surface bare pattern names became constructors or lost binding roles")
    for binding in bindings:
        if binding.get("span") != _object(binding.get("name"), "bare pattern binder").get("span"):
            raise ValueError("surface bare pattern binder span includes an absent keyword")
    constructors = [node for node in nodes(function) if node.get("kind") == "constructor_pattern"]
    if sorted(_texts(node.get("name"))[0] for node in constructors) != ["None", "Some", "Some"]:
        raise ValueError("surface explicit constructors became bare pattern binders")
    nullary = next(node for node in constructors if _texts(node.get("name")) == ["None"])
    nullary_start = source.index(b"None =>")
    if nullary.get("span") != [nullary_start, nullary_start + len(b"None")]:
        raise ValueError("surface nullary constructor span differs from its match arm")
    if _sequence(nullary.get("arguments"), "nullary constructor"):
        raise ValueError("surface nullary constructor fabricated an argument")
    operator_contract = _contract_roles(_named(tree, "function", "OperatorContract"), ["requires"])[0]
    operator = _object(operator_contract.get("value"), "operator-valued contract")
    if operator.get("kind") != "operator" or _texts(operator.get("name")) != ["+"]:
        raise ValueError("surface body arrow changed its preceding operator value")
    _exact_span(source, operator, b"(+)")
    resumed = _object(_contract_roles(_named(tree, "function", "ResumeContract"), ["requires"])[0].get("value"), "resumption contract")
    if resumed.get("kind") != "resume" or _texts(resumed.get("continuation")) != ["k"] or _texts(resumed.get("value")) != ["value"]:
        raise ValueError("surface body arrow changed its preceding resumption expression")
    _exact_span(source, resumed, b"resume k(value)")
    structural = _named(tree, "function", "StructuralPatterns")
    eliminated = _object(_named(structural, "let", "eliminated").get("value"), "structural expression match")
    patterns = [_object(_object(arm, "structural match arm").get("pattern"), "structural arm pattern")
                for arm in _sequence(eliminated.get("cases"), "structural match arms")]
    expected_patterns: list[Json] = [
        "unit_pattern", ["tuple", [["bind", "left"], ["bind", "right"]]],
        ["group", ["constructor", "Some", [["bind", "item"]]]],
    ]
    if [_recursive_pattern_shape(pattern) for pattern in patterns] != expected_patterns:
        raise ValueError("surface expression-arm arrows changed structural pattern roles")
    for pattern, spelling in zip(patterns, (b"()", b"(left, right)", b"(Some(item))"), strict=True):
        start = source.index(spelling + b" =>", source.index(b"let eliminated ="))
        if pattern.get("span") != [start, start + len(spelling)]:
            raise ValueError("surface expression-arm structural pattern span differs")
    score = _named(structural, "let", "score")
    signature = _object(score.get("type"), "effectful callable local")
    if signature.get("kind") != "function_type" or _texts(signature.get("effects")) != ["Choose"]:
        raise ValueError("surface effect telescope lost annotation-adjacent parentheses")


def _expression_binding_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    for expression in nodes(tree):
        if expression.get("kind") != "let_expression":
            continue
        binding = _object(expression.get("binding"), "expression-local binding")
        body = _object(expression.get("body"), "expression-local body")
        value = _object(binding.get("value"), "expression-local initializer")
        if binding.get("kind") not in {"let", "let_pattern"}:
            raise ValueError("surface expression binding changed the ordinary local-node role")
        expression_span = _sequence(expression.get("span"), "expression-local span")
        binding_span = _sequence(binding.get("span"), "expression-local binding span")
        body_span = _sequence(body.get("span"), "expression-local body span")
        value_span = _sequence(value.get("span"), "expression-local initializer span")
        if (binding_span[0] != expression_span[0] or binding_span[1] != value_span[1]
                or body_span[1] != expression_span[1]):
            raise ValueError("surface expression binding merged its initializer and body spans")
        first, last = binding_span[1], body_span[0]
        if type(first) is not int or type(last) is not int or source[first:last].strip() != b"in":
            raise ValueError("surface expression binding lost its original-byte delimiter")

    family = _object(_named(tree, "definition", "Family").get("value"), "type-family binding")
    family_binding = _object(family.get("binding"), "type-family local")
    family_body = _object(family.get("body"), "type-family body")
    if (_texts(family_binding.get("name")) != ["chosen"]
            or family_body.get("kind") != "name" or _texts(family_body.get("name")) != ["chosen"]):
        raise ValueError("surface expression binding lost its dependent type computation")
    _exact_span(source, family, b"let chosen = Select<T>(pair) in chosen")
    _exact_span(source, family_binding, b"let chosen = Select<T>(pair)")
    shared = _object(_named(tree, "alias", "Shared").get("type"), "computed shared type")
    if shared.get("kind") != "computed_type" or _object(shared.get("value"), "type-local expression").get("kind") != "let_expression":
        raise ValueError("surface computed type lost its local expression")
    injected = _object(_named(tree, "definition", "Inject").get("value"), "injected local expression")
    injection = _object(injected.get("body"), "type reinjection")
    if (injection.get("kind") != "type_expression"
            or _object(injection.get("type"), "reinjected computed type").get("kind") != "computed_type"):
        raise ValueError("surface type-valued local changed its expression/type roles")

    function = _named(tree, "function", "Read")
    for clause in _contract_roles(function, ["requires", "ensures"]):
        group = _object(clause.get("value"), "grouped contract-local expression")
        if group.get("kind") != "group" or _object(group.get("value"), "contract-local expression").get("kind") != "let_expression":
            raise ValueError("surface declaration contract cannot retain a local expression")
    borrowed = _object(_named(function, "let", "result").get("value"), "borrow-local expression")
    borrowed_value = _object(_object(borrowed.get("binding"), "borrow-local binding").get("value"), "borrow initializer")
    if borrowed_value.get("kind") != "unary" or _texts(borrowed_value.get("operator")) != ["in"]:
        raise ValueError("surface binding delimiter consumed the shared-loan prefix")

    annotated = _object(_named(function, "let", "annotated").get("value"), "annotated expression")
    annotated_binding = _object(annotated.get("binding"), "annotated expression binding")
    _type_head(annotated_binding.get("type"), "Nat", 0)
    grade = _object(annotated_binding.get("grade"), "expression binding grade")
    if (grade.get("kind") != "group"
            or _object(grade.get("value"), "grade-local expression").get("kind") != "let_expression"
            or _object(annotated_binding.get("value"), "annotated initializer").get("value") != "7"):
        raise ValueError("surface expression binding displaced its grade or initializer")
    _exact_span(source, annotated_binding, b"let Nat value @ (let demand = 1 in demand) = 7")
    inferred = _object(_named(function, "let", "inferredGraded").get("value"), "inferred graded expression")
    inferred_binding = _object(inferred.get("binding"), "inferred graded binding")
    if inferred_binding.get("type") is not None or _texts(inferred_binding.get("grade")) != ["q"]:
        raise ValueError("surface inferred expression binding lost its grade or acquired a type")

    deconstructed = _object(_named(function, "let", "deconstructed").get("value"), "pattern expression")
    pattern_binding = _object(deconstructed.get("binding"), "pattern expression binding")
    pattern = _object(pattern_binding.get("pattern"), "expression-local constructor pattern")
    components = _sequence(pattern.get("arguments"), "expression-local constructor arguments")
    if (pattern_binding.get("kind") != "let_pattern" or _texts(pattern.get("name")) != ["Ready"]
            or len(components) != 1 or _object(components[0], "constructor product").get("kind") != "tuple_pattern"):
        raise ValueError("surface expression binding lost its recursive constructor/product pattern")
    _exact_span(source, pattern_binding, b"let Ready((owner, receipt)) = Prepare()")
    product = _object(_named(function, "let", "product").get("value"), "product expression")
    product_binding = _object(product.get("binding"), "product expression binding")
    product_pattern = _object(product_binding.get("pattern"), "product expression pattern")
    if (product_binding.get("kind") != "let_pattern" or product_pattern.get("kind") != "tuple_pattern"
            or _texts(product_pattern.get("patterns")) != ["left", "right"]):
        raise ValueError("surface product expression binding changed its pattern role")
    for local_name, role, child in (("grouped", "binary", "left"), ("applied", "call", "callee"),
                                    ("projected", "member", "value")):
        composed = _object(_named(function, "let", local_name).get("value"), "composed local expression")
        group = _object(composed.get(child), "grouped local expression")
        if (composed.get("kind") != role or group.get("kind") != "group"
                or _object(group.get("value"), "grouped binding").get("kind") != "let_expression"):
            raise ValueError("surface local expression lost its operator/postfix grouping")

    callback = _object(_named(function, "let", "callback").get("value"), "binding callback")
    if _object(callback.get("body"), "callback binding body").get("kind") != "let_expression":
        raise ValueError("surface inferred callback lost its local expression")
    returned = next(node for node in nodes(function) if node.get("kind") == "return")
    outer = _object(returned.get("value"), "outer expression binding")
    inner = _object(outer.get("body"), "inner expression binding")
    if (_texts(_object(outer.get("binding"), "outer local").get("name")) != ["outer"]
            or inner.get("kind") != "let_expression"
            or _texts(_object(inner.get("binding"), "inner local").get("name")) != ["inner"]
            or _texts(inner.get("body")) != ["inner"]):
        raise ValueError("surface expression bindings no longer associate to the right")

    shadow = _object(_named(tree, "definition", "Shadow").get("value"), "shadowing expression")
    local = _object(shadow.get("binding"), "shadowing binding")
    binder = _object(local.get("name"), "shadowing binder")
    initializer = _object(_object(local.get("value"), "shadowing initializer").get("name"), "initializer name")
    if (_texts(binder) != ["value"] or _texts(initializer) != ["value"]
            or binder.get("span") == initializer.get("span")):
        raise ValueError("surface shadowing initializer lost its distinct name occurrence")
    typed_callback = _object(_named(tree, "definition", "Callback").get("value"), "typed callback")
    signature = _object(typed_callback.get("signature"), "typed callback signature")
    callback_contract = _contract_roles(signature, ["requires"])[0]
    contract_group = _object(callback_contract.get("value"), "grouped callable contract binding")
    if (contract_group.get("kind") != "group"
            or _object(contract_group.get("value"), "callable contract binding").get("kind") != "let_expression"
            or _object(typed_callback.get("body"), "typed callback binding").get("kind") != "let_expression"):
        raise ValueError("surface callable contract/body lost a local expression")


def _type_roles(result: dict[str, Json]) -> None:
    function = _named(result.get("ast"), "function", "Find")
    returned = _object(function.get("result"), "dependent return type")
    if returned.get("kind") != "type" or _texts(returned.get("name")) != ["Result"]:
        raise ValueError("surface dependent result head differs")
    arguments = returned.get("arguments")
    if not isinstance(arguments, list) or len(arguments) != 2:
        raise ValueError("surface dependent result arguments differ")
    loan = _object(arguments[0], "returned exclusive loan")
    if loan.get("kind") != "modified_type" or loan.get("modifier") != "ref":
        raise ValueError("surface returned-loan mode differs")
    if _texts(loan.get("lifetime")) != ["'table"] or _texts(loan.get("type")) != ["Value"]:
        raise ValueError("surface returned-loan lifetime/value roles differ")
    parameters = function.get("parameters")
    if not isinstance(parameters, list) or len(parameters) != 2:
        raise ValueError("surface function parameter roles differ")
    transform = _object(parameters[1], "graded closure parameter")
    if _texts(transform.get("name")) != ["transform"] or _texts(transform.get("grade")) != ["q"]:
        raise ValueError("surface use grade is not attached to its parameter")
    shared = _object(transform.get("type"), "closure loan")
    if shared.get("kind") != "modified_type" or shared.get("modifier") != "in":
        raise ValueError("surface closure shared-loan role differs")
    closure = _object(shared.get("type"), "closure function type")
    if closure.get("kind") != "function_type" or closure.get("mode") != "Fn":
        raise ValueError("surface closure call mode differs")
    if _texts(closure.get("captures")) != ["C"] or _texts(closure.get("effects")) != ["Choose"]:
        raise ValueError("surface capture/effect suffix is not attached to its function type")
    contracts = function.get("contracts")
    if not isinstance(contracts, list):
        raise TypeError("surface dependent contracts lost their clause roles")
    for role in ("ensures", "restores"):
        clauses = [_object(clause, "contract") for clause in contracts
                   if isinstance(clause, dict) and clause.get("role") == role]
        if len(clauses) != 1:
            raise ValueError(f"surface expected one {role} clause")
        implication = _object(clauses[0].get("value"), "contract implication")
        if implication.get("kind") != "binary" or _texts(implication.get("operator")) != ["==>"]:
            raise ValueError("surface implication no longer heads its contract")
        tested = _object(implication.get("left"), "implication pattern test")
        if tested.get("kind") != "is" or _texts(tested) != ["result", "Ok", "slot"]:
            raise ValueError("surface pattern test no longer binds before implication")
        consequence = _object(implication.get("right"), "implication consequence")
        if consequence.get("kind") != "binary" or _texts(consequence.get("operator")) != ["=="]:
            raise ValueError("surface contract equality no longer binds inside implication")


def _cancellation_roles(result: dict[str, Json]) -> None:
    function = _named(result.get("ast"), "function", "Accept")
    if function.get("modifiers") != ["public", "async"]:
        raise ValueError("surface async modifiers differ")
    body = _object(function.get("body"), "async normal body")
    cancel = _object(function.get("cancel"), "async cancellation body")
    if body.get("kind") != "block" or cancel.get("kind") != "block":
        raise ValueError("surface cancellation body lost its block role")
    if "Accepted" not in _texts(body) or "Cancelled" in _texts(body):
        raise ValueError("surface normal/cancellation paths were conflated")
    if "Cancelled" not in _texts(cancel) or "Accepted" in _texts(cancel):
        raise ValueError("surface cancellation result lost its own body")


def _receiver_roles(result: dict[str, Json]) -> None:
    function = _named(result.get("ast"), "function", "Push")
    parameters = function.get("parameters")
    if not isinstance(parameters, list) or len(parameters) != 2:
        raise ValueError("surface named-view receiver parameter count differs")
    receiver = _object(parameters[0], "named-view receiver")
    if receiver.get("name") is not None or receiver.get("grade") is not None:
        raise ValueError("surface unnamed receiver fabricated a binding or grade")
    loan = _object(receiver.get("type"), "receiver exclusive loan")
    if loan.get("kind") != "modified_type" or loan.get("modifier") != "ref":
        raise ValueError("surface named-view receiver lost its exclusive mode")
    if _texts(loan.get("type")) != ["this.Tail"]:
        raise ValueError("surface named-view receiver place differs")


def _constructor(container: dict[str, Json], name: str) -> dict[str, Json]:
    return _named(container, "constructor", name)


def _effect_generic_roles(result: dict[str, Json]) -> None:
    family = _named(result.get("ast"), "effect", "State")
    parameters = family.get("generics")
    if not isinstance(parameters, list) or len(parameters) != 1:
        raise ValueError("surface effect family lost its generic type parameter")
    parameter = _object(parameters[0], "effect family generic")
    if parameter.get("mode") != "type" or _texts(parameter.get("name")) != ["T"]:
        raise ValueError("surface effect family generic has the wrong role")
    function = _named(result.get("ast"), "function", "Run")
    binders = function.get("generics")
    if not isinstance(binders, list) or len(binders) != 1:
        raise ValueError("surface effect-polymorphic function lost its binder")
    binder = _object(binders[0], "effect parameter")
    if binder.get("mode") != "effect" or _texts(binder.get("name")) != ["E"]:
        raise ValueError("surface effect parameter was conflated with an ordinary type")
    closures = [node for node in nodes(function) if node.get("kind") == "function_type"]
    if len(closures) != 1 or _texts(closures[0].get("effects")) != ["E"]:
        raise ValueError("surface polymorphic effect lost its function-type role")


def _type_head(value: Json, name: str, arity: int) -> list[Json]:
    typed = _object(value, "type annotation")
    arguments = typed.get("arguments")
    if (typed.get("kind") != "type" or _texts(typed.get("name")) != [name]
            or not isinstance(arguments, list) or len(arguments) != arity):
        raise ValueError(f"surface expected {name} type annotation with {arity} argument(s)")
    return arguments


def _typed_local_roles(result: dict[str, Json]) -> None:
    local = _named(result.get("ast"), "let", "local")
    _type_head(_type_head(local.get("type"), "Span", 1)[0], "byte", 0)
    before = _named(result.get("ast"), "let", "before")
    erased = _object(before.get("type"), "ghost local annotation")
    if erased.get("kind") != "modified_type" or erased.get("modifier") != "ghost":
        raise ValueError("surface ghost typed local lost its erased modifier")
    _type_head(_type_head(erased.get("type"), "Seq", 1)[0], "byte", 0)
    nested = _named(result.get("ast"), "let", "nested")
    arguments = _type_head(nested.get("type"), "Result", 2)
    _type_head(_type_head(arguments[0], "Span", 1)[0], "byte", 0)
    _type_head(arguments[1], "Error", 0)
    parameters = [node for node in nodes(result.get("ast")) if node.get("kind") == "lambda_parameter"]
    if len(parameters) != 2:
        raise ValueError("surface scoped/generic callback parameter count differs")
    annotations = [_object(parameter.get("type"), "callback parameter annotation") for parameter in parameters]
    scoped, generic = annotations
    if scoped.get("kind") != "modified_type" or scoped.get("modifier") != "scoped":
        raise ValueError("surface callback lost its scoped modifier")
    exclusive = _object(scoped.get("type"), "scoped exclusive callback annotation")
    if exclusive.get("kind") != "modified_type" or exclusive.get("modifier") != "ref":
        raise ValueError("surface callback conflated scoped and exclusive modifiers")
    _type_head(exclusive.get("type"), "byte", 0)
    if generic.get("kind") != "modified_type" or generic.get("modifier") != "ref":
        raise ValueError("surface generic callback lost its exclusive modifier")
    _type_head(_type_head(generic.get("type"), "Span", 1)[0], "byte", 0)


def _sequence(value: Json, description: str) -> list[Json]:
    if not isinstance(value, list):
        raise TypeError(f"surface fixture lacks {description}")
    return value


def _exact_span(source: bytes, value: dict[str, Json], spelling: bytes, *, after: int = 0) -> int:
    start = source.index(spelling, after)
    end = start + len(spelling)
    if value.get("span") != [start, end]:
        raise ValueError(f"surface original-byte span differs for {spelling!r}")
    return end


def _literal_span(source: bytes, node: dict[str, Json], spelling: bytes, *, after: int = 0, **fields: Json) -> int:
    for field, expected in fields.items():
        if node.get(field) != expected:
            raise ValueError(f"surface {spelling!r} literal {field} differs from {expected!r}")
    return _exact_span(source, node, spelling, after=after)


def _contract_roles(owner: dict[str, Json], roles: list[str]) -> list[dict[str, Json]]:
    clauses = [_object(value, "declaration contract")
               for value in _sequence(owner.get("contracts"), "declaration contracts")]
    if [clause.get("role", clause.get("kind")) for clause in clauses] != roles:
        raise ValueError("surface contract roles differ or belong to the wrong declaration")
    return clauses


def _type_constraint(
    source: bytes, clause: dict[str, Json], parameter: str, bounds: list[tuple[str, list[str]]], spelling: bytes,
) -> None:
    if set(clause) != {"kind", "span", "parameter", "bounds"} or _texts(clause.get("parameter")) != [parameter]:
        raise ValueError("surface type constraint lost its constrained parameter")
    _exact_span(source, clause, spelling)
    actual = _sequence(clause.get("bounds"), "interface bounds")
    if len(actual) != len(bounds):
        raise ValueError("surface type constraint lost a bound")
    for bound, (name, arguments) in zip(actual, bounds, strict=True):
        for argument, expected in zip(_type_head(bound, name, len(arguments)), arguments, strict=True):
            _type_head(argument, expected, 0)


def _computed_type(source: bytes, value: Json, spelling: bytes, callee: str) -> dict[str, Json]:
    annotation = _object(value, "computed type")
    computation = _object(annotation.get("value"), "computed type's expression")
    if (annotation.get("kind") != "computed_type" or computation.get("kind") != "call"
            or _texts(computation.get("callee")) != [callee]):
        raise ValueError("surface computed type lost its expression or type role")
    _exact_span(source, annotation, spelling)
    _exact_span(source, computation, spelling[len(b"type["):-1])
    return computation


def _computed_type_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    _computed_type(source, _named(tree, "alias", "Selected").get("type"),
                   b"type[ChooseType(choose)]", "ChooseType")
    argument = _type_head(_named(tree, "alias", "Wrapped").get("type"), "Box", 1)[0]
    _computed_type(source, argument, b"type[PayloadType(true)]", "PayloadType")
    reinjected = _object(_named(tree, "definition", "Reinject").get("value"), "type reinjection")
    if reinjected.get("kind") != "type_expression":
        raise ValueError("surface type reinjection conflated expression and type roles")
    _computed_type(source, reinjected.get("type"), b"type[ReifiedType()]", "ReifiedType")
    structural = _object(_named(tree, "alias", "Structural").get("type"), "computed product")
    components = _sequence(structural.get("types"), "computed product components")
    if structural.get("kind") != "tuple_type" or len(components) != 2:
        raise ValueError("surface computed product changed its structural type")
    for value, modifier, callee in zip(components, ("owned", "tracked"), ("OwnerType", "ReceiptType"), strict=True):
        component = _object(value, "modified computed component")
        if component.get("modifier") != modifier:
            raise ValueError("surface computed type displaced its ownership modifier")
        _computed_type(source, component.get("type"), f"type[{callee}()]".encode(), callee)
    conditional = _object(_named(tree, "alias", "Conditional").get("type"), "type-valued match")
    match = _object(conditional.get("value"), "computed match")
    if conditional.get("kind") != "computed_type" or match.get("kind") != "match_expression":
        raise ValueError("surface computed type cannot retain a dependent expression")
    branches = _sequence(match.get("cases"), "computed type branches")
    if len(branches) != 2 or any(_object(_object(value, "computed branch").get("value"),
                                      "computed branch value").get("kind") != "type_expression" for value in branches):
        raise ValueError("surface computed type confused type injection with type application")
    family = _named(tree, "interface", "Family")
    generic = _object(_sequence(family.get("generics"), "computed kind telescope")[0], "computed kind binder")
    _computed_type(source, generic.get("type"), b"type[KindOf()]", "KindOf")
    item = _named(family, "associated_type", "Item")
    _computed_type(source, item.get("kind_annotation"), b"type[UniverseOf(T)]", "UniverseOf")
    _computed_type(source, item.get("definition"), b"type[MemberType(T)]", "MemberType")
    field = _named(_named(tree, "record", "Packed"), "parameter", "Value")
    _computed_type(source, field.get("type"), b"type[FieldType(Enabled)]", "FieldType")
    function = _named(tree, "function", "Select")
    _computed_type(source, function.get("result"), b"type[ResultType(value)]", "ResultType")
    parameter = _named(function.get("parameters"), "parameter", "value")
    _computed_type(source, parameter.get("type"), b"type[InputType()]", "InputType")
    local = _named(function, "let", "local")
    _computed_type(source, local.get("type"), b"type[LocalType(value)]", "LocalType")
    if (_texts(_object(local.get("grade"), "computed local grade").get("callee")) != ["NatExact"]
            or _texts(local.get("value")) != ["value"]):
        raise ValueError("surface computed local merged allowance and initializer")
    mutable = _named(function, "var", "changed")
    _computed_type(source, mutable.get("type"), b"type[MutableType(value)]", "MutableType")
    loan = _named(function, "lambda_parameter", "loan")
    scoped = _object(loan.get("type"), "computed scoped loan")
    exclusive = _object(scoped.get("type"), "computed exclusive loan")
    if (scoped.get("modifier") != "scoped" or exclusive.get("modifier") != "ref"
            or _texts(exclusive.get("lifetime")) != ["'value"] or _texts(loan.get("grade")) != ["q"]):
        raise ValueError("surface computed callback lost its loan and grade roles")
    _computed_type(source, exclusive.get("type"), b"type[LoanType(value)]", "LoanType")
    typed = _object(_named(function, "let", "typed").get("value"), "computed callable value")
    signature = _object(typed.get("signature"), "computed callable signature")
    if typed.get("kind") != "typed_lambda" or _texts(typed.get("body")) != ["selected"]:
        raise ValueError("surface computed callback displaced its body")
    selected = _named(signature.get("parameters"), "parameter", "selected")
    _computed_type(source, selected.get("type"), b"type[CallbackInput()]", "CallbackInput")
    _computed_type(source, signature.get("result"), b"type[OutputType(selected)]", "OutputType")
    _contract_roles(signature, ["restores"])
    boxed = _named(function, "let", "boxed")
    _computed_type(source, _type_head(boxed.get("type"), "Box", 1)[0],
                   b"type[GenericType(value)]", "GenericType")
    choice = _named(function, "let", "choiceBox")
    callback = _object(_named(function, "let", "nestedCallback").get("value"), "nested computed callback")
    parameter = _named(callback.get("parameters"), "lambda_parameter", "item")
    for owner, scrutinee in ((choice, "flag"), (parameter, "callbackFlag")):
        computed = _object(_type_head(owner.get("type"), "Box", 1)[0], "nested computed annotation")
        match = _object(computed.get("value"), "nested annotation match")
        if computed.get("kind") != "computed_type" or match.get("kind") != "match_expression":
            raise ValueError("surface nested computed annotation lost its match")
        _exact_span(source, computed,
                    ("type[match (" + scrutinee + ") { true => type Nat, false => type bool, }]").encode())
    application = next(node for node in nodes(function) if node.get("kind") == "generic_application")
    argument = _sequence(application.get("arguments"), "computed generic application arguments")[0]
    _computed_type(source, argument, b"type[CallType(value)]", "CallType")


def _family_contract_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    borrowed = _named(tree, "alias", "Borrowed")
    clauses = _contract_roles(borrowed, ["requires", "requires"])
    for clause, spelling in zip(clauses, (b"requires Stable(T)", b"requires Available(T)"), strict=True):
        _exact_span(source, clause, spelling)
    loan = _object(borrowed.get("type"), "constrained alias loan")
    if loan.get("modifier") != "ref" or _texts(loan.get("lifetime")) != ["'r"]:
        raise ValueError("surface alias law displaced its loan lifetime")
    reusable = _named(tree, "alias", "Reusable")
    clauses = [_object(value, "alias contract") for value in _sequence(reusable.get("contracts"), "alias contracts")]
    if [clause.get("role", clause.get("kind")) for clause in clauses] != ["requires", "effects"]:
        raise ValueError("surface alias lost its generic law or declaration effect")
    _exact_span(source, clauses[1], b"~> reads(T)")
    callable_type = _object(reusable.get("type"), "constrained callable alias")
    if callable_type.get("kind") != "function_type" or _texts(callable_type.get("effects")) != ["Read"]:
        raise ValueError("surface alias absorbed its callable's effect bound")
    _contract_roles(callable_type, ["requires", "restores"])
    _exact_span(source, _object(_sequence(callable_type.get("contracts"), "callable laws")[1], "callable restoration"),
                b"restores Closed(value)")
    if _named(tree, "alias", "Plain").get("contracts") != []:
        raise ValueError("surface unconstrained alias fabricated laws")
    effect = _named(tree, "effect", "Exchange")
    clauses = [_object(value, "effect family contract")
               for value in _sequence(effect.get("contracts"), "effect family contracts")]
    if [clause.get("role", clause.get("kind")) for clause in clauses] != ["requires", "invariant", "effects"]:
        raise ValueError("surface effect family laws leaked into operation contracts")
    for clause, spelling in zip(clauses, (b"requires ExchangeLaw(T, q)", b"invariant Closed(this)", b"~> calls(Storage)"), strict=True):
        _exact_span(source, clause, spelling)
    replacement = _named(effect, "effect_operation", "Replace")
    _contract_roles(replacement, ["requires", "ensures", "restores"])
    parameter = _named(replacement.get("parameters"), "parameter", "replacement")
    if _texts(parameter.get("grade")) != ["q"]:
        raise ValueError("surface effect family laws displaced an operation's parameter grade")
    bound = _object(replacement.get("resumes"), "constrained effect resumption allowance")
    _exact_span(source, bound, b"0..1")
    _contract_roles(_named(effect, "effect_operation", "Borrow"), ["requires"])
    plain = _named(tree, "effect", "PlainEffect")
    if plain.get("contracts") != [] or _named(plain, "effect_operation", "Read").get("contracts") != []:
        raise ValueError("surface plain effect family or operation fabricated contracts")


def _literal_pattern_roles(source: bytes, result: dict[str, Json]) -> None:
    patterns = [node for node in nodes(result.get("ast"))
                if node.get("kind") in {"character_pattern", "string_pattern"}]
    expected = (("character_pattern", b"'x'"), ("character_pattern", b"'\\n'"),
                ("string_pattern", b'"ready"'), ("string_pattern", b'"// {\\"}"'),
                ("string_pattern", b'""'), ("character_pattern", b"'\\\\'"),
                ("character_pattern", b"'('"), ("string_pattern", b'"closed"'))
    for pattern, (kind, spelling) in zip(patterns, expected, strict=True):
        _literal_span(source, pattern, spelling, kind=kind, value=spelling.decode("utf-8"))
    classify = _named(result.get("ast"), "definition", "Classify")
    motive = _object(_object(classify.get("value"), "literal match").get("motive"), "literal match motive")
    if _texts(motive.get("name")) != ["token"]:
        raise ValueError("surface literal patterns displaced the dependent motive binder")
    _exact_span(source, motive, b"as token : Nat")
    statement = _named(result.get("ast"), "function", "Inspect")
    cases = _sequence(next(node for node in nodes(statement) if node.get("kind") == "match").get("cases"), "literal statement cases")
    constructor = _object(_object(cases[2], "nested literal case").get("pattern"), "nested constructor pattern")
    nested = _object(_sequence(constructor.get("arguments"), "constructor patterns")[0], "nested product pattern")
    if constructor.get("kind") != "constructor_pattern" or nested.get("kind") != "tuple_pattern":
        raise ValueError("surface literal pattern composition lost its constructor/product roles")


def _empty_elimination_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    if _named(tree, "inductive", "Never").get("constructors") != []:
        raise ValueError("surface empty type fabricated a constructor")
    absurd = _object(_named(tree, "definition", "Absurd").get("value"), "empty value elimination")
    if absurd.get("kind") != "match_expression" or absurd.get("cases") != []:
        raise ValueError("surface empty dependent eliminator became a statement")
    _exact_span(source, absurd, b"match (impossible) as whole : T {}")
    motive = _object(absurd.get("motive"), "empty eliminator motive")
    if _texts(motive.get("name")) != ["whole"] or _texts(motive.get("type")) != ["T"]:
        raise ValueError("surface empty eliminator lost its motive binder or result type")
    family = _object(_named(tree, "alias", "EmptyFamily").get("type"), "computed empty family")
    inner = _object(family.get("value"), "empty type computation")
    if family.get("kind") != "computed_type" or inner.get("kind") != "match_expression" or inner.get("cases") != []:
        raise ValueError("surface computed type lost its empty eliminator")
    _exact_span(source, inner, b"match (empty) as witness : Type<u> {}")
    returned = next(node for node in nodes(_named(tree, "function", "Eliminate")) if node.get("kind") == "return")
    returned_match = _object(returned.get("value"), "returned empty eliminator")
    if returned_match.get("kind") != "match_expression" or returned_match.get("motive") is not None:
        raise ValueError("surface unannotated empty value match acquired a motive")
    _exact_span(source, returned_match, b"match (absent) {}")
    use = _named(tree, "function", "Use")
    nested = _object(_named(use, "let", "nested").get("value"), "empty elimination call")
    grouped = _object(_sequence(nested.get("arguments"), "empty elimination arguments")[0], "grouped empty elimination")
    empty = _object(grouped.get("value"), "nested empty eliminator")
    if grouped.get("kind") != "group" or empty.get("kind") != "match_expression" or empty.get("cases") != []:
        raise ValueError("surface empty value match lost explicit grouping in a call")
    _exact_span(source, grouped, b"(match (missing) {})")
    statement = next(node for node in nodes(use) if node.get("kind") == "match")
    if statement.get("cases") != [] or statement.get("motive") is not None:
        raise ValueError("surface empty statement match changed its role")
    callback = _object(_named(use, "let", "callback").get("value"), "empty elimination callback")
    callback_body = _object(callback.get("body"), "grouped callback elimination")
    _exact_span(source, callback_body, b"(match (denied) as dead : Unit {})")
    body = _object(use.get("body"), "empty elimination statement body")
    statements = [_object(value, "empty elimination statement")
                  for value in _sequence(body.get("statements"), "empty elimination statements")]
    if [value.get("kind") for value in statements] != [
            "let", "let", "match", "expression_statement", "match", "expression_statement",
            "match", "expression_statement", "match", "block", "let"]:
        raise ValueError("surface empty match consumed a following statement")
    for statement, kind in ((statements[3], "match_expression"), (statements[5], "group"), (statements[7], "unary")):
        if _object(statement.get("value"), "empty match statement boundary").get("kind") != kind:
            raise ValueError("surface empty match confused statement and expression continuations")
    combined = _object(_named(use, "let", "combined").get("value"), "grouped empty match arithmetic")
    if combined.get("kind") != "binary" or _object(combined.get("operator"), "empty match operator").get("text") != "+":
        raise ValueError("surface grouped empty match lost its arithmetic")
    call = _object(combined.get("left"), "grouped empty match call")
    member = _object(call.get("callee"), "grouped empty match member")
    group = _object(member.get("value"), "grouped empty match receiver")
    if call.get("kind") != "call" or member.get("kind") != "member" or group.get("kind") != "group":
        raise ValueError("surface grouped empty match lost postfix composition")
    _exact_span(source, group, b"(match (last) {})")


def _local_grade_roles(source: bytes, result: dict[str, Json]) -> None:
    function = _named(result.get("ast"), "function", "Bind")
    inferred = _named(function, "let", "inferred")
    if inferred.get("type") is not None or _texts(inferred.get("grade")) != ["q"]:
        raise ValueError("surface inferred local lost its separate allowance")
    _exact_span(source, inferred, b"let inferred @ q = Input.Read();")
    grade_start = source.index(b"inferred @ q") + len(b"inferred @ ")
    if _object(inferred.get("grade"), "local grade").get("span") != [grade_start, grade_start + 1]:
        raise ValueError("surface local allowance lost its original-byte span")
    if _texts(_object(inferred.get("value"), "effectful initializer").get("callee")) != ["Input", "Read"]:
        raise ValueError("surface local allowance absorbed its initializer")
    mutable = _named(function, "var", "mutable")
    _exact_span(source, _object(mutable.get("grade"), "mutable allowance"), b"NatExact(2)")
    annotated = _named(function, "let", "annotated")
    _type_head(annotated.get("type"), "byte", 0)
    if _texts(annotated.get("grade")) != ["q"]:
        raise ValueError("surface typed let lost its allowance")
    for kind, name in (("var", "loan"), ("let", "direct")):
        local = _named(function, kind, name)
        scoped = _object(local.get("type"), "scoped local type")
        loan = _object(scoped.get("type"), "exclusive local loan")
        if (scoped.get("modifier") != "scoped" or loan.get("modifier") != "ref"
                or _texts(loan.get("lifetime")) != ["'source"]):
            raise ValueError("surface local grade displaced scoped loan ancestry")
        _type_head(loan.get("type"), "byte", 0)
        if _object(local.get("value"), "borrow initializer").get("kind") != "unary":
            raise ValueError("surface graded loan lost its borrow initializer")
    callback = _named(function, "let", "callback")
    grade = _object(callback.get("grade"), "callback-computed local allowance")
    argument = _object(_sequence(grade.get("arguments"), "allowance arguments")[0], "grade callback")
    initializer = _object(callback.get("value"), "callable initializer")
    if grade.get("kind") != "call" or argument.get("kind") != "typed_lambda" or initializer.get("kind") != "typed_lambda":
        raise ValueError("surface local allowance conflated its callback with the initializer")
    _exact_span(source, grade, b"Grade.Of(Fn(Nat probe) -> Nat => probe)")
    dormant = _named(function, "let", "dormant")
    dormant_grade = _object(dormant.get("grade"), "zero-use allowance")
    zero = _object(_sequence(dormant_grade.get("arguments"), "zero allowance arguments")[0], "zero allowance")
    if zero.get("value") != "0" or _texts(_object(dormant.get("value"), "retained initializer").get("callee")) != ["Effects", "Read"]:
        raise ValueError("surface zero-use local erased or replaced its effectful initializer")
    generic_grade = _object(_named(function, "let", "genericGrade").get("grade"), "generic local allowance")
    if _object(generic_grade.get("callee"), "generic allowance operation").get("kind") != "generic_application":
        raise ValueError("surface local allowance ended at a generic argument comma")
    _exact_span(source, generic_grade, b"Grade.Of<T, U>()")
    type_grade = _object(_named(function, "let", "typeGrade").get("grade"), "type-valued allowance")
    if type_grade.get("kind") != "type_expression":
        raise ValueError("surface syntax removed a semantically invalid type-valued allowance")
    arguments = _type_head(type_grade.get("type"), "Box", 2)
    _contract_roles(_object(arguments[0], "type-valued allowance callback"), ["requires"])
    _exact_span(source, type_grade, b"type Box<Fn() -> Nat with { requires Ready(); }, U>")
    plain = _named(function, "let", "plain")
    if "grade" not in plain or plain.get("grade") is not None:
        raise ValueError("surface ungraded local fabricated an allowance")
    pattern = next(node for node in nodes(function) if node.get("kind") == "let_pattern")
    if "grade" in pattern:
        raise ValueError("surface product elimination acquired a component allowance")


def _local_grade_error_roles(result: dict[str, Json]) -> None:
    function = _named(result.get("ast"), "function", "Invalid")
    duplicate = _named(function, "let", "duplicated")
    if _object(duplicate.get("grade"), "invalid exact allowance").get("kind") != "call":
        raise ValueError("surface invalid local lost its explicit allowance")
    moves = [node for node in nodes(function) if node.get("kind") == "unary"
             and _texts(node.get("operator")) == ["move"] and _texts(node.get("value")) == ["duplicated"]]
    if len(moves) != 2:
        raise ValueError("surface syntax repaired duplicated ownership use")
    erased = _named(function, "let", "erased")
    if _texts(_object(erased.get("value"), "zero-use effectful initializer").get("callee")) != ["Effectful"]:
        raise ValueError("surface invalid zero-use binding lost its evaluated computation")
    escaping = _object(_named(function, "let", "escaping").get("value"), "escaping callback")
    if not any(node.get("kind") == "unary" and _texts(node.get("operator")) == ["await"] for node in nodes(escaping)):
        raise ValueError("surface syntax repaired borrowing across a suspension")


def _domain_dictionary_roles(source: bytes, result: dict[str, Json]) -> None:
    product = _named(result.get("ast"), "domain", "Product")
    generics = [_object(value, "domain generic") for value in _sequence(product.get("generics"), "domain telescope")]
    if [_texts(value.get("name")) for value in generics] != [["A"], ["B"]]:
        raise ValueError("surface product domain lost its ordinary telescope")
    for generic in generics:
        _type_head(generic.get("type"), "GradeDomain", 0)
    contracts = [_object(value, "domain contract") for value in _sequence(product.get("contracts"), "domain contracts")]
    if [value.get("kind") for value in contracts] != ["contract", "effects"] or contracts[0].get("role") != "requires":
        raise ValueError("surface domain law/effect ownership differs")
    _exact_span(source, contracts[0], b"requires Compatible(A, B)")
    _exact_span(source, contracts[1], b"~> calls(A.interpret, B.interpret)")
    entries: dict[str, dict[str, Json]] = {}
    for value in _sequence(product.get("entries"), "domain entries"):
        entry = _object(value, "domain entry")
        role = entry.get("role")
        if not isinstance(role, str):
            raise TypeError("surface domain entry lacks its role")
        entries[role] = entry
    carrier = _object(entries["carrier"].get("value"), "product carrier")
    components = [_object(value, "carrier component") for value in _sequence(carrier.get("types"), "carrier components")]
    if carrier.get("kind") != "tuple_type" or [_texts(value.get("name")) for value in components] != [["A.carrier"], ["B.carrier"]]:
        raise ValueError("surface domain carrier stopped using ordinary product types")
    _exact_span(source, carrier, b"(A.carrier, B.carrier)")
    zero = _object(entries["zero"].get("value"), "product zero")
    if zero.get("kind") != "tuple" or _texts(zero) != ["A", "zero", "B", "zero"]:
        raise ValueError("surface product domain zero lost contextual member projections")
    addition = _object(entries["add"].get("value"), "domain addition callback")
    signature = _object(addition.get("signature"), "addition signature")
    if addition.get("kind") != "typed_lambda" or signature.get("effects") != []:
        raise ValueError("surface domain effects leaked into addition's callable signature")
    _contract_roles(signature, ["requires"])
    interpretation = _object(entries["interpret"].get("value"), "domain interpretation callback")
    interpretation_signature = _object(interpretation.get("signature"), "interpretation signature")
    if _texts(interpretation_signature.get("effects")) != ["Read"] or interpretation_signature.get("contracts") != []:
        raise ValueError("surface interpretation effects changed declaration ownership")
    laws = _object(entries["laws"].get("value"), "product laws")
    if _texts(laws) != ["ProductLaws", "A", "laws", "B", "laws"]:
        raise ValueError("surface product laws lost dictionary member names")
    legacy = _named(result.get("ast"), "domain", "Legacy")
    if legacy.get("generics") != [] or legacy.get("contracts") != []:
        raise ValueError("surface legacy domain fabricated a telescope or contract")
    associated = _object(_named(result.get("ast"), "alias", "Associated").get("type"), "qualified carrier")
    _exact_span(source, _object(associated.get("name"), "qualified carrier path"), b"Library.NatExact.carrier")
    add_zero = _named(result.get("ast"), "definition", "AddZero")
    _type_head(add_zero.get("result"), "NatExact.carrier", 0)
    addition_call = _object(add_zero.get("value"), "dictionary addition")
    _exact_span(source, _object(addition_call.get("callee"), "addition member"), b"NatExact.add")
    selected = _named(result.get("ast"), "let", "selected")
    _type_head(selected.get("type"), "NatExact.carrier", 0)
    _exact_span(source, selected, b"let NatExact.carrier selected @ q = NatExact.one;")
    identity = _object(_named(result.get("ast"), "let", "identity").get("value"), "carrier callback")
    parameter = _object(_sequence(identity.get("parameters"), "carrier callback parameters")[0], "carrier callback binder")
    _type_head(parameter.get("type"), "NatExact.carrier", 0)
    _exact_span(source, parameter, b"NatExact.carrier operand")
    for local_name, role in (("multiply", "mul"), ("permitted", "admits"), ("interpreted", "interpret")):
        value = _object(_named(result.get("ast"), "let", local_name).get("value"), "dictionary operation")
        member = _object(value.get("callee"), "dictionary operation member")
        if member.get("kind") != "member" or _texts(member.get("name")) != [role]:
            raise ValueError("surface domain role was not retained as an ordinary member")


def _disposal_clause_roles(source: bytes, result: dict[str, Json]) -> None:
    deep = _object(_named(result.get("ast"), "let", "deep").get("value"), "deep handler")
    clauses = [_object(value, "deep handler clause") for value in _sequence(deep.get("clauses"), "deep handler clauses")]
    if deep.get("shallow") is not False or _texts(deep.get("capability")) != ["active"]:
        raise ValueError("surface disposal changed its enclosing handler capability")
    if [value.get("kind") for value in clauses] != ["operation_clause", "return_clause", "disposal_clause"]:
        raise ValueError("surface disposal absorbed operation or return clauses")
    disposal = clauses[2]
    _exact_span(source, _object(disposal.get("name"), "disposal reason binder"), b"cancelled")
    _exact_span(source, _object(disposal.get("body"), "disposal block"), b"{ Cleanup(cancelled); return (); }")
    shallow = _object(_named(result.get("ast"), "let", "outerHandler").get("value"), "shallow handler")
    outer_clauses = [_object(value, "shallow clause") for value in _sequence(shallow.get("clauses"), "shallow clauses")]
    rehandler = _object(outer_clauses[0].get("body"), "nested rehandler")
    if (shallow.get("shallow") is not True or rehandler.get("kind") != "rehandle"
            or rehandler.get("shallow") is not True or _texts(rehandler.get("capability")) != ["forwarded"]):
        raise ValueError("surface disposal lost shallow rehandler association")
    inner = _named(rehandler, "disposal_clause", "innerReason")
    if _object(inner.get("body"), "expression disposal body").get("kind") != "call":
        raise ValueError("surface expression disposal body acquired a block")
    _exact_span(source, inner, b"dispose innerReason => Cleanup(innerReason)")
    outer = outer_clauses[1]
    if outer.get("kind") != "disposal_clause" or _texts(outer.get("name")) != ["shallowReason"]:
        raise ValueError("surface inner disposal escaped into the outer handler")
    unary = next(node for node in nodes(outer) if node.get("kind") == "dispose")
    if _texts(unary.get("value")) != ["continuation"]:
        raise ValueError("surface disposal clause replaced the existing dispose computation")


def _disposal_error_roles(result: dict[str, Json]) -> None:
    handler = _object(_named(result.get("ast"), "let", "duplicate").get("value"), "invalid disposal handler")
    clauses = [_object(value, "invalid disposal clause") for value in _sequence(handler.get("clauses"), "invalid disposal clauses")]
    if [value.get("kind") for value in clauses] != ["disposal_clause", "disposal_clause", "return_clause"]:
        raise ValueError("surface syntax silently repaired duplicate disposal clauses")
    if _texts(_object(clauses[0].get("body"), "invalid capability use").get("callee")) != ["forbidden", "Choose"]:
        raise ValueError("surface syntax removed forbidden handler-capability use")
    if not any(node.get("kind") == "resume" for node in nodes(clauses[1])):
        raise ValueError("surface syntax removed invalid disposal resumption")


def _generic_callable_annotation_roles(source: bytes, result: dict[str, Json]) -> None:
    direct = _named(result.get("ast"), "let", "direct")
    signature = _object(_type_head(direct.get("type"), "Box", 1)[0], "generic callable")
    if signature.get("kind") != "function_type" or _texts(direct.get("grade")) != ["q"]:
        raise ValueError("surface generic callable arrow displaced the local allowance")
    _exact_span(source, signature, b"Fn(Nat n) -> Vec<T, n>")
    result_arguments = _type_head(signature.get("result"), "Vec", 2)
    if [_texts(value) for value in result_arguments] != [["T"], ["n"]]:
        raise ValueError("surface generic callable lost dependent result indices")
    nested = _named(result.get("ast"), "let", "nested")
    owned = _object(_type_head(nested.get("type"), "Result", 2)[0], "owned callable box")
    nested_signature = _object(_type_head(owned.get("type"), "Box", 1)[0], "nested callable signature")
    if owned.get("modifier") != "owned" or nested_signature.get("mode") != "FnOnce":
        raise ValueError("surface generic callable lost ownership or call mode")
    if _texts(nested_signature.get("captures")) != ["Environment"] or _texts(nested_signature.get("effects")) != ["Read"]:
        raise ValueError("surface generic callable displaced capture/effect annotations")
    contracts = _contract_roles(nested_signature, ["requires", "restores"])
    _exact_span(source, contracts[0], b"requires Valid(item)")
    parameter = _object(_sequence(nested_signature.get("parameters"), "nested callable parameters")[0], "scoped callable parameter")
    scoped = _object(parameter.get("type"), "scoped callable loan")
    loan = _object(scoped.get("type"), "exclusive callable loan")
    if (scoped.get("modifier") != "scoped" or loan.get("modifier") != "ref"
            or _texts(loan.get("lifetime")) != ["'r"] or _texts(parameter.get("grade")) != ["q"]):
        raise ValueError("surface generic annotation displaced its parameter loan/grade")
    callback_local = _named(result.get("ast"), "let", "callback")
    callback = _object(callback_local.get("value"), "inferred generic callback")
    box_parameter = _object(_sequence(callback.get("parameters"), "inferred callback telescope")[0], "generic box parameter")
    box_signature = _object(_type_head(box_parameter.get("type"), "Box", 1)[0], "boxed mutable callable")
    if (callback.get("kind") != "lambda" or callback_local.get("grade") is not None
            or _texts(box_parameter.get("grade")) != ["q"] or box_signature.get("mode") != "FnMut"):
        raise ValueError("surface generic callback conflated local and parameter allowances")
    _contract_roles(box_signature, ["restores"])
    if _texts(box_signature.get("effects")) != ["Write"]:
        raise ValueError("surface boxed callback lost its effect annotation")
    higher = _named(result.get("ast"), "let", "higher")
    higher_signature = _object(_type_head(higher.get("type"), "Box", 1)[0], "higher-order callable")
    grouped_result = _object(higher_signature.get("result"), "higher-order result")
    if grouped_result.get("kind") != "group_type" or _object(grouped_result.get("type"), "returned callable").get("kind") != "function_type":
        raise ValueError("surface generic annotation lost its returned callable")
    computed = _type_head(_named(result.get("ast"), "let", "computed").get("type"), "Index", 2)
    callback_argument = _object(_object(computed[0], "callback value argument").get("value"), "computed generic callback")
    equivalence = _object(_object(computed[1], "equivalence argument").get("value"), "generic equivalence")
    if callback_argument.get("kind") != "typed_lambda" or _texts(equivalence.get("operator")) != ["<==>"]:
        raise ValueError("surface generic lookahead confused callback/equivalence arrows")
    literal = _type_head(_named(result.get("ast"), "let", "literal").get("type"), "Index", 1)
    string = _object(_object(literal[0], "literal argument").get("value"), "arrow-like string")
    if string.get("kind") != "string" or string.get("value") != '"-> >"':
        raise ValueError("surface generic lookahead interpreted a literal arrow")


def _kinded_family_roles(source: bytes, result: dict[str, Json]) -> None:
    scoped = _named(result.get("ast"), "alias", "Scoped")
    generic = _object(_sequence(scoped.get("generics"), "kinded telescope")[0], "kinded binder")
    if generic.get("mode") != "type" or _texts(generic.get("name")) != ["T"]:
        raise ValueError("surface explicit kind changed the generic binder's role")
    _type_head(generic.get("type"), "Type", 1)
    _exact_span(source, generic, b"T : Type<u>")
    plain = _named(result.get("ast"), "alias", "Plain")
    bare = _object(_sequence(plain.get("generics"), "bare telescope")[0], "bare binder")
    if bare.get("mode") != "type" or bare.get("type") is not None:
        raise ValueError("surface bare generic acquired an authored kind")
    family = _named(result.get("ast"), "interface", "Family")
    value = _named(family, "associated_type", "Value")
    _type_head(value.get("kind_annotation"), "Type", 1)
    _contract_roles(value, ["requires"])
    _exact_span(source, value, b"type Value<U : Type<u>> : Type<u> requires Formed(U);")
    if value.get("definition") is not None:
        raise ValueError("surface abstract associated family acquired a definition")
    selected = _named(family, "associated_type", "Selected")
    _type_head(selected.get("kind_annotation"), "Type", 1)
    _type_head(selected.get("definition"), "T", 0)
    _contract_roles(selected, ["requires"])
    legacy = _named(family, "associated_type", "Legacy")
    if legacy.get("kind_annotation") is not None or legacy.get("contracts") != []:
        raise ValueError("surface unannotated associated type fabricated a kind or law")
    readable = _named(family, "definition", "Readable")
    clauses = _contract_roles(readable, ["requires"])
    _exact_span(source, clauses[0], b"requires Ready(value)")
    if _texts(readable.get("value")) != ["Stable", "value"]:
        raise ValueError("surface definition contract displaced its defining expression")
    closed = _named(family, "function", "Closed")
    _contract_roles(closed, ["requires"])
    if _texts(closed.get("result")) != ["bool"] or closed.get("body") is not None:
        raise ValueError("surface function signature lost its return type or acquired a body")


def _type_expression_roles(source: bytes, result: dict[str, Json]) -> None:
    family = _named(result.get("ast"), "definition", "LoanType")
    _contract_roles(family, ["requires"])
    elimination = _object(family.get("value"), "type-valued elimination")
    motive = _object(elimination.get("motive"), "type-family motive")
    if elimination.get("kind") != "match_expression" or _texts(motive.get("name")) != ["mode"]:
        raise ValueError("surface type family lost its dependent elimination")
    _type_head(motive.get("type"), "Type", 1)
    arms = _sequence(elimination.get("cases"), "type-family branches")
    for arm, truth, mode in zip(arms, (True, False), ("ref", "in"), strict=True):
        branch = _object(arm, "type-family branch")
        if _object(branch.get("pattern"), "type-family pattern").get("value") is not truth:
            raise ValueError("surface type-family branch discriminant differs")
        expression = _object(branch.get("value"), "type expression")
        annotation = _object(expression.get("type"), "injected loan type")
        if expression.get("kind") != "type_expression" or annotation.get("modifier") != mode:
            raise ValueError("surface type expression erased its loan mode")
        _type_head(annotation.get("type"), "T", 0)
        _exact_span(source, expression, f"type {mode} T".encode())
    for name, kind, spelling in (("Product", "tuple_type", b"type (owned T, tracked Receipt)"),
                                 ("UnitType", "type", b"type Unit"),
                                 ("Callback", "group_type", None)):
        definition = _named(result.get("ast"), "definition", name)
        expression = _object(definition.get("value"), "type-valued definition")
        annotation = _object(expression.get("type"), "injected structural type")
        if expression.get("kind") != "type_expression" or annotation.get("kind") != kind:
            raise ValueError("surface injected structural type has the wrong role")
        if spelling is not None:
            _exact_span(source, expression, spelling)
        if name == "Callback":
            callable_type = _object(annotation.get("type"), "grouped injected callable")
            _contract_roles(callable_type, ["restores"])
            if callable_type.get("kind") != "function_type" or callable_type.get("mode") != "Fn":
                raise ValueError("surface injected callable type lost its call mode")


def _callable_kind_effect_roles(source: bytes, result: dict[str, Json]) -> None:
    higher = _named(result.get("ast"), "alias", "Higher")
    generic = _object(_sequence(higher.get("generics"), "higher-kinded binder")[0], "callable kind binder")
    kind = _object(generic.get("type"), "grouped callable kind")
    signature = _object(kind.get("type"), "callable kind signature")
    if kind.get("kind") != "group_type" or signature.get("kind") != "function_type":
        raise ValueError("surface callable kind lost its grouping or signature role")
    _exact_span(source, kind, b"(Fn(Type<u> value) -> Type<u>)")
    associated = _named(result.get("ast"), "associated_type", "Build")
    annotation = _object(associated.get("kind_annotation"), "associated callable kind")
    if annotation.get("kind") != "group_type":
        raise ValueError("surface associated callable kind lost its explicit boundary")
    _exact_span(source, annotation, b"(Fn(Type<u>) -> Type<u>)")
    _contract_roles(associated, ["requires"])
    factories = _named(result.get("ast"), "union", "Factories")
    bare = _constructor(factories, "Bare")
    callable_result = _object(bare.get("result"), "bare callable constructor result")
    if callable_result.get("kind") != "function_type" or _texts(callable_result.get("effects")) != ["Read"]:
        raise ValueError("surface constructor moved bare callable effects outside its result")
    _contract_roles(bare, ["requires"])
    grouped = _constructor(factories, "Grouped")
    boundary = _object(grouped.get("result"), "grouped callable constructor result")
    callable_result = _object(boundary.get("type"), "grouped result signature")
    if boundary.get("kind") != "group_type" or _texts(callable_result.get("effects")) != ["Read"]:
        raise ValueError("surface grouped callable result lost its own effect bound")
    contracts = _sequence(grouped.get("contracts"), "constructor effect contract")
    if (len(contracts) != 1 or _object(contracts[0], "constructor effects").get("kind") != "effects"
            or _texts(contracts[0]) != ["writes", "Storage"]):
        raise ValueError("surface grouped callable swallowed its constructor's effects")
    operation = _named(result.get("ast"), "function", "RequiresType")
    clauses = _sequence(operation.get("contracts"), "type-valued precondition and effects")
    if len(clauses) != 2:
        raise ValueError("surface type-valued contract swallowed the enclosing effect contract")
    precondition, effects = [_object(value, "type-valued operation contract") for value in clauses]
    expression_group = _object(precondition.get("value"), "grouped type-valued precondition")
    if expression_group.get("kind") != "group":
        raise ValueError("surface type-valued contract lost its explicit grouping")
    expression = _object(expression_group.get("value"), "type-valued precondition")
    if (precondition.get("role") != "requires" or expression.get("kind") != "type_expression"
            or effects.get("kind") != "effects" or _texts(effects) != ["writes", "Storage"]):
        raise ValueError("surface type expression confused callable and declaration effects")
    _exact_span(source, precondition, b"requires (type (Fn() -> bool ~> Read))")
    grouped_type = _object(expression.get("type"), "precondition's grouped callable")
    if _texts(_object(grouped_type.get("type"), "precondition signature").get("effects")) != ["Read"]:
        raise ValueError("surface precondition lost the injected callable's own effects")


def _effect_arrow_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    for alias, expected in (("Empty", ["none"]), ("Multiple", ["Read", "Write"]), ("Product", ["Read", "Write"])):
        signature = _object(_named(tree, "alias", alias).get("type"), "effectful callable")
        effects = _sequence(signature.get("effects"), "callable effects")
        if _texts(effects) != expected:
            raise ValueError(f"surface lost callable effects on {alias}")
        kinds = [_object(value, "effect operand").get("kind") for value in effects]
        if kinds != (["tuple_type"] if alias == "Product" else ["type"] * len(expected)):
            raise ValueError("surface confused an effect list with a single tuple operand")
    for annotation in (_named(tree, "alias", "Nested"), _named(tree, "let", "callbacks")):
        callback, outer = _type_head(annotation.get("type"), "Pair", 2)
        if _texts(_object(callback, "callback").get("effects")) != ["Read"]:
            raise ValueError("surface callable consumed the enclosing type argument")
        _type_head(outer, "Write", 0)
    clauses = _contract_roles(_named(tree, "function", "Copy"), ["requires", "effects"])
    _exact_span(source, clauses[0], b"requires Ready<T>")
    _exact_span(source, clauses[1], b"~> reads(src), writes(dst), !RawIO")
    if _texts(clauses[1].get("values")) != ["reads", "src", "writes", "dst", "!", "RawIO"]:
        raise ValueError("surface lost an effect bound or prohibition")


def _typed_callable_roles(source: bytes, result: dict[str, Json]) -> None:
    function = _named(result.get("ast"), "function", "Use")
    for name, mode, body_kind in (("update", "FnMut", "block"), ("consume", "FnOnce", "unary"),
                                  ("classify", "Fn", "match_expression")):
        binding = _named(function, "let", name)
        closure = _object(binding.get("value"), "explicit callable value")
        signature = _object(closure.get("signature"), "callable value signature")
        body = _object(closure.get("body"), "callable value body")
        if (closure.get("kind") != "typed_lambda" or signature.get("kind") != "function_type"
                or signature.get("mode") != mode or body.get("kind") != body_kind):
            raise ValueError("surface explicit callable confused signature, call mode or body")
        if name == "update":
            generics = _sequence(signature.get("generics"), "callable value local binders")
            if len(generics) != 1 or _object(generics[0], "local region").get("mode") != "region":
                raise ValueError("surface callable value lost its locally bound region")
            _exact_span(source, _object(generics[0], "local region"), b"region 'r")
            parameter = _object(_sequence(signature.get("parameters"), "callable parameters")[0], "scoped slot")
            scoped = _object(parameter.get("type"), "scoped slot annotation")
            loan = _object(scoped.get("type"), "exclusive slot loan")
            if (scoped.get("modifier") != "scoped" or loan.get("modifier") != "ref"
                    or _texts(loan.get("lifetime")) != ["'r"] or _texts(parameter.get("grade")) != ["q"]):
                raise ValueError("surface callable value displaced its scoped loan or grade")
            _exact_span(source, parameter, b"scoped ref<'r> T slot @ q")
            if _texts(signature.get("captures")) != ["C"] or _texts(signature.get("effects")) != ["Write"]:
                raise ValueError("surface callable value lost captures or effect bounds")
            clauses = _contract_roles(signature, ["requires", "restores"])
            _exact_span(source, clauses[1], b"restores Closed(final(slot))")
            if "Mutate" not in _texts(body) or "Closed" in _texts(body):
                raise ValueError("surface callable signature laws leaked into its executable body")
        elif name == "consume":
            _contract_roles(signature, ["ensures"])
            _exact_span(source, body, b"move item")
        else:
            _contract_roles(signature, [])
            _type_head(signature.get("result"), "Type", 1)
            expressions = [node for node in nodes(body) if node.get("kind") == "type_expression"]
            if len(expressions) != 2:
                raise ValueError("surface shared callable lost its type-valued branches")


def _typed_callable_composition_roles(source: bytes, result: dict[str, Json]) -> None:
    function = _named(result.get("ast"), "function", "Compose")
    statements = _sequence(_object(function.get("body"), "composition body").get("statements"),
                           "composition statements")
    first = _object(statements[0], "standalone callable statement")
    standalone = _object(first.get("value"), "standalone callable value")
    if first.get("kind") != "expression_statement" or standalone.get("kind") != "typed_lambda":
        raise ValueError("surface standalone callable became an annotation or declaration")
    _exact_span(source, standalone, b"Fn(Nat n) -> Nat => n")
    call = _object(_object(statements[1], "callback application statement").get("value"), "callback application")
    arguments = [_object(value, "nested callable argument")
                 for value in _sequence(call.get("arguments"), "nested callable arguments")]
    if call.get("kind") != "call" or [value.get("kind") for value in arguments] != ["typed_lambda", "typed_lambda"]:
        raise ValueError("surface nested callable arguments lost their expression roles")
    second_signature = _object(arguments[1].get("signature"), "zero-argument callback signature")
    if second_signature.get("mode") != "FnOnce" or second_signature.get("parameters") != []:
        raise ValueError("surface zero-argument callback lost its call mode or empty telescope")
    annotated = _named(function, "let", "annotated")
    annotation = _object(annotated.get("type"), "local callable annotation")
    initializer = _object(annotated.get("value"), "local callable initializer")
    if annotation.get("kind") != "function_type" or initializer.get("kind") != "typed_lambda":
        raise ValueError("surface callable local annotation and initializer became one signature")
    _exact_span(source, initializer, b"Fn(Nat item) -> Nat => item")
    returned = _object(_named(function, "let", "returning").get("value"), "callable factory")
    returned_signature = _object(returned.get("signature"), "factory signature")
    result_type = _object(returned_signature.get("result"), "factory result type")
    if (returned.get("kind") != "typed_lambda" or returned_signature.get("parameters") != []
            or result_type.get("kind") != "group_type"
            or _object(result_type.get("type"), "returned callable type").get("kind") != "function_type"
            or _object(returned.get("body"), "returned callable value").get("kind") != "typed_lambda"):
        raise ValueError("surface callable factory confused nested signature and value roles")
    for name, kind in (("graded", "typed_lambda"), ("inferred", "lambda")):
        closure = _object(_named(function, "let", name).get("value"), "graded callback")
        signature = _object(closure.get("signature"), "graded explicit signature") if kind == "typed_lambda" else closure
        parameter = _object(_sequence(signature.get("parameters"), "graded parameters")[0], "graded parameter")
        grade = _object(parameter.get("grade"), "callback-computed grade")
        callback = _object(_sequence(grade.get("arguments"), "grade-operation arguments")[0], "grade callback")
        if closure.get("kind") != kind or grade.get("kind") != "call" or callback.get("kind") != "typed_lambda":
            raise ValueError("surface grade lookahead confused its nested typed callback")
        if name == "inferred":
            _exact_span(source, _object(callback.get("body"), "grade callback block"), b"{ return 1; }")


def _typed_resource_error_roles(source: bytes, result: dict[str, Json]) -> None:
    function = _named(result.get("ast"), "function", "Invalid")
    duplicate = _object(_named(function, "let", "duplicate").get("value"), "invalid repeated-use callable")
    signature = _object(duplicate.get("signature"), "invalid repeated-use signature")
    parameter = _object(_sequence(signature.get("parameters"), "invalid callable parameter")[0], "zero-use owner")
    grade = _object(parameter.get("grade"), "authored zero-use grade")
    zero = _object(_sequence(grade.get("arguments"), "grade arguments")[0], "zero allowance")
    body = _object(duplicate.get("body"), "duplicated owner value")
    values = _sequence(body.get("values"), "duplicated owner components")
    if zero.get("value") != "0" or body.get("kind") != "tuple" or [_texts(value) for value in values] != [
            ["move", "p"], ["move", "p"]]:
        raise ValueError("surface syntax sanitized invalid grade or repeated ownership use")
    suspended = _object(_named(function, "let", "suspended").get("value"), "invalid suspended loan")
    checkpoints = [node for node in nodes(suspended.get("body"))
                   if node.get("kind") == "unary" and _texts(node.get("operator")) == ["await"]]
    if len(checkpoints) != 1:
        raise ValueError("surface syntax lost the explicit await under a scoped loan")
    _exact_span(source, checkpoints[0], b"await Ready()")


def _indexed_family_contract_roles(source: bytes, result: dict[str, Json]) -> None:
    for kind, name, law in (("union", "Outcome", "Separated"), ("inductive", "Vec", "Admissible"),
                             ("coinductive", "Stream", "Guarded")):
        family = _named(result.get("ast"), kind, name)
        clauses = _contract_roles(family, ["requires"])
        if _texts(clauses[0].get("value")) != [law, "T"]:
            raise ValueError("surface indexed-family law escaped its declaration")
    outcome = _named(result.get("ast"), "union", "Outcome")
    ready = _constructor(outcome, "Ready")
    _type_head(ready.get("result"), "Outcome", 1)
    clauses = _contract_roles(ready, ["ensures"])
    _exact_span(source, clauses[0], b"ensures Retained(value)")
    parameter = _object(_sequence(ready.get("parameters"), "ready owner")[0], "ready owner")
    if _texts(parameter.get("grade")) != ["NatExact"]:
        raise ValueError("surface constructor law displaced the owner's use grade")
    _contract_roles(_constructor(outcome, "Rejected"), ["restores"])
    _contract_roles(_constructor(outcome, "Empty"), [])
    cons = _constructor(_named(result.get("ast"), "inductive", "Vec"), "Cons")
    _contract_roles(cons, ["requires"])
    arguments = _type_head(cons.get("result"), "Vec", 2)
    if _object(arguments[1], "successor index").get("kind") != "group":
        raise ValueError("surface constructor contracts consumed the dependent result index")
    _contract_roles(_named(result.get("ast"), "definition", "Count"), ["requires", "ensures"])
    _contract_roles(_named(result.get("ast"), "union", "Legacy"), [])
    _contract_roles(_named(result.get("ast"), "definition", "Zero"), [])


def _stable_generic_literal_roles(source: bytes, result: dict[str, Json]) -> None:
    flags = _type_head(_named(result.get("ast"), "alias", "Flags").get("type"), "FlagsOf", 2)
    if [(_object(value, "Boolean index").get("kind"), _object(value, "Boolean index").get("value"))
            for value in flags] != [("bool", True), ("bool", False)]:
        raise ValueError("surface generic Boolean literals became names or normalized values")
    label = _type_head(_named(result.get("ast"), "alias", "Label").get("type"), "Named", 3)
    for value, kind, spelling in zip(label, ("string", "character", "hole"),
                                      (b'"wire"', b"'x'", b"?missing"), strict=True):
        literal = _object(value, "stable literal argument")
        if literal.get("kind") != kind:
            raise ValueError("surface generic literal changed its syntax role")
        if kind == "hole":
            if _texts(literal.get("name")) != [spelling.decode()]:
                raise ValueError("surface generic named hole lost its spelling")
        elif literal.get("value") != spelling.decode():
            raise ValueError("surface generic literal lost its quoted spelling")
        _exact_span(source, literal, spelling)
    mixed = _type_head(_named(result.get("ast"), "alias", "Mixed").get("type"), "Indexed", 4)
    numeric = _object(mixed[0], "represented generic index")
    if numeric.get("value") != "0002" or numeric.get("suffix") != "usize":
        raise ValueError("surface stable arguments changed represented numeric spelling")
    _exact_span(source, numeric, b"0002usize")
    if [_object(value, "mixed generic argument").get("kind") for value in mixed] != [
            "nat", "bool", "group", "type_argument"]:
        raise ValueError("surface stable arguments displaced expression and structural-type roles")
    application = next(node for node in nodes(result.get("ast")) if node.get("kind") == "generic_application")
    if [_object(value, "explicit stable argument").get("kind")
            for value in _sequence(application.get("arguments"), "explicit stable arguments")] != [
            "bool", "string", "character", "hole"]:
        raise ValueError("surface generic expression application lost its stable literals")


def _effect_resource_roles(source: bytes, result: dict[str, Json]) -> None:
    effect = _named(result.get("ast"), "effect", "Exchange")
    operation = _named(effect, "effect_operation", "Replace")
    result_type = _object(operation.get("result"), "effect owned reply")
    if result_type.get("modifier") != "owned":
        raise ValueError("surface effect reply lost its ownership modifier")
    arguments = _type_head(result_type.get("type"), "Buffer", 2)
    if _texts(arguments) != ["T", "n"]:
        raise ValueError("surface effect reply lost its stable dependent index")
    parameters = _sequence(operation.get("parameters"), "effect parameters")
    replacement = _object(parameters[0], "effect replacement")
    permit = _object(parameters[1], "effect permit")
    grade = _object(replacement.get("grade"), "effect parameter grade")
    if (len(parameters) != 2 or _texts(replacement.get("name")) != ["replacement"]
            or _texts(grade.get("callee")) != ["NatExact"]
            or _object(permit.get("type"), "effect tracked permit").get("modifier") != "tracked"):
        raise ValueError("surface effect parameter grade and authority roles differ")
    _exact_span(source, replacement, b"owned Buffer<T, n> replacement @ NatExact(1)")
    _exact_span(source, grade, b"NatExact(1)")
    bound = _object(operation.get("resumes"), "effect resumption bound")
    if (bound.get("kind") != "range" or _object(bound.get("start"), "bound start").get("value") != "0"
            or _object(bound.get("end"), "bound end").get("value") != "1"):
        raise ValueError("surface resumption allowance became a parameter-use grade")
    _exact_span(source, bound, b"0..1")
    contracts = _sequence(operation.get("contracts"), "effect resource contracts")
    if [_object(value, "effect contract").get("role", _object(value, "effect contract").get("kind"))
            for value in contracts] != ["requires", "ensures", "restores", "effects"]:
        raise ValueError("surface effect resource contracts lost their ordered roles")
    for clause, spelling in zip(contracts, (b"requires Available(replacement)", b"ensures Returned(result)",
                                            b"restores Closed(result)", b"~> writes(replacement)"), strict=True):
        _exact_span(source, _object(clause, "effect contract"), spelling)
    observer = _named(effect, "effect_operation", "Observe")
    if observer.get("resumes") is not None or _texts(observer.get("contracts")) != ["ObserverReady"]:
        raise ValueError("surface effect contracts require or swallow a resumption bound")
    plain = _named(effect, "effect_operation", "Plain")
    if plain.get("contracts") != [] or plain.get("resumes") is not None:
        raise ValueError("surface plain effect operation fabricated contracts or a bound")
    borrowed = _named(effect, "effect_operation", "Borrow")
    loan = _object(borrowed.get("result"), "effect returned loan")
    if loan.get("modifier") != "ref" or _texts(loan.get("lifetime")) != ["'input"]:
        raise ValueError("surface effect contract displaced its returned-loan lifetime")
    _exact_span(source, loan, b"ref<'input> T")
    named = _sequence(borrowed.get("contracts"), "borrow contracts")
    expected = (
        ("requires", "HasEntry", "Nonempty(input)"),
        ("ensures", "PointsInside", "Contains(input, result)"),
        ("restores", "WriteBack", "Preserved(input, final(result))"),
    )
    for item, (role, label, predicate) in zip(named, expected, strict=True):
        clause = _object(item, "borrow clause")
        if clause.get("role") != role or _texts(clause.get("name")) != [label]:
            raise ValueError("surface borrow clause lost its role or name")
        _exact_span(source, clause, f"{role} {label}: {predicate}".encode())
        _exact_span(source, _object(clause["name"], "borrow name"), label.encode())
        _exact_span(source, _object(clause["value"], "borrow predicate"), predicate.encode())


def _container_resource_roles(source: bytes, result: dict[str, Json]) -> None:
    expected = (("record", "LocalCell", ["requires", "invariant"]),
                ("record", "BoundedBuffer", ["invariant", "invariant", "invariant"]),
                ("interface", "Storage", ["requires"]), ("interface", "IRepeatable", ["requires"]),
                ("machine", "Counter", ["invariant"]), ("hardware", "Clocked", ["requires", "invariant"]))
    for kind, name, roles in expected:
        container = _named(result.get("ast"), kind, name)
        contracts = _sequence(container.get("contracts"), "container resource contracts")
        if [_object(value, "container contract").get("role") for value in contracts] != roles:
            raise ValueError(f"surface {kind} {name} lost its own resource contracts")
    cell = _named(result.get("ast"), "record", "LocalCell")
    unnamed_invariant = _object(_sequence(cell.get("contracts"), "cell contracts")[1], "cell invariant")
    if set(unnamed_invariant) != {"kind", "span", "role", "value"}:
        raise ValueError("surface unnamed invariant acquired a clause name or unexpected field")
    _exact_span(source, unnamed_invariant, b"invariant Closed(this)")
    if _texts(_named(cell, "field", "Value").get("grade")) != ["q"]:
        raise ValueError("surface container contract displaced a field grade")
    closed = _named(cell, "function", "Close")
    if _texts(closed.get("contracts")) != ["Opened", "this", "Closed", "this"]:
        raise ValueError("surface container invariant swallowed its member's contracts")
    buffer = _named(result.get("ast"), "record", "BoundedBuffer")
    named_clauses = [_object(value, "named buffer invariant")
                     for value in _sequence(buffer.get("contracts"), "buffer contracts")]
    expected_clauses = (
        ("LengthBound", b"invariant LengthBound: Nat(this.length) <= capacity"),
        ("InitializedPrefix", b"invariant InitializedPrefix: LivePrefix(this.slots, 0usize, this.length)"),
        ("VacantSuffix", b"invariant VacantSuffix: VacantRange(this.slots, this.length, capacity)"),
    )
    for clause, (clause_name, spelling) in zip(named_clauses, expected_clauses, strict=True):
        if (set(clause) != {"kind", "span", "role", "name", "value"}
                or clause.get("role") != "invariant"
                or _texts(clause.get("name")) != [clause_name]):
            raise ValueError("surface named invariant lost its clause name or value role")
        _exact_span(source, clause, spelling)
        _exact_span(source, _object(clause.get("name"), "invariant clause name"), clause_name.encode())
    relocate = _named(buffer, "function", "RelocateInto")
    opened = [node for node in nodes(relocate) if node.get("kind") == "open_invariant"]
    scopes = [node for node in nodes(relocate) if node.get("kind") == "scope"]
    if len(opened) != 2 or len(scopes) != 1:
        raise ValueError("surface selective-lifting fixture lost an open or task-scope block")
    lifted_pair, lifted_trailing = opened
    unlifted = scopes[0]
    for scope_node, expected_lifts, spelling in (
        (
            lifted_pair,
            ["InitializedPrefix", "VacantSuffix"],
            b"open (ref this, ref destination) lifts InitializedPrefix, VacantSuffix {\n"
            b"            CopyRepresentation(source: in this.slots, destination: ref destination.slots, count: this.length);\n"
            b"            TransferType<T>(source: ref this.slots, destination: ref destination.slots, count: this.length);\n"
            b"            destination.length = this.length;\n"
            b"            this.length = 0usize;\n"
            b"        }",
        ),
        (
            lifted_trailing,
            ["LengthBound"],
            b"open (ref this) lifts LengthBound, {\n            Touch(in this.length);\n        }",
        ),
    ):
        if set(scope_node) != {"kind", "span", "resources", "lifts", "body"}:
            raise ValueError("surface open block changed its required AST fields")
        _exact_span(source, scope_node, spelling)
        lifts = [_object(item, "lifted clause name")
                 for item in _sequence(scope_node.get("lifts"), "lifted clause names")]
        if [_texts(item) for item in lifts] != [[name] for name in expected_lifts]:
            raise ValueError("surface open lifts list changed its clause names or order")
        scope_start = _sequence(scope_node.get("span"), "open block span")[0]
        if type(scope_start) is not int:
            raise ValueError("surface open block lacks an integer start offset")
        for item, clause_name in zip(lifts, expected_lifts, strict=True):
            clause_offset = source.index(clause_name.encode(), scope_start)
            if item.get("span") != [clause_offset, clause_offset + len(clause_name)]:
                raise ValueError("surface lifted clause identifier lost its exact UTF-8 byte span")
    if set(unlifted) != {"kind", "span", "resources", "body"}:
        raise ValueError("surface task scope fabricated a lifts field")
    storage = _named(result.get("ast"), "interface", "Storage")
    read = _named(storage, "function", "Read")
    if _texts(read.get("contracts")) != ["Readable", "this", "Stable", "result"]:
        raise ValueError("surface interface law swallowed its operation contracts")
    nested = _named(storage, "record", "Nested")
    if _texts(nested.get("contracts")) != ["InnerLaw"]:
        raise ValueError("surface nested container law was attached to its parent")
    if _named(result.get("ast"), "record", "Empty").get("contracts") != []:
        raise ValueError("surface unconstrained container fabricated resource contracts")


def _named_handler_roles(source: bytes, result: dict[str, Json]) -> None:
    def capability(handler: dict[str, Json], expected: str) -> None:
        binding = _object(handler.get("capability"), "handler capability binder")
        if _texts(binding) != [expected]:
            raise ValueError("surface handler capability was attached to another handler")
        start = source.index(b"as " + expected.encode()) + len(b"as ")
        if binding.get("span") != [start, start + len(expected)]:
            raise ValueError("surface handler capability lost its original-byte binder span")

    nested = _named(result.get("ast"), "function", "Nested")
    terminal = next(node for node in nodes(nested) if node.get("kind") == "return")
    outer = _object(terminal.get("value"), "outer handler")
    inner = _object(outer.get("value"), "inner handler")
    capability(outer, "outer")
    capability(inner, "inner")
    if outer.get("shallow") is not False or inner.get("shallow") is not False:
        raise ValueError("surface named deep handlers changed mode")
    call = _object(inner.get("value"), "explicit operation call")
    if call.get("kind") != "call" or _texts(call.get("callee")) != ["inner", "Read"]:
        raise ValueError("surface named capability call acquired a new operation primitive")
    clauses = _sequence(inner.get("clauses"), "inner handler clauses")
    operation = _object(clauses[0], "inner operation clause")
    resumed = _object(operation.get("body"), "forwarding resumption")
    if (_texts(operation.get("continuation")) != ["nested"]
            or resumed.get("kind") != "resume" or _texts(resumed.get("value")) != ["outer", "Read"]):
        raise ValueError("surface explicit forwarding lost its outer capability or continuation")
    reinstall = _named(result.get("ast"), "function", "Reinstall")
    handlers = [node for node in nodes(reinstall) if node.get("kind") in {"handle", "rehandle"}]
    shallow = next(node for node in handlers if node.get("shallow") is True)
    rehandled = next(node for node in handlers if node.get("kind") == "rehandle")
    capability(shallow, "current")
    capability(rehandled, "replacement")
    if rehandled not in list(nodes(shallow.get("clauses"))):
        raise ValueError("surface rehandler was detached from the shallow operation clause")
    unnamed = [node for node in handlers if node.get("capability") is None]
    if len(unnamed) != 1 or "capability" not in unnamed[0]:
        raise ValueError("surface unnamed handler lacks its explicit null capability field")
    shadow = _named(result.get("ast"), "function", "Shadow")
    bindings = [_object(node.get("capability"), "shadowed handler capability")
                for node in nodes(shadow) if node.get("kind") == "handle"]
    starts = (source.index(b"as same") + 3, source.index(b"as same", source.index(b"as same") + 1) + 3)
    spans = [binding.get("span") for binding in bindings]
    if (len(bindings) != 2 or any(_texts(binding) != ["same"] for binding in bindings)
            or any([start, start + 4] not in spans for start in starts)):
        raise ValueError("surface same-spelled handler binders lost their distinct source identities")


def _dependent_match_roles(source: bytes, result: dict[str, Json]) -> None:
    unpack = _named(result.get("ast"), "function", "Unpack")
    expression = next(node for node in nodes(unpack) if node.get("kind") == "match_expression")
    motive = _object(expression.get("motive"), "dependent expression motive")
    if motive.get("kind") != "match_motive" or _texts(motive.get("name")) != ["packed"]:
        raise ValueError("surface dependent match lost its scrutinee binder")
    _exact_span(source, motive, b"as packed : Vec<byte, packed.Length>")
    binder = source.index(b"as packed") + len(b"as ")
    if _object(motive.get("name"), "motive binder").get("span") != [binder, binder + len(b"packed")]:
        raise ValueError("surface motive name span was conflated with a branch binder")
    arguments = _type_head(motive.get("type"), "Vec", 2)
    if _texts(arguments[1]) != ["packed.Length"]:
        raise ValueError("surface motive lost its dependent result index")
    _exact_span(source, _object(motive.get("type"), "motive result type"), b"Vec<byte, packed.Length>")
    arm = _object(_sequence(expression.get("cases"), "dependent expression arms")[0], "dependent arm")
    if arm.get("kind") != "expression_case" or _texts(arm.get("pattern")) != ["Packed", "count", "bytes"]:
        raise ValueError("surface expression match lost its distinct branch bindings")
    _exact_span(source, _object(arm.get("pattern"), "dependent arm pattern"), b"Packed(count, bytes)")
    if _texts(arm.get("value")) != ["bytes"] or "statements" in arm:
        raise ValueError("surface expression arm value became a statement body")
    value_start = source.index(b"=> bytes,") + len(b"=> ")
    if _object(arm.get("value"), "dependent arm value").get("span") != [value_start, value_start + 5]:
        raise ValueError("surface expression arm value span differs")
    inspect = _named(result.get("ast"), "function", "Inspect")
    statement = next(node for node in nodes(inspect) if node.get("kind") == "match")
    annotated = _object(statement.get("motive"), "statement motive")
    if _texts(annotated.get("name")) != ["choice"]:
        raise ValueError("surface statement match lost its motive")
    _type_head(annotated.get("type"), "Nat", 0)
    if any(_object(case, "statement arm").get("kind") != "case"
           or "statements" not in _object(case, "statement arm")
           for case in _sequence(statement.get("cases"), "statement arms")):
        raise ValueError("surface statement match became an expression arm")
    nested = _named(result.get("ast"), "function", "Nested")
    matches = [node for node in nodes(nested) if node.get("kind") == "match_expression"]
    if len(matches) != 2 or any(match.get("motive") is not None for match in matches):
        raise ValueError("surface inferred nested matches fabricated a motive")
    returned = next(node for node in nodes(nested) if node.get("kind") == "return")
    addition = _object(returned.get("value"), "match-containing addition")
    product = _object(addition.get("right"), "match-containing product")
    if (_texts(addition.get("operator")) != ["+"] or _texts(product.get("operator")) != ["*"]
            or _object(product.get("left"), "multiplicative match").get("kind") != "match_expression"):
        raise ValueError("surface match expression changed surrounding operator precedence")
    borrow = _named(result.get("ast"), "function", "Borrow")
    loan = _object(_type_head(borrow.get("result"), "Result", 2)[0], "returned branch loan")
    if loan.get("modifier") != "ref" or _texts(loan.get("lifetime")) != ["'workspace.bytes"]:
        raise ValueError("surface dependent branch lost its place-named result loan")
    call = next(node for node in nodes(borrow)
                if node.get("kind") == "call" and _texts(node.get("callee")) == ["Wrap"])
    argument = _object(_sequence(call.get("arguments"), "call match argument")[0], "match argument")
    if argument.get("kind") != "match_expression" or _texts(argument.get("motive")) != ["outcome", "LoanResult", "outcome"]:
        raise ValueError("surface match expression failed to compose with a call")


def _field_grade_roles(source: bytes, result: dict[str, Json]) -> None:
    box = _named(result.get("ast"), "record", "Box")
    value = _named(box, "field", "Value")
    if _texts(value.get("grade")) != ["q"] or value.get("value") is not None:
        raise ValueError("surface field grade was dropped or became an initializer")
    start = source.index(b"Value @ q") + len(b"Value @ ")
    if _object(value.get("grade"), "field use grade").get("span") != [start, start + 1]:
        raise ValueError("surface field grade lost its own byte span")
    debt = _named(box, "field", "Debt")
    if (_object(debt.get("type"), "tracked field").get("modifier") != "tracked"
            or _texts(_object(debt.get("grade"), "tracked field grade").get("callee")) != ["NatExact"]):
        raise ValueError("surface tracked field's modifier and grade were conflated")
    count = _named(box, "field", "Count")
    _exact_span(source, count, b"public Nat Count @ (q + 1) = 0;")
    _exact_span(source, _object(count.get("grade"), "computed field grade"), b"(q + 1)")
    initialized = _object(count.get("value"), "graded field initializer")
    if initialized.get("kind") != "nat" or initialized.get("value") != "0":
        raise ValueError("surface graded field lost its separate initializer")
    if _named(box, "field", "Plain").get("grade") is not None:
        raise ValueError("surface ungraded field acquired an implicit grade")


def _generic_impl_roles(source: bytes, result: dict[str, Json]) -> None:
    implementations = [node for node in nodes(result.get("ast")) if node.get("kind") == "impl"]
    if len(implementations) != 2:
        raise ValueError("surface generic and callable implementation count differs")
    implementation, callable_impl = implementations
    generics = _sequence(implementation.get("generics"), "implementation telescope")
    if [_object(value, "implementation binder").get("mode") for value in generics] != ["type", "grade"]:
        raise ValueError("surface implementation lost its generic binder roles")
    constraint, _ = _contract_roles(implementation, ["type_constraint", "requires"])
    _type_constraint(source, constraint, "T", [("Core.IRepeatable", ["q"]), ("IDuplicate", [])],
                     b"where T : Core.IRepeatable<q>, IDuplicate")
    _type_head(implementation.get("target"), "Box", 2)
    _type_head(implementation.get("interface"), "IDuplicate", 0)
    member = _named(implementation, "function", "Split")
    clauses = _sequence(member.get("contracts"), "implementation member contracts")
    if len(clauses) != 1 or _object(clauses[0], "member postcondition").get("role") != "ensures":
        raise ValueError("surface generic instance swallowed its member postcondition")
    grouped = _object(callable_impl.get("target"), "grouped callable implementation target")
    target = _object(grouped.get("type"), "callable implementation target")
    _type_head(callable_impl.get("interface"), "ICallable", 0)
    if (grouped.get("kind") != "group_type" or target.get("kind") != "function_type"
            or _texts(target.get("effects")) != ["Read"] or target.get("contracts") != []
            or _texts(callable_impl.get("contracts")) != ["Reusable", "Read"]):
        raise ValueError("surface callable target effects absorbed its implementation law")


def _scoped_callable_roles(source: bytes, result: dict[str, Json]) -> None:
    alias = _named(result.get("ast"), "alias", "Update")
    callable_type = _object(alias.get("type"), "locally quantified callable")
    generics = _sequence(callable_type.get("generics"), "callable generic telescope")
    if [_object(value, "callable generic").get("mode") for value in generics] != ["region", "grade"]:
        raise ValueError("surface callable failed to bind its own region and grade")
    _exact_span(source, _object(generics[0], "local region"), b"region 'loan")
    parameter = _object(_sequence(callable_type.get("parameters"), "scoped callable parameter")[0], "scoped parameter")
    scoped = _object(parameter.get("type"), "scoped annotation")
    loan = _object(scoped.get("type"), "locally named loan")
    if (scoped.get("modifier") != "scoped" or loan.get("modifier") != "ref"
            or _texts(loan.get("lifetime")) != ["'loan"] or _texts(parameter.get("grade")) != ["q"]):
        raise ValueError("surface callable lost scoped loan or binder-grade composition")
    _exact_span(source, parameter, b"scoped ref<'loan> T value @ q")
    if _texts(callable_type.get("captures")) != ["C"] or _texts(callable_type.get("effects")) != ["Write"]:
        raise ValueError("surface callable contracts displaced captures or effects")
    clauses = _sequence(callable_type.get("contracts"), "callable contracts")
    if [_object(value, "callable contract").get("role") for value in clauses] != ["requires", "restores"]:
        raise ValueError("surface locally quantified callable lost its contract block")
    _exact_span(source, _object(clauses[1], "callable restoration"), b"restores Valid(final(value))")
    operation = _named(result.get("ast"), "function", "Apply")
    outer = _sequence(operation.get("contracts"), "enclosing operation contracts")
    if [_object(value, "outer contract").get("role") for value in outer] != ["requires", "ensures"]:
        raise ValueError("surface callback contracts escaped their delimiter")
    callbacks = [node for node in nodes(operation) if node.get("kind") == "function_type"]
    if len(callbacks) != 1 or _texts(callbacks[0].get("contracts")) != ["CallbackReady", "selected", "CallbackClosed", "selected"]:
        raise ValueError("surface enclosing operation swallowed callback contracts")
    plain = _object(_named(result.get("ast"), "alias", "Plain").get("type"), "plain callable")
    if plain.get("generics") != [] or plain.get("contracts") != []:
        raise ValueError("surface plain callable fabricated generic binders or laws")


def _callable_telescope_roles(source: bytes, result: dict[str, Json]) -> None:
    alias = _named(result.get("ast"), "alias", "Dependent")
    generics = _sequence(alias.get("generics"), "alias telescope")
    if [_object(value, "alias generic").get("mode") for value in generics] != ["captures", "grade"]:
        raise ValueError("surface generic alias lost capture/grade binder kinds")
    callable_type = _object(alias.get("type"), "dependent callable type")
    parameters = _sequence(callable_type.get("parameters"), "callable telescope")
    if len(parameters) != 2 or callable_type.get("mode") != "Fn":
        raise ValueError("surface dependent callable telescope differs")
    length, data = [_object(value, "callable parameter") for value in parameters]
    if any(value.get("kind") != "parameter" for value in (length, data)):
        raise ValueError("surface callable parameters are not uniform binder nodes")
    if _texts(length.get("name")) != ["n"] or length.get("grade") is not None:
        raise ValueError("surface callable index binder acquired the next parameter's grade")
    _type_head(length.get("type"), "Nat", 0)
    _exact_span(source, length, b"Nat n")
    name_start = source.index(b"Nat n") + len(b"Nat ")
    if _object(length.get("name"), "index binder name").get("span") != [name_start, name_start + 1]:
        raise ValueError("surface callable binder name lost its own byte span")
    if _texts(data.get("name")) != ["bytes"] or _texts(data.get("grade")) != ["q"]:
        raise ValueError("surface callable grade is not attached to the byte-view parameter")
    _exact_span(source, data, b"in Span<byte, n> bytes @ q")
    grade_start = source.index(b"bytes @ q") + len(b"bytes @ ")
    if _object(data.get("grade"), "callable grade").get("span") != [grade_start, grade_start + 1]:
        raise ValueError("surface callable grade lost its own byte span")
    loan = _object(data.get("type"), "callable argument loan")
    if loan.get("modifier") != "in":
        raise ValueError("surface dependent argument loan mode differs")
    _type_head(loan.get("type"), "Span", 2)
    returned = _object(callable_type.get("result"), "dependent result")
    arguments = _type_head(returned, "Vec", 2)
    if _texts(arguments[1]) != ["n"]:
        raise ValueError("surface dependent result no longer names its input binder")
    _exact_span(source, returned, b"Vec<byte, n>")
    index_start = source.index(b"Vec<byte, n>") + len(b"Vec<byte, ")
    if _object(arguments[1], "result index").get("span") != [index_start, index_start + 1]:
        raise ValueError("surface result index span was conflated with its declaration")
    if _texts(callable_type.get("captures")) != ["C"] or _texts(callable_type.get("effects")) != ["Read"]:
        raise ValueError("surface dependent callable lost its capture/effect suffix")
    unnamed = _object(_named(result.get("ast"), "alias", "Unnamed").get("type"), "unnamed callable")
    argument = _object(_sequence(unnamed.get("parameters"), "unnamed telescope")[0], "unnamed argument")
    if argument.get("kind") != "parameter" or argument.get("name") is not None or argument.get("grade") is not None:
        raise ValueError("surface unnamed callable argument fabricated a binding or grade")
    higher = _object(_named(result.get("ast"), "alias", "Higher").get("type"), "higher callable")
    outer = _object(_sequence(higher.get("parameters"), "higher telescope")[0], "higher parameter")
    nested = _object(_object(outer.get("type"), "nested loan").get("type"), "nested callable")
    if nested.get("kind") != "function_type" or _texts(outer.get("name")) != ["build"]:
        raise ValueError("surface nested callable swallowed its enclosing binder")
    nested_parameter = _object(_sequence(nested.get("parameters"), "nested telescope")[0], "nested index")
    if _texts(nested_parameter.get("name")) != ["width"]:
        raise ValueError("surface nested callable lost its independent index binder")
    lambda_parameter = _named(result.get("ast"), "lambda_parameter", "n")
    if _texts(lambda_parameter.get("grade")) != ["q"]:
        raise ValueError("surface lambda parameter lost its use grade")
    _exact_span(source, lambda_parameter, b"Nat n @ q")
    value = _named(result.get("ast"), "lambda_parameter", "value")
    grade = _object(value.get("grade"), "lambda grade application")
    if grade.get("kind") != "call" or _texts(grade.get("callee")) != ["NatExact"]:
        raise ValueError("surface lambda grade is not an ordinary domain application")
    _exact_span(source, value, b"byte value @ NatExact(1)")


def _product_roles(source: bytes, result: dict[str, Json]) -> None:
    pair = _object(_named(result.get("ast"), "alias", "Pair").get("type"), "product alias")
    if pair.get("kind") != "tuple_type" or len(_sequence(pair.get("types"), "product components")) != 2:
        raise ValueError("surface product type lost component roles")
    _exact_span(source, pair, b"(T, U,)")
    group = _object(_named(result.get("ast"), "alias", "Group").get("type"), "group type")
    if group.get("kind") != "group_type":
        raise ValueError("surface single type parentheses became a product")
    _type_head(group.get("type"), "Nat", 0)
    _exact_span(source, group, b"(Nat)")
    unit = _object(_named(result.get("ast"), "alias", "Empty").get("type"), "unit alias")
    if unit.get("kind") != "type":
        raise ValueError("surface unit type conflated with value syntax")
    _exact_span(source, unit, b"Unit")
    package = _named(result.get("ast"), "function", "Package")
    returned = _object(package.get("result"), "resource product result")
    outer = _sequence(returned.get("types"), "resource product types")
    if returned.get("kind") != "tuple_type" or len(outer) != 2:
        raise ValueError("surface returned resource product shape differs")
    first, second = [_object(value, "resource component") for value in outer]
    inner = _sequence(second.get("types"), "nested resource types")
    if (first.get("modifier") != "owned" or second.get("kind") != "tuple_type"
            or len(inner) != 2 or _object(inner[0], "receipt type").get("modifier") != "tracked"
            or _object(inner[1], "empty type").get("kind") != "type"):
        raise ValueError("surface product erased resource modifiers or nesting")
    destructures = [node for node in nodes(result.get("ast")) if node.get("kind") == "let_pattern"]
    if len(destructures) != 1:
        raise ValueError("surface local product elimination lost its statement role")
    destructure = destructures[0]
    _exact_span(source, destructure, b"let (owner, (receipt, ())) = package;")
    pattern = _object(destructure.get("pattern"), "local product pattern")
    _exact_span(source, pattern, b"(owner, (receipt, ()))")
    fields = _sequence(pattern.get("patterns"), "product pattern fields")
    if pattern.get("kind") != "tuple_pattern" or len(fields) != 2:
        raise ValueError("surface local product pattern shape differs")
    binding = _object(fields[0], "owner binding")
    if binding.get("kind") != "binding_pattern" or _texts(binding.get("name")) != ["owner"]:
        raise ValueError("surface product owner field is not a binding pattern")
    _exact_span(source, binding, b"owner")
    nested = _object(fields[1], "nested product pattern")
    nested_fields = _sequence(nested.get("patterns"), "nested product pattern fields")
    if (nested.get("kind") != "tuple_pattern" or len(nested_fields) != 2
            or _object(nested_fields[1], "unit pattern").get("kind") != "unit_pattern"):
        raise ValueError("surface dependent resource pattern flattened or dropped its unit")
    if _texts(destructure.get("value")) != ["package"]:
        raise ValueError("surface product binding source was not retained")
    wildcards = [node for node in nodes(result.get("ast")) if node.get("kind") == "wildcard_pattern"]
    if len(wildcards) != 1:
        raise ValueError("surface wildcard pattern became a constructor or binding")
    _exact_span(source, wildcards[0], b"_")


def _explicit_type_argument_roles(source: bytes, result: dict[str, Json]) -> None:
    returned = _named(result.get("ast"), "alias", "Returned")
    arguments = _type_head(returned.get("type"), "Result", 2)
    explicit = _object(arguments[0], "explicit type argument")
    product = _object(explicit.get("type"), "explicit product type")
    if explicit.get("kind") != "type_argument" or product.get("kind") != "tuple_type":
        raise ValueError("surface explicit structural type argument lost its discriminator")
    _exact_span(source, explicit, b"type (owned Packet, tracked Receipt)")
    _exact_span(source, product, b"(owned Packet, tracked Receipt)")
    value = _named(result.get("ast"), "alias", "Value")
    argument = _object(_type_head(value.get("type"), "Indexed", 1)[0], "generic tuple value")
    if argument.get("kind") != "group" or _object(argument.get("value"), "tuple value").get("kind") != "tuple":
        raise ValueError("surface parenthesized generic value was reinterpreted as a type")
    _exact_span(source, argument, b"((a, b))")


def _structural_annotation_roles(source: bytes, result: dict[str, Json]) -> None:
    local = _named(result.get("ast"), "let", "local")
    annotation = _object(local.get("type"), "place-named grouped loan")
    if annotation.get("modifier") != "ref" or _texts(annotation.get("lifetime")) != ["'this.text"]:
        raise ValueError("surface structural local annotation lost its place-named loan")
    group = _object(annotation.get("type"), "grouped view type")
    if group.get("kind") != "group_type":
        raise ValueError("surface structural local grouping lost its type role")
    _type_head(group.get("type"), "Span", 1)
    _exact_span(source, annotation, b"ref<'this.text> (Span<byte>)")
    for name, kind, spelling in (("pair", "tuple_type", b"(owned Packet, tracked Receipt) pair"),
                                 ("value", "type", b"Unit value"),
                                 ("number", "group_type", b"(Nat) number")):
        parameter = _named(result.get("ast"), "lambda_parameter", name)
        if _object(parameter.get("type"), "lambda structural annotation").get("kind") != kind:
            raise ValueError("surface structural lambda parameter lost its type role")
        _exact_span(source, parameter, spelling)


def _conditional_shape(value: Json) -> Json:
    if value is None:
        return None
    statement = _object(value, "unbraced statement")
    if statement.get("kind") == "if":
        condition = _object(statement.get("condition"), "unbraced condition")
        if condition.get("kind") != "name":
            raise ValueError("surface conditional parentheses became a type annotation")
        names: list[Json] = list(_texts(condition))
        return ["if", names, _conditional_shape(statement.get("then")),
                _conditional_shape(statement.get("else"))]
    if statement.get("kind") == "assignment":
        assigned = _object(statement.get("value"), "unbraced assigned value")
        if (_texts(statement.get("target")) != ["value"]
                or _texts(statement.get("operator")) != ["="] or assigned.get("kind") != "nat"):
            raise ValueError("surface unbraced assignment was reinterpreted as a declaration")
        return ["set", assigned.get("value")]
    raise ValueError("surface unbraced conditional lost its assignment/conditional body")


def _callback_grade_roles(result: dict[str, Json]) -> None:
    declaration = _named(result.get("ast"), "function", "Declared")
    declared = _named(declaration, "parameter", "x")
    use = _named(result.get("ast"), "function", "Use")
    inferred = _named(use, "lambda_parameter", "x")
    for parameter in (declared, inferred):
        grade = _object(parameter.get("grade"), "callback-valued grade")
        if grade.get("kind") != "call" or _texts(grade.get("callee")) != ["Grade", "Of"]:
            raise ValueError("surface callback-valued grade detached from its binder")
        arguments = _sequence(grade.get("arguments"), "grade callback arguments")
        if len(arguments) != 1:
            raise ValueError("surface grade callback call lost its argument boundary")
        callback = _object(arguments[0], "grade callback")
        if callback.get("kind") != "lambda":
            raise ValueError("surface grade callback lost its lambda role")
        nested = _sequence(callback.get("parameters"), "grade callback parameters")
        if len(nested) != 1 or _texts(_object(nested[0], "grade callback parameter").get("name")) != ["n"]:
            raise ValueError("surface grade callback binder was conflated with the outer binder")
        body = _object(callback.get("body"), "grade callback block")
        statements = _sequence(body.get("statements"), "grade callback statements")
        if body.get("kind") != "block" or len(statements) != 3:
            raise ValueError("surface grade lookahead lost a callback block or statement")
        marker, delimiter, returned = [_object(value, "grade callback statement") for value in statements]
        text = _object(marker.get("value"), "grade callback string")
        character = _object(delimiter.get("value"), "grade callback character")
        if (marker.get("kind") != "let" or _texts(marker.get("name")) != ["marker"]
                or text.get("kind") != "string" or text.get("value") != '"}; ) @"'
                or delimiter.get("kind") != "let" or _texts(delimiter.get("name")) != ["delimiter"]
                or character.get("kind") != "character" or character.get("value") != "'}'"):
            raise ValueError("surface grade lookahead interpreted literal delimiters as structure")
        if returned.get("kind") != "return" or _texts(returned.get("value")) != ["n"]:
            raise ValueError("surface grade callback lost its return after literal/comment delimiters")


def _unbraced_if_roles(result: dict[str, Json]) -> None:
    expected: dict[str, Json] = {
        "Bare": ["if", ["ready"], ["set", "1"], None],
        "Paired": ["if", ["ready"], ["set", "1"], ["set", "2"]],
        "Nearest": ["if", ["ready"], ["if", ["permitted"], ["set", "1"], ["set", "2"]], None],
        "Chain": ["if", ["ready"], ["set", "1"], ["if", ["permitted"], ["set", "2"], ["set", "3"]]],
        "Trivia": ["if", ["ready"], ["set", "1"], None],
    }
    for name, shape in expected.items():
        function = _named(result.get("ast"), "function", name)
        body = _object(function.get("body"), "conditional function body")
        statements = _sequence(body.get("statements"), "conditional body statements")
        if len(statements) != 1 or _conditional_shape(statements[0]) != shape:
            raise ValueError(f"surface unbraced conditional/nearest-else shape differs in {name}")


def _indexed_constructor_roles(source: bytes, result: dict[str, Json]) -> None:
    vector = _named(result.get("ast"), "inductive", "Vec")
    for name in ("Nil", "Cons"):
        constructor = _constructor(vector, name)
        returned = _object(constructor.get("result"), "indexed constructor result")
        if returned.get("kind") != "type" or _texts(returned.get("name")) != ["Vec"]:
            raise ValueError("surface indexed constructor result head differs")
        arguments = returned.get("arguments")
        if not isinstance(arguments, list) or len(arguments) != 2 or _texts(arguments[0]) != ["T"]:
            raise ValueError("surface indexed constructor type arguments differ")
        index = _object(arguments[1], "constructor result index")
        if name == "Nil":
            if index.get("kind") != "nat" or index.get("value") != "0":
                raise ValueError("surface empty-vector constructor lost its zero index")
        else:
            if index.get("kind") != "group":
                raise ValueError("surface successor constructor lost its grouped index")
            addition = _object(index.get("value"), "successor index")
            right = _object(addition.get("right"), "successor constant")
            if (addition.get("kind") != "binary" or _texts(addition.get("operator")) != ["+"]
                    or _texts(addition.get("left")) != ["m"] or right.get("kind") != "nat"
                    or right.get("value") != "1"):
                raise ValueError("surface successor constructor index roles differ")
    natural = _named(result.get("ast"), "inductive", "Natural")
    successor = _constructor(natural, "Succ")
    if "result" not in successor or successor["result"] is not None:
        raise ValueError("surface unindexed constructor needs an explicit absent result")
    reflexive = _named(result.get("ast"), "lemma", "Reflexive")
    witness = _named(result.get("ast"), "theorem", "Witness")
    if "proposition" in reflexive or "proposition" in witness:
        raise ValueError("surface theorem or lemma retained legacy proposition field")
    _contract_roles(reflexive, ["requires", "ensures"])
    _contract_roles(witness, ["ensures"])
    body = _object(reflexive.get("body"), "lemma proof block")
    statements = [_object(item, "lemma proof statement")
                  for item in _sequence(body.get("statements"), "lemma proof statements")]
    assertions = [item for item in statements if item.get("kind") == "assert"]
    if len(assertions) != 3:
        raise ValueError("surface proof block lost its bare, expression-by or block-by assertions")
    bare, by_expr, by_block = assertions
    for node, spelling in (
            (bare, b"assert n == n;"),
            (by_expr, b"assert n == n by Reflexivity(n);"),
            (by_block, b"assert n == n by { assert n + 0 == n; }")):
        if set(node) != {"kind", "span", "value", "by"}:
            raise ValueError("surface assert node changed its required AST fields")
        _exact_span(source, node, spelling)
    if bare.get("by") is not None:
        raise ValueError("surface bare assert fabricated a justification")
    expr_justification = _object(by_expr.get("by"), "assert expression justification")
    if expr_justification.get("kind") != "call" or _texts(expr_justification.get("callee")) != ["Reflexivity"]:
        raise ValueError("surface assert expression justification lost its call role")
    _exact_span(source, expr_justification, b"Reflexivity(n)")
    block_justification = _object(by_block.get("by"), "assert block justification")
    inner_statements = _sequence(block_justification.get("statements"), "assert block justification statements")
    if block_justification.get("kind") != "block" or len(inner_statements) != 1:
        raise ValueError("surface assert block justification lost its block role")
    inner_assert = _object(inner_statements[0], "nested assert")
    if inner_assert.get("kind") != "assert" or inner_assert.get("by") is not None:
        raise ValueError("surface nested assert in by-block changed its role")


def _calculation_roles(source: bytes, result: dict[str, Json]) -> None:
    body = _object(_named(result.get("ast"), "lemma", "Bound").get("body"), "proof block")
    first, descending, grouped = _sequence(body.get("statements"), "calculations")
    calculation = _object(first, "calculation")
    _literal_span(source, calculation,
                  b"calc /* link */ { calc(n); == n; < n + 1 by Step(n); <= 9 by { assert n + 1 <= 9; } }",
                  kind="calc")
    _literal_span(source, _object(calculation.get("start"), "start"), b"calc(n)", kind="call")
    links = _sequence(calculation.get("steps"), "steps")
    for raw, (syntax, operator, rhs, reason) in zip(links, (
            (b"== n;", b"==", b"n", None),
            (b"< n + 1 by Step(n);", b"<", b"n + 1", b"Step(n)"),
            (b"<= 9 by { assert n + 1 <= 9; }", b"<=", b"9", b"{ assert n + 1 <= 9; }")), strict=True):
        step = _object(raw, "step")
        _literal_span(source, step, syntax, kind="calc_step")
        end = _literal_span(source, _object(step.get("operator"), "operator"), operator,
                            after=source.index(syntax), text=operator.decode())
        _exact_span(source, _object(step.get("value"), "operand"), rhs, after=end)
        if reason is None:
            if step["by"] is not None:
                raise ValueError("bare calculation step fabricated a justification")
        else:
            _exact_span(source, _object(step.get("by"), "justification"), reason)
    _literal_span(source, _object(descending, "descending chain"), b"calc { 9; >= n + 1; > n; }", kind="calc")
    initial = _object(grouped, "grouped comparison").get("start")
    _literal_span(source, _object(initial, "group"), b"(n < 9)", kind="group")


def _numeric_pattern_roles(source: bytes, result: dict[str, Json]) -> None:
    patterns = [node for node in nodes(result.get("ast")) if node.get("kind") == "nat_pattern"]
    for pattern, (digits, suffix) in zip(patterns, (("0", "u8"), ("0b01", "")), strict=True):
        _literal_span(source, pattern, (digits + suffix).encode(), value=digits, suffix=suffix)


def _handler_roles(result: dict[str, Json]) -> None:
    handlers = [node for node in nodes(result.get("ast"))
                if node.get("kind") == "handle" and node.get("shallow") is False]
    if len(handlers) != 1:
        raise ValueError("surface deep/shallow handler association differs")
    clauses = handlers[0].get("clauses")
    if not isinstance(clauses, list) or len(clauses) != 2:
        raise ValueError("surface handler clause roles differ")
    operation = _object(clauses[0], "operation clause")
    returned = _object(clauses[1], "handler return clause")
    if (operation.get("kind") != "operation_clause"
            or _texts(operation.get("name")) != ["Choose"]
            or _texts(operation.get("continuation")) != ["k"]):
        raise ValueError("surface operation/continuation roles differ")
    if (returned.get("kind") != "return_clause" or _texts(returned.get("name")) != ["score"]
            or _texts(returned.get("body")) != ["score"]):
        raise ValueError("surface handler return clause became a return statement")
    resumptions = [node for node in nodes(operation.get("body")) if node.get("kind") == "resume"]
    if len(resumptions) != 2 or any(_texts(resume) != ["k"] for resume in resumptions):
        raise ValueError("surface multi-shot resumption association differs")
    rehandled = [node for node in nodes(result.get("ast")) if node.get("kind") == "rehandle"]
    if len(rehandled) != 1:
        raise ValueError("surface rehandle lost its own expression role")


def _operator_value(source: bytes, value: Json, symbol: str) -> dict[str, Json]:
    operator = _object(value, "operator value")
    located = _object(operator.get("name"), "operator symbol")
    span = operator.get("span")
    if (operator.get("kind") != "operator" or located.get("text") != symbol
            or not isinstance(span, list) or len(span) != 2):
        raise ValueError("surface operator value lost its syntax or symbol role")
    start, end = span
    if (type(start) is not int or type(end) is not int
            or source[start:end] != f"({symbol})".encode()
            or located.get("span") != [start + 1, end - 1]):
        raise ValueError("surface operator value or symbol original-byte span differs")
    return operator


def _shared_primitive_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    product = _named(tree, "alias", "Product").get("type")
    generic = _named(tree, "alias", "Generic").get("type")
    argument = _object(_type_head(generic, "Box", 1)[0], "structural generic argument")
    local = _named(tree, "let", "local").get("type")
    callback = _object(_named(tree, "let", "callback").get("value"), "structural callback")
    parameters = _sequence(callback.get("parameters"), "structural callback parameters")
    if len(parameters) != 1:
        raise ValueError("surface shared callback lost its parameter")
    parameter = _object(parameters[0], "structural callback parameter")
    if (argument.get("kind") != "type_argument" or callback.get("kind") != "lambda"
            or parameter.get("kind") != "lambda_parameter"
            or _texts(parameter.get("name")) != ["input"]):
        raise ValueError("surface shared type syntax lost its generic or callback role")
    for value in (product, argument.get("type"), local, parameter.get("type")):
        annotation = _object(value, "shared product type")
        components = _sequence(annotation.get("types"), "shared product components")
        if annotation.get("kind") != "tuple_type" or len(components) != 2:
            raise ValueError("surface shared product type lost its arity or type role")
        unit, group = [_object(component, "shared product component") for component in components]
        if unit.get("kind") != "type" or group.get("kind") != "group_type":
            raise ValueError("surface unit/group type became a value or pattern")
        _type_head(group.get("type"), "Core.Value", 0)
        for node, spelling in ((annotation, b"(Unit, (Core.Value))"), (unit, b"Unit"),
                               (group, b"(Core.Value)")):
            span = _sequence(node.get("span"), "shared type byte span")
            if len(span) != 2 or type(span[0]) is not int or type(span[1]) is not int:
                raise ValueError("surface shared type has no original-byte span")
            if source[span[0]:span[1]] != spelling:
                raise ValueError("surface shared type byte span differs")
    empty = _object(_named(tree, "let", "empty").get("value"), "empty callback")
    if (empty.get("kind") != "lambda" or empty.get("parameters") != []
            or _object(empty.get("body"), "empty callback body").get("kind") != "unit"):
        raise ValueError("surface empty callback changed its parameter/body boundary")
    values = _object(_named(tree, "let", "values").get("value"), "literal tuple")
    literals = _sequence(values.get("values"), "literal tuple values")
    patterns = [node for node in nodes(tree)
                if node.get("kind") in {"nat_pattern", "string_pattern", "character_pattern", "bool_pattern"}]
    expected: tuple[tuple[str, Json, str | None, bytes], ...] = (
        ("nat", "0007", "", b"0007"), ("nat", "0xAf", "u8", b"0xAfu8"),
        ("string", '"café"', None, '"café"'.encode()),
        ("character", "'\\n'", None, b"'\\n'"),
        ("bool", True, None, b"true"), ("bool", False, None, b"false"),
    )
    if values.get("kind") != "tuple" or len(literals) != len(expected) or len(patterns) != len(expected):
        raise ValueError("surface shared literal syntax lost an expression or pattern")
    for expression, pattern, (kind, payload, suffix, spelling) in zip(literals, patterns, expected, strict=True):
        for value, role in ((expression, kind), (pattern, kind + "_pattern")):
            literal = _object(value, "shared literal")
            if (literal.get("kind") != role or literal.get("value") != payload
                    or literal.get("suffix") != suffix):
                raise ValueError("surface shared literal changed its role, payload or representation")
            span = _sequence(literal.get("span"), "shared literal byte span")
            if (len(span) != 2 or type(span[0]) is not int or type(span[1]) is not int
                    or source[span[0]:span[1]] != spelling):
                raise ValueError("surface shared literal original-byte span differs")
    outer = _object(_named(tree, "definition", "Nested").get("value"), "outer quantifier")
    inner = _object(outer.get("value"), "inner quantifier")
    for quantifier, role, binder in ((outer, "forall", "outer"), (inner, "exists", "inner")):
        parameters = _sequence(quantifier.get("parameters"), "quantifier parameters")
        if (quantifier.get("kind") != "quantifier" or quantifier.get("quantifier") != role
                or len(parameters) != 1 or _texts(_object(parameters[0], "quantifier parameter").get("name")) != [binder]):
            raise ValueError("surface shared quantifier changed its keyword or binder scope")
    equality = _object(inner.get("value"), "quantified equality")
    if (equality.get("kind") != "binary" or _texts(equality.get("operator")) != ["=="]
            or _texts(equality.get("left")) != ["outer"] or _texts(equality.get("right")) != ["inner"]):
        raise ValueError("surface nested quantifier body changed its operand roles")


def _shared_operator_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    returned = _object(_named(tree, "definition", "Addition").get("value"), "returned operator")
    _operator_value(source, returned, "+")
    function = _named(tree, "function", "Use")
    contract = _object(_sequence(function.get("contracts"), "operator contract")[0], "operator contract")
    law = _object(contract.get("value"), "operator law call")
    _operator_value(source, _sequence(law.get("arguments"), "operator law arguments")[0], "+")
    all_values = _object(_named(function, "let", "all").get("value"), "operator tuple")
    symbols = ("+", "-", "*", "/", "%", "<", "<=", ">", ">=", "==", "!=",
               "&&", "||", "&", "|", "^", "==>", "<==>", "!", "~")
    values = _sequence(all_values.get("values"), "operator tuple values")
    if all_values.get("kind") != "tuple" or len(values) != len(symbols):
        raise ValueError("surface operator tuple omitted or regrouped a symbolic operation")
    for value, symbol in zip(values, symbols, strict=True):
        _operator_value(source, value, symbol)
    direct = _object(_named(function, "let", "direct").get("value"), "direct operator call")
    if direct.get("kind") != "call" or _texts(direct.get("arguments")) != ["left", "right"]:
        raise ValueError("surface operator call displaced its arguments")
    _operator_value(source, direct.get("callee"), "+")
    projected = _object(_named(function, "let", "projected").get("value"), "projected operator call")
    member = _object(projected.get("callee"), "operator member")
    if member.get("kind") != "member" or _texts(member.get("name")) != ["Apply"]:
        raise ValueError("surface operator value cannot compose with ordinary member syntax")
    _operator_value(source, member.get("value"), "*")
    specialised = _object(_named(function, "let", "specialised").get("value"), "specialised operator call")
    application = _object(specialised.get("callee"), "specialised operator")
    if application.get("kind") != "generic_application":
        raise ValueError("surface operator generic application lost its postfix role")
    _operator_value(source, application.get("value"), "%")
    _type_head(_sequence(application.get("arguments"), "operator type arguments")[0], "Nat", 0)
    higher = _object(_named(function, "let", "higher").get("value"), "higher-order call")
    _operator_value(source, _sequence(higher.get("arguments"), "fold arguments")[0], "+")
    callback = _object(_named(function, "let", "callback").get("value"), "operator callback")
    callback_body = _object(callback.get("body"), "operator callback body")
    if callback.get("kind") != "lambda" or callback_body.get("kind") != "call":
        raise ValueError("surface operator callback lost its lambda/body boundary")
    _operator_value(source, callback_body.get("callee"), "-")
    for binding, grouped in (("directGeneric", False), ("groupedGeneric", True)):
        called = _object(_named(function, "let", binding).get("value"), "generic operator call")
        generic = _object(called.get("callee"), "generic operator application")
        argument = _object(_sequence(generic.get("arguments"), "generic operator arguments")[0], "generic operator argument")
        if called.get("kind") != "call" or generic.get("kind") != "generic_application":
            raise ValueError("surface generic operator argument changed its enclosing application")
        if grouped:
            if argument.get("kind") != "group":
                raise ValueError("surface explicitly grouped generic operator lost its group")
            start = source.index(b"Apply<((+))>") + len(b"Apply<")
            if argument.get("span") != [start, start + len(b"((+))")]:
                raise ValueError("surface grouped generic operator span differs from its application")
            argument = _object(argument.get("value"), "grouped operator")
        _operator_value(source, argument, "+")
    computed = _object(_named(tree, "alias", "Computed").get("type"), "operator computed type")
    family = _object(computed.get("value"), "operator type-family call")
    if computed.get("kind") != "computed_type" or family.get("kind") != "call":
        raise ValueError("surface operator value changed computed-type expression roles")
    _operator_value(source, _sequence(family.get("arguments"), "operator family arguments")[0], "+")
    domain = _named(tree, "domain", "Arithmetic")
    entries = {_object(value, "domain entry").get("role"): _object(value, "domain entry")
               for value in _sequence(domain.get("entries"), "domain entries")}
    for role, symbol in (("add", "+"), ("mul", "*"), ("admits", "<=")):
        _operator_value(source, entries[role].get("value"), symbol)


def _operator_expression_shape(value: Json) -> Json:
    expression = _object(value, "operator precedence expression")
    kind = expression.get("kind")
    if kind == "nat":
        return ["nat", expression.get("value"), expression.get("suffix")]
    if kind in {"binary", "pipe"}:
        symbol = "pipe" if kind == "pipe" else _object(expression.get("operator"), "precedence symbol").get("text")
        return [symbol, _operator_expression_shape(expression.get("left")),
                _operator_expression_shape(expression.get("right"))]
    if kind == "range":
        return ["range", _operator_expression_shape(expression.get("start")),
                _operator_expression_shape(expression.get("end"))]
    if kind == "unary":
        return ["unary", _object(expression.get("operator"), "prefix symbol").get("text"),
                _operator_expression_shape(expression.get("value"))]
    if kind == "group":
        return ["group", _operator_expression_shape(expression.get("value"))]
    raise ValueError(f"unexpected operator-precedence AST role: {kind}")


def _shared_precedence_roles(source: bytes, result: dict[str, Json]) -> None:
    def n(value: int) -> Json:
        return ["nat", str(value), ""]

    arithmetic: Json = ["+", n(10), ["*", n(11), n(12)]]
    bitwise: Json = ["|", n(7), ["^", n(8), ["&", n(9), arithmetic]]]
    pipeline: Json = ["pipe", ["range", n(6), bitwise], ["group", n(13)]]
    comparison: Json = ["==", n(5), pipeline]
    logical: Json = ["||", n(3), ["&&", n(4), comparison]]
    ladder: Json = ["==>", n(1), ["<==>", n(2), logical]]
    definition = _named(result.get("ast"), "definition", "Ladder")
    condition = _contract_roles(definition, ["requires"])[0]
    after = 0
    for owner in (condition, definition):
        expression = _object(owner.get("value"), "operator ladder")
        if _operator_expression_shape(expression) != ladder:
            raise ValueError("surface mixed operator precedence differs in contract or body")
        after = _exact_span(source, expression, _OPERATOR_LADDER.encode(), after=after)

    expected: dict[str, Json] = {
        "Additive": ["+", ["-", n(20), n(6)], n(2)],
        "Multiplicative": ["*", ["%", ["/", n(24), n(4)], n(3)], n(2)],
        "Prefixes": ["unary", "!", ["unary", "~", ["unary", "-", n(1)]]],
        "Grouping": ["+", ["group", ["unary", "-", n(1)]], ["group", ["+", n(2), n(3)]]],
    }
    for name, symbol in (("Disjunction", "||"), ("Conjunction", "&&"),
                         ("BitOr", "|"), ("BitXor", "^"), ("BitAnd", "&")):
        expected[name] = [symbol, [symbol, n(1), n(2)], n(3)]
    for name, symbol in (("Implication", "==>"), ("Equivalence", "<==>")):
        expected[name] = [symbol, n(1), [symbol, n(2), n(3)]]
    for name, shape in expected.items():
        actual = _named(result.get("ast"), "definition", name).get("value")
        if _operator_expression_shape(actual) != shape:
            raise ValueError(f"surface operator precedence/associativity differs for {name}")


def _recursive_pattern_shape(value: Json) -> Json:
    pattern = _object(value, "recursive pattern")
    kind = pattern.get("kind")
    if kind == "binding_pattern":
        return ["bind", *_texts(pattern.get("name"))]
    if kind == "constructor_pattern":
        return ["constructor", *_texts(pattern.get("name")),
                [_recursive_pattern_shape(child) for child in _sequence(pattern.get("arguments"), "constructor arguments")]]
    if kind == "labeled_pattern":
        return ["labeled", *_texts(pattern.get("label")),
                _recursive_pattern_shape(pattern.get("pattern"))]
    if kind == "group_pattern":
        return ["group", _recursive_pattern_shape(pattern.get("pattern"))]
    if kind == "tuple_pattern":
        return ["tuple", [_recursive_pattern_shape(child) for child in _sequence(pattern.get("patterns"), "product patterns")]]
    if kind in {"unit_pattern", "wildcard_pattern"}:
        return kind
    raise ValueError(f"unexpected recursive pattern role: {kind}")


def _recursive_local_roles(source: bytes, result: dict[str, Json]) -> None:
    function = _named(result.get("ast"), "function", "Eliminate")
    statements = _sequence(_object(function.get("body"), "elimination block").get("statements"), "elimination statements")
    expected: list[tuple[str, bytes, Json]] = [
        ("let_pattern", b"Some(value)", ["constructor", "Some", [["bind", "value"]]]),
        ("var_pattern", b"Ready((owner, receipt))", ["constructor", "Ready", [["tuple", [["bind", "owner"], ["bind", "receipt"]]]]]),
        ("let_pattern", b"Result.Empty", ["constructor", "Result.Empty", []]),
        ("let_pattern", b"(Some((nested)))", ["group", ["constructor", "Some", [["group", ["bind", "nested"]]]]]),
        ("let_pattern", b"Outer(Inner(deep), (item, ()))", ["constructor", "Outer", [
            ["constructor", "Inner", [["bind", "deep"]]], ["tuple", [["bind", "item"], "unit_pattern"]]]]),
        ("let_pattern", b"((grouped))", ["group", ["group", ["bind", "grouped"]]]),
    ]
    for statement, (kind, spelling, shape) in zip(statements[:6], expected, strict=True):
        local = _object(statement, "local pattern binding")
        pattern = _object(local.get("pattern"), "local elimination pattern")
        if local.get("kind") != kind or _recursive_pattern_shape(pattern) != shape:
            raise ValueError("surface local constructor/group/product elimination roles differ")
        _exact_span(source, pattern, spelling)
        if "grade" in local or "name" in local:
            raise ValueError("surface pattern elimination fabricated a name or component allowance")
    for node in nodes(function):
        if node.get("kind") in {"binding_pattern", "constructor_pattern", "group_pattern", "tuple_pattern", "unit_pattern"}:
            span = node.get("span")
            if not isinstance(span, list) or len(span) != 2:
                raise ValueError("surface recursive pattern lacks its own byte span")
            start, end = span
            if type(start) is not int or type(end) is not int:
                raise ValueError("surface recursive pattern span is not an offset pair")
            if node.get("kind") == "binding_pattern":
                name = _object(node.get("name"), "nested pattern binder")
                text = name.get("text")
                if not isinstance(text, str) or source[start:end] != text.encode():
                    raise ValueError("surface nested binding span differs from original bytes")
                if name.get("span") != [start, end]:
                    raise ValueError("surface nested binding name span differs from its binder")
    inferred = _named(function, "let", "inferred")
    mutable = _named(function, "var", "mutable")
    if (inferred.get("type") is not None or inferred.get("grade") is not None
            or "pattern" in inferred or _texts(inferred.get("value")) != ["optional"]
            or _texts(mutable.get("grade")) != ["q"] or "pattern" in mutable):
        raise ValueError("surface bare local names changed into constructor patterns")
    for binding, outer in (("sharedLoan", "in"), ("exclusiveLoan", "ref")):
        group = _object(_named(function, "let", binding).get("value"), "grouped loan computation")
        first = _object(group.get("value"), "outer loan computation")
        second = _object(first.get("value"), "inner loan computation")
        if (group.get("kind") != "group" or first.get("kind") != "unary" or second.get("kind") != "unary"
                or _texts(first.get("operator")) != [outer] or _texts(second.get("operator")) != ["ref"]
                or _texts(second.get("value")) != ["value"]):
            raise ValueError("surface grouped loan computations became type annotations")
        _exact_span(source, group, f"({outer} ref value)".encode())
    for kind, binding in (("let", "annotated"), ("let", "bareAnnotated"),
                          ("var", "mutableAnnotated")):
        local = _named(function, kind, binding)
        _type_head(_type_head(local.get("type"), "Core.Box", 1)[0], "Nat", 0)
        if "pattern" in local or _texts(local.get("value")) != ["source"]:
            raise ValueError("surface qualified typed local changed into constructor elimination")
    loan_annotation = _object(_named(function, "let", "loanAnnotated").get("type"), "qualified loan local")
    if loan_annotation.get("modifier") != "ref" or _texts(loan_annotation.get("lifetime")) != ["'source"]:
        raise ValueError("surface qualified local annotation lost its loan lifetime")
    _type_head(_type_head(loan_annotation.get("type"), "Core.Box", 1)[0], "Nat", 0)
    qualified = [node for node in nodes(function) if node.get("kind") == "constructor_pattern"
                 and _texts(node.get("name")) == ["Core.Result.Ready"]]
    if len(qualified) != 1 or _recursive_pattern_shape(qualified[0]) != ["constructor", "Core.Result.Ready", [["bind", "qualified"]]]:
        raise ValueError("surface qualified constructor elimination became a local type annotation")
    _exact_span(source, qualified[0], b"Core.Result.Ready(qualified)")
    cases = [node for node in nodes(function) if node.get("kind") == "case"]
    tests = [node for node in nodes(function) if node.get("kind") == "is"]
    if len(cases) != 1 or len(tests) != 1:
        raise ValueError("surface grouped pattern lost its match/test owner")
    for owner, binder in ((cases[0], "matched"), (tests[0], "testedValue")):
        expected_pattern: Json = ["group", ["constructor", "Some", [["group", ["bind", binder]]]]]
        if _recursive_pattern_shape(owner.get("pattern")) != expected_pattern:
            raise ValueError("surface match/test grouping differs from local pattern grouping")
    invalid = _named(result.get("ast"), "function", "InvalidMeaning")
    if len([node for node in nodes(invalid) if node.get("kind") in {"let_pattern", "var_pattern"}]) != 3:
        raise ValueError("surface resource or constructor mistakes were resolved during parsing")


def _literal_and_comment_boundaries(parse: Callable[[bytes], dict[str, Json]]) -> None:
    # Delimiter-looking bytes inside comments and strings are never nesting.
    source = (b"// " + b"{" * 300 + b"\r\n/* " + b"[" * 300
              + ' caf\u00e9 */\r\nmodule M; public Nat F() { let s = "'.encode()
              + b"(" * 300 + ' caf\u00e9"; return 0001usize; }'.encode())
    result = parse(source)
    literals = [node for node in nodes(result.get("ast")) if node.get("kind") == "nat"]
    if len(literals) != 1 or literals[0].get("value") != "0001" or literals[0].get("suffix") != "usize":
        raise ValueError("surface decimal spelling/representation oracle differs")
    start = source.index(b"0001usize")
    if literals[0].get("span") != [start, start + len(b"0001usize")]:
        raise ValueError("surface UTF-8 original-byte literal span differs")


def _precedence_and_spans(parse: Callable[[bytes], dict[str, Json]]) -> None:
    source = b"module M; public Nat F() { return 1 + 2 * 3; }"
    result = parse(source)
    tree = _object(result.get("ast"), "root")
    if tree.get("kind") != "surface_file" or tree.get("span") != [0, 46]:
        raise ValueError("surface root kind/span oracle differs")
    name = _object(tree.get("name"), "module name")
    if name != {"text": "M", "span": [7, 8]}:
        raise ValueError("surface module-name oracle differs")
    declarations = tree.get("declarations")
    if not isinstance(declarations, list) or len(declarations) != 1:
        raise ValueError("surface declaration count differs")
    function = _object(declarations[0], "function")
    if function.get("kind") != "function" or function.get("span") != [10, 46]:
        raise ValueError("surface function kind/span oracle differs")
    if function.get("modifiers") != ["public"] or function.get("parameters") != []:
        raise ValueError("surface function modifier/parameter oracle differs")
    if function.get("name") != {"text": "F", "span": [21, 22]}:
        raise ValueError("surface function-name oracle differs")
    body = _object(function.get("body"), "body")
    if body.get("kind") != "block" or body.get("span") != [25, 46]:
        raise ValueError("surface block oracle differs")
    statements = body.get("statements")
    if not isinstance(statements, list) or len(statements) != 1:
        raise ValueError("surface statement oracle differs")
    terminal = _object(statements[0], "return")
    if terminal.get("kind") != "return" or terminal.get("span") != [27, 44]:
        raise ValueError("surface return oracle differs")
    expression = _object(terminal.get("value"), "return value")
    expected: Json = ["+", ["nat", "1", ""],
                      ["*", ["nat", "2", ""], ["nat", "3", ""]]]
    if _operator_expression_shape(expression) != expected or expression.get("span") != [34, 43]:
        raise ValueError("surface precedence/operand oracle differs")
    operator = _object(expression.get("operator"), "addition")
    if operator != {"text": "+", "span": [36, 37]}:
        raise ValueError("surface operator byte-span oracle differs")
    trailing = parse(source + b"\r\n// caf\xc3\xa9")
    if trailing.get("ast") != tree or trailing.get("source_sha256") == result.get("source_sha256"):
        raise ValueError("surface trailing trivia/source binding differs")


def _numeric_separator_roles(source: bytes, result: dict[str, Json]) -> None:
    def span_start(node: dict[str, Json]) -> int:
        span = node.get("span")
        if not isinstance(span, list) or len(span) != 2:
            raise ValueError("numeric separator literal has no original-byte span")
        first, last = span
        if type(first) is not int or type(last) is not int:
            raise ValueError("numeric separator span endpoints must be integers")
        return first

    literals = sorted((node for node in nodes(result.get("ast"))
                       if node.get("kind") in {"nat", "nat_pattern"}),
                      key=span_start)
    expected = (("1_024", "usize"), ("1_000", ""), ("1_024", ""),
                ("0b1010_0011", "byte"), ("0xA_3", "u8"), ("0xFF_FF", "u16"), ("1_0", ""))
    cursor = 0
    for literal, (digits, suffix) in zip(literals, expected, strict=True):
        cursor = _literal_span(source, literal, (digits + suffix).encode(), after=cursor, value=digits, suffix=suffix)


def _numeric_separator_limits(parse: Callable[[bytes], dict[str, Json]]) -> None:
    prefix = b"module M; public Nat F() => "
    for base, digit in ((b"", b"9"), (b"0x", b"f"), (b"0b", b"1")):
        parse(prefix + base + b"_".join([digit] * 256) + b";")
        try:
            parse(prefix + base + b"_".join([digit] * 257) + b";")
        except HoldFastError as error:
            if error.kind != "limit":
                raise ValueError("separated literal has the wrong digit-bound refusal") from error
        else:
            raise ValueError("separated literal bypassed its actual-digit bound")
    for spelling in (b"1_", b"1__0", b"1_usize", b"0x_FF", b"0xFF_u64",
                     b"0xF__F", b"0b_10", b"0b10_", b"0b1__0", b"0b1_2"):
        try:
            parse(prefix + spelling + b";")
        except HoldFastError as error:
            if error.kind != "syntax":
                raise ValueError("malformed separator has the wrong syntax refusal") from error
        else:
            raise ValueError(f"malformed numeric separator parsed: {spelling!r}")


def _familiar_call_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")

    def local(name: str) -> dict[str, Json]:
        return _object(_named(tree, "let", name).get("value"), "familiar local value")

    one = local("genericSingle")
    arguments = _sequence(one.get("arguments"), "outer generic-call arguments")
    if len(arguments) != 1:
        raise ValueError("ordinary generic call became comma-separated comparison arguments")
    inner = _object(arguments[0], "inner call")
    generic = _object(inner.get("callee"), "ordinary generic application")
    if inner.get("kind") != "call" or generic.get("kind") != "generic_application":
        raise ValueError("ordinary generic call lost its application and call roles")
    if [_texts(argument.get("name")) for argument in
            (_object(value, "generic type") for value in _sequence(generic.get("arguments"), "type arguments"))] != [["A"], ["B"]]:
        raise ValueError("ordinary generic call changed its type arguments")
    comparisons = _sequence(local("comparisons").get("arguments"), "comparison arguments")
    operators = [_texts(_object(value, "comparison").get("operator"))
                 for value in comparisons]
    if operators != [["<"], [">"]]:
        raise ValueError("unsuccessful generic probe changed ordinary comparisons")
    if (local("ambiguous").get("kind") != "call" or local("groupedComparison").get("kind") != "binary"
            or local("computedCall").get("kind") != "call"):
        raise ValueError("generic classification depends on whitespace, resolution or callee spelling")
    for name, kind, field, spelling in (
        ("staticMember", "member", "value", b"Foo<List<T>>"),
        ("indexed", "index", "value", b"Values<Nat>"),
        ("propagated", "propagate", "value", b"None<Nat>"),
        ("patternTest", "is", "value", b"None<bool>"),
        ("lower", "binary", "left", b"Limit<Nat>"),
        ("atLeast", "binary", "left", b"Limit<bool>"),
    ):
        enclosing = local(name)
        application = _object(enclosing.get(field), "bare generic application")
        if enclosing.get("kind") != kind or application.get("kind") != "generic_application":
            raise ValueError(f"generic application lost its {kind} context")
        _exact_span(source, application, spelling)
    if local("standaloneValue").get("kind") != "generic_application":
        raise ValueError("semicolon did not disambiguate the generic value")
    for name, kinds in (("angleValue", ["generic_application", "name"]),
                        ("negative", ["binary", "binary"]), ("hole", ["binary", "binary"]),
                        ("bitwise", ["binary"]), ("groupedBorrow", ["group", "binary"])):
        args = _sequence(local(name).get("arguments"), "outer call arguments")
        values = [_object(arg, "outer argument value") for arg in args]
        if [value.get("kind") for value in values] != kinds:
            raise ValueError(f"generic follower changed the argument grouping for {name}")
        if name == "bitwise" and (_texts(values[0].get("operator")) != ["&"]
                or _object(values[0].get("left"), "bitwise left operand").get("kind") != "generic_application"):
            raise ValueError("ampersand did not select the generic application")
    greater = local("greater")
    group = _object(greater.get("left"), "grouped generic application")
    if (_texts(greater.get("operator")) != [">"] or group.get("kind") != "group"
            or _object(group.get("value"), "grouped value").get("kind") != "generic_application"):
        raise ValueError("parentheses did not resolve the generic application before greater-than")
    holes = _sequence(local("format").get("holes"), "interpolation holes")
    if [_object(hole, "interpolation hole").get("kind") for hole in holes] != ["generic_application"] * 2:
        raise ValueError("interpolation colon or brace did not disambiguate the generic application")
    application = _object(local("ambiguous").get("callee"), "source-bound application")
    if application.get("kind") != "generic_application":
        raise ValueError("generic call lost its source-bound callee")
    _exact_span(source, application, b"f /* comment */ < n >")
    match = next(node for node in nodes(tree) if node.get("kind") == "match_expression")
    cases = _sequence(match.get("cases"), "familiar expression arms")
    if len(cases) != 2 or any(_object(value, "expression arm").get("kind") != "expression_case" for value in cases):
        raise ValueError("comma expression match changed arm roles")
    nested = _object(local("nestedValue").get("callee"), "nested generic value application")
    grouped = _object(_sequence(nested.get("arguments"), "nested generic value arguments")[0], "grouped generic value")
    called = _object(grouped.get("value"), "nested ordinary call")
    if (grouped.get("kind") != "group" or called.get("kind") != "call"
            or _object(called.get("callee"), "nested call callee").get("kind") != "generic_application"):
        raise ValueError("nested ordinary generic call became type syntax or comparisons")
    for annotation in (_named(tree, "let", "annotated").get("type"),
                       _sequence(local("callback").get("parameters"), "typed callback parameters")[0]):
        if not any(node.get("kind") == "computed_type" for node in nodes(annotation)):
            raise ValueError("annotation lookahead lost the computed type's ordinary generic call")


def _collection_iteration_roles(source: bytes, result: dict[str, Json]) -> None:
    visit = _named(result.get("ast"), "function", "Visit")
    source_constraint, target_constraint, *contracts = _contract_roles(
        visit, ["type_constraint", "type_constraint", "requires", "requires", "ensures"],
    )
    _type_constraint(source, source_constraint, "Source", [("ISequenceModel", ["byte"])],
                     b"where Source : ISequenceModel<byte>")
    _type_constraint(source, target_constraint, "Target", [("IBoundedIterable", ["byte"])],
                     b"where Target : IBoundedIterable<byte>")
    all_call = _object(contracts[0].get("value"), "sequence All contract")
    all_member = _object(all_call.get("callee"), "sequence All member")
    all_lambda = _object(_sequence(all_call.get("arguments"), "sequence All arguments")[0], "sequence All predicate")
    if (all_call.get("kind") != "call" or all_member.get("kind") != "member"
            or _texts(all_member.get("name")) != ["All"] or all_lambda.get("kind") != "lambda"):
        raise ValueError("sequence .Model.All contract lost its member call or lambda predicate role")
    members = {text for clause in contracts for node in nodes(clause)
               if node.get("kind") == "member" for text in _texts(node.get("name"))}
    if not {"Model", "All", "Any", "Contains", "Take", "Skip", "Slice", "Count"} <= members:
        raise ValueError("sequence .Model contract vocabulary lost a predicate or slice projection")
    loops = [node for node in nodes(result.get("ast")) if node.get("kind") in {"foreach", "foreach_collection"}]
    expected = {
        "copied": ("value", False), "typed": ("value", True), "borrowed": ("in", False),
        "shared": ("in", True), "selected": ("ref", False), "exclusive": ("ref", True),
        "inner": ("value", False), "explicitRange": ("value", True), "loanRange": ("ref", False),
        "invalidCopy": ("value", False), "invalidLoan": ("ref", False),
    }
    if len(loops) != len(expected) + 2:
        raise ValueError("collection iteration lost a nested loop or a syntax-valid invalid neighbor")
    for loop in loops:
        name = _texts(loop.get("name"))
        if len(name) != 1:
            raise ValueError("collection loop lost its located immutable binder")
        binder = name[0]
        if binder in {"index", "grouped"}:
            if loop.get("kind") != "foreach" or set(loop) != {"kind", "span", "name", "range", "contracts", "body"}:
                raise ValueError("unannotated range/grouped range changed its existing AST fields")
            continue
        mode, typed = expected[binder]
        if (loop.get("kind") != "foreach_collection" or loop.get("mode") != mode
                or (loop.get("type") is not None) != typed
                or set(loop) != {"kind", "span", "name", "type", "mode", "collection", "contracts", "body"}):
            raise ValueError("collection iteration changed element mode, type or AST ownership")
        located = _object(loop.get("name"), "collection binder")
        start, end = _sequence(located.get("span"), "collection binder span")
        if type(start) is not int or type(end) is not int or source[start:end] != binder.encode():
            raise ValueError("collection binder has no exact original-byte source span")
        if binder == "exclusive" and len(_sequence(loop.get("contracts"), "exclusive loop contracts")) != 2:
            raise ValueError("collection contracts became body statements or type annotations")


def _raw_string_and_format_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    single = _object(_named(tree, "constant", "SingleRaw").get("value"), "single-line raw string")
    multi = _object(_named(tree, "constant", "MultiRaw").get("value"), "multi-line raw string")
    single_spelling = b'"""exact "quoted" \\raw caf\xc3\xa9"""'
    multi_spelling = b'"""\n    VERSION 1\n    MODE "STRICT" \\raw\n    """'
    for node, spelling in ((single, single_spelling), (multi, multi_spelling)):
        _literal_span(source, node, spelling, kind="string", value=spelling.decode("utf-8"))
    pattern = next(node for node in nodes(tree) if node.get("kind") == "string_pattern")
    pattern_spelling = b'""""matched """ \\raw""""'
    _literal_span(source, pattern, pattern_spelling, value=pattern_spelling.decode("utf-8"))
    header = _named(tree, "function", "WriteHeader")
    clauses = [_object(value, "formatting contract")
               for value in _sequence(header.get("contracts"), "formatting contracts")]
    if [clause.get("kind") for clause in clauses] != ["effects"]:
        raise ValueError("checked formatting effects role differs")
    interpolated = [node for node in nodes(header) if node.get("kind") == "interpolated_string"]
    expected = (
        b'$"packet[{id}]={{tag:{tag:x2}}}"',
        b'$"id={Identity<usize>(id)}"',
        b'$"allocated {id}"',
        b'$"len={builder.Length}"',
    )
    for node, spelling in zip(interpolated, expected, strict=True):
        if set(node) != {"kind", "span", "value", "holes"}:
            raise ValueError("interpolated format template changed its AST fields")
        _literal_span(source, node, spelling, value=spelling.decode("utf-8"))
    for binding_name, target_name in (("first", "builder"), ("second", "scratch")):
        propagated = _object(_named(header, "let", binding_name).get("value"), "propagated .Write")
        call = _object(propagated.get("value"), ".Write call")
        arguments = _sequence(call.get("arguments"), ".Write arguments")
        if (propagated.get("kind") != "propagate" or call.get("kind") != "call"
                or _texts(call.get("callee")) != [target_name, "Write"] or len(arguments) != 1):
            raise ValueError(".Write call lost its propagation or receiver/template arity")
        template = _object(arguments[0], ".Write template")
        if template.get("kind") != "interpolated_string":
            raise ValueError(".Write lost its interpolated template role")


def _generic_probe_limits(parse: Callable[[bytes], dict[str, Json]]) -> None:
    # A depth-n nested call inspects (7*n*n-n)/2 tokens: each enclosing
    # prefix adds seven tokens. Distinct source positions have distinct probes.
    nested = b"F<T>()"
    for _ in range(79):
        nested = b"F<(" + nested + b")>()"
    # F<A<B>>() adds a three-token failed nested probe (nine total). Outer comparisons probe five across comments.
    base = (nested + b";") * 8 + b"F<A<B>>();Outer(F /* comment */ <\n T, A > value);"
    base_count = 8 * (7 * 80 * 80 - 80) // 2 + 9 + 5
    for count in (199_999, 200_000, 200_001):
        remainder = count - base_count
        pairs = remainder % 3
        singles = (remainder - 13 * pairs) // 3
        source = b"module M; Unit Main() {" + base + b"F<(F<T>())>();" * pairs + b"F<T>();" * singles + b"}"
        if len(source) > MAX_SOURCE_BYTES:
            raise ValueError("generic probe boundary fixture exceeds the independent source limit")
        try:
            parse(source)
        except HoldFastError as error:
            if count <= 200_000 or error.kind != "limit" or "200000 inspected tokens" not in error.message:
                raise ValueError("generic probe inspection boundary has the wrong refusal") from error
        else:
            if count > 200_000:
                raise ValueError("generic probe inspection exhaustion reinterpreted source or published syntax")


def _ergonomic_expression_and_property_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    counter = _named(tree, "record", "Counter")
    remaining = _named(counter, "property", "Remaining")
    model = _named(counter, "property", "Model")
    for prop, modifiers, contracts, spelling in (
        (remaining, ["public"], [], b"public usize Remaining => this.Limit - this.Count;"),
        (
            model,
            ["public"],
            ["requires", "ensures"],
            b"public ghost Seq<T> Model\n        requires Valid(this)\n"
            b"        ensures result.Count == Nat(this.Count)\n        => this.Storage.Model;",
        ),
    ):
        if (set(prop) != {"kind", "span", "name", "type", "contracts", "value", "modifiers"}
                or prop.get("modifiers") != modifiers):
            raise ValueError("surface expression property changed its AST fields or modifiers")
        _exact_span(source, prop, spelling)
        _contract_roles(prop, contracts)
    if _object(model.get("type"), "ghost property type").get("modifier") != "ghost":
        raise ValueError("surface ghost property lost its erased type modifier")
    clamp = _named(tree, "function", "Clamp")
    clamp_contract = _object(_contract_roles(clamp, ["requires"])[0].get("value"), "grouped if contract")
    if (clamp_contract.get("kind") != "group"
            or _object(clamp_contract.get("value"), "contract if_expression").get("kind") != "if_expression"):
        raise ValueError("surface grouped conditional contract lost its if_expression role")
    clamp_body = _object(_object(clamp.get("body"), "clamp expression body").get("value"), "outer if_expression")
    inner_if = _object(clamp_body.get("then"), "nested if_expression")
    for node, spelling in (
        (clamp_body, b"if (bounded) if (value < limit) value + 1 else limit else value"),
        (inner_if, b"if (value < limit) value + 1 else limit"),
    ):
        if set(node) != {"kind", "span", "condition", "then", "else"} or node.get("kind") != "if_expression":
            raise ValueError("surface if_expression changed its required AST fields")
        _exact_span(source, node, spelling)
    advance = _named(tree, "function", "Advance")
    transferred = _object(_named(advance, "let", "transferred").get("value"), "transferred with_expression")
    base = _object(transferred.get("value"), "move base of with_expression")
    updates = [_object(item, "field update") for item in _sequence(transferred.get("updates"), "field updates")]
    if (set(transferred) != {"kind", "span", "value", "updates"}
            or transferred.get("kind") != "with_expression"
            or base.get("kind") != "unary" or _texts(base.get("operator")) != ["move"]
            or _texts(base.get("value")) != ["counter"] or len(updates) != 2):
        raise ValueError("surface with_expression lost its move base or field updates")
    _exact_span(source, transferred, b"move counter with { Count = 1usize, Storage = move replacement, }")
    for update, field_name, spelling in zip(
        updates,
        ("Count", "Storage"),
        (b"Count = 1usize", b"Storage = move replacement"),
        strict=True,
    ):
        if (set(update) != {"kind", "span", "name", "value"}
                or update.get("kind") != "field_update" or _texts(update.get("name")) != [field_name]):
            raise ValueError("surface field_update changed its name/value AST role")
        _exact_span(source, update, spelling)
    chained = _object(_named(advance, "let", "chained").get("value"), "chained with_expression")
    chained_inner = _object(chained.get("value"), "inner with_expression")
    if chained.get("kind") != "with_expression" or chained_inner.get("kind") != "with_expression":
        raise ValueError("surface chained with_expression lost left-associative postfix grouping")
    extract = _named(tree, "function", "Extract")
    statements = [_object(item, "extract statement")
                  for item in _sequence(_object(extract.get("body"), "extract body").get("statements"), "extract statements")]
    let_else, var_else = statements[0], statements[1]
    for guard, kind, expected_pattern, spelling in (
        (
            let_else,
            "let_else",
            ["constructor", "Some", [["constructor", "Accepted", [
                ["labeled", "packet", ["bind", "p"]],
                ["labeled", "receipt", ["bind", "r"]],
            ]]]],
            b"let Some(Accepted(packet: p, receipt: r,)) = candidate else\n    {\n        return fallback;\n    }",
        ),
        (
            var_else,
            "var_else",
            ["constructor", "Accepted", [
                ["labeled", "packet", ["bind", "mutablePacket"]],
                ["bind", "beta"],
            ]],
            b"var Accepted(packet: mutablePacket, beta) = Wrap(p, r) else\n    {\n"
            b"        return if (candidate is Some(Cancelled(packet: c))) c.Length else fallback;\n    }",
        ),
    ):
        if (set(guard) != {"kind", "span", "pattern", "value", "else"}
                or guard.get("kind") != kind
                or _object(guard.get("else"), "guard else block").get("kind") != "block"
                or _recursive_pattern_shape(guard.get("pattern")) != expected_pattern):
            raise ValueError("surface let_else/var_else guard changed its pattern or else block role")
        _exact_span(source, guard, spelling)
    labeled_patterns = [node for node in nodes(extract) if node.get("kind") == "labeled_pattern"]
    expected_labels = (
        ("packet", b"packet: p"),
        ("receipt", b"receipt: r"),
        ("packet", b"packet: mutablePacket"),
        ("packet", b"packet: c"),
        ("packet", b"packet: item"),
        ("receipt", b"receipt: token"),
        ("packet", b"packet: observed"),
        ("receipt", b"receipt: _"),
    )
    if len(labeled_patterns) != len(expected_labels):
        raise ValueError("surface labeled_pattern count differs across guards, matches and pattern tests")
    for node, (label, spelling) in zip(labeled_patterns, expected_labels, strict=True):
        if (set(node) != {"kind", "span", "label", "pattern"}
                or _texts(node.get("label")) != [label]):
            raise ValueError("surface labeled_pattern changed its label or pattern fields")
        _exact_span(source, node, spelling)


def _graded_borrow_and_gat_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    iface = _named(tree, "interface", "LendingIterator")
    item_decl = _named(iface, "associated_type", "Item")
    if item_decl.get("definition") is not None or len(_sequence(item_decl.get("generics"), "GAT generics")) != 1:
        raise ValueError("interface GAT associated_type lost its region generic or acquired a definition")
    _exact_span(source, item_decl, b"type Item<region 'next>;")
    plain_decl = _named(iface, "associated_type", "Plain")
    if plain_decl.get("generics") != [] or plain_decl.get("definition") is not None:
        raise ValueError("plain interface associated_type fabricated generics or definition")
    impl_node = next(node for node in nodes(tree) if node.get("kind") == "impl")
    impl_item = _named(impl_node, "associated_type", "Item")
    impl_def = _object(impl_item.get("definition"), "impl GAT definition")
    if impl_def.get("kind") != "modified_type" or impl_def.get("modifier") != "ref":
        raise ValueError("impl GAT associated_type lost its ref definition")
    _exact_span(source, impl_item, b"type Item<region 'next> = ref<'next> byte;")
    impl_shared = _named(impl_node, "associated_type", "SharedItem")
    shared_def = _object(impl_shared.get("definition"), "impl shared ref GAT definition")
    if shared_def.get("kind") != "modified_type" or shared_def.get("modifier") != "shared_ref":
        raise ValueError("impl GAT associated_type lost its shared_ref definition")
    _exact_span(source, impl_shared, b"type SharedItem<region 'next> = shared ref<'next> T;")
    shared_start = source.index(b"type SharedItem<region 'next> = ") + len(b"type SharedItem<region 'next> = ")
    if shared_def.get("span") != [shared_start, shared_start + len(b"shared ref<'next> T")]:
        raise ValueError("surface original-byte span differs for b\"shared ref<'next> T\"")
    mut_cb = _object(_named(tree, "alias", "MutCb").get("type"), "FnMut alias")
    once_cb = _object(_named(tree, "alias", "OnceCb").get("type"), "FnOnce alias")
    if mut_cb.get("mode") != "FnMut" or once_cb.get("mode") != "FnOnce":
        raise ValueError("FnMut or FnOnce alias lost its callable mode")
    if len(_sequence(mut_cb.get("generics"), "FnMut generics")) != 1 or len(_sequence(once_cb.get("generics"), "FnOnce generics")) != 1:
        raise ValueError("FnMut or FnOnce alias lost its region telescope")
    fn = _named(tree, "function", "BorrowAndMatch")
    plain_param = _named(fn, "parameter", "plainLoan")
    plain_ty = _object(plain_param.get("type"), "unlifetimed shared ref type")
    if plain_ty.get("modifier") != "shared_ref" or plain_ty.get("lifetime") is not None:
        raise ValueError("shared ref without lifetime lost its modifier or fabricated a lifetime")
    typed_shared = _named(fn, "let", "typedShared")
    typed_ty = _object(typed_shared.get("type"), "typed shared ref local")
    if typed_ty.get("modifier") != "shared_ref" or _texts(typed_ty.get("lifetime")) != ["'a"]:
        raise ValueError("typed shared ref local lost its lifetime")
    typed_val = _object(typed_shared.get("value"), "shared ref index value")
    if typed_val.get("kind") != "unary" or _texts(typed_val.get("operator")) != ["shared_ref"]:
        raise ValueError("shared ref borrow initializer lost its unary shared_ref operator")
    if _object(typed_val.get("value"), "shared ref index target").get("kind") != "index":
        raise ValueError("shared ref v[i] lost index precedence")
    shared_id = _named(fn, "let", "shared")
    if _texts(shared_id.get("name")) != ["shared"] or "type" not in shared_id:
        raise ValueError("shared identifier local lost its name")
    loops = [node for node in nodes(fn) if node.get("kind") in {"foreach", "foreach_collection"}]
    if len(loops) != 2:
        raise ValueError("graded foreach fixture lost a loop")
    coll_loop = next(node for node in loops if node.get("kind") == "foreach_collection")
    range_loop = next(node for node in loops if node.get("kind") == "foreach")
    if _texts(coll_loop.get("grade")) != ["q"] or _texts(range_loop.get("grade")) != ["s", "r"]:
        raise ValueError("graded foreach lost its grade expression")
    motive = next(node for node in nodes(fn) if node.get("kind") == "match_motive")
    if _texts(motive.get("name")) != ["whole"] or _texts(motive.get("grade")) != ["k"]:
        raise ValueError("graded match_motive lost its binder or grade")
    _exact_span(source, motive, b"as whole @ k : byte")
    graded_binders = {
        _texts(node.get("name"))[0]: node
        for node in nodes(fn)
        if node.get("kind") == "binding_pattern" and "grade" in node
    }
    if set(graded_binders) != {"inner", "left", "right", "first", "second", "bound", "tested"}:
        raise ValueError("graded binding_pattern set differs")
    _exact_span(source, graded_binders["inner"], b"inner @ q")
    _exact_span(source, graded_binders["bound"], b"bound @ _")
    is_node = next(node for node in nodes(fn) if node.get("kind") == "is")
    _exact_span(source, is_node, b"boxed is Box(tested @ q)")


def _zena_syntax_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    port = _named(tree, "distinct", "Port")
    _exact_span(source, port, b"public distinct Port = u16;")
    _type_head(port.get("type"), "u16", 0)
    if port.get("declarations") != []:
        raise ValueError("semicolon distinct wrapper fabricated declarations")
    tagged = _named(tree, "distinct", "Tagged")
    if len(_sequence(tagged.get("generics"), "distinct generics")) != 1:
        raise ValueError("generic distinct wrapper lost its type parameter")
    if len(_sequence(tagged.get("contracts"), "distinct invariants")) != 1:
        raise ValueError("distinct wrapper lost its invariant contract")
    if len(_sequence(tagged.get("declarations"), "distinct members")) != 1:
        raise ValueError("distinct wrapper lost its member property")
    fn = _named(tree, "function", "UseZena")
    compared = _object(_named(fn, "let", "compared").get("value"), "pipeline comparison")
    if compared.get("kind") != "binary" or _texts(compared.get("operator")) != ["=="]:
        raise ValueError("pipeline operator bound weaker than comparison '=='")
    left_pipe = _object(compared.get("left"), "left pipeline")
    if left_pipe.get("kind") != "pipe" or _object(left_pipe.get("left"), "inner pipeline").get("kind") != "pipe":
        raise ValueError("pipeline operator was not left-associative")
    usings = [node for node in nodes(fn) if node.get("kind") == "using"]
    if len(usings) != 2 or any("body" in node for node in usings):
        raise ValueError("using scope count or declaration shape differs")
    first_binding = _object(usings[0].get("binding"), "first using binding")
    second_binding = _object(usings[1].get("binding"), "second using binding")
    if first_binding.get("kind") != "let" or second_binding.get("kind") != "var":
        raise ValueError("using scope lost let/var binding role")


def _flow_effects_syntax_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    raw_print = _named(tree, "effect_set", "RawPrint")
    _exact_span(source, raw_print, b"public effect RawPrint = calls(Print);")
    if raw_print.get("canceled_by") is not None:
        raise ValueError("uncanceled effect_set fabricated canceled_by")
    raw_io = _named(tree, "effect_set", "RawIO")
    if _object(raw_io.get("value"), "effect_set union").get("kind") != "binary":
        raise ValueError("effect_set union lost binary '|' structure")
    if raw_io.get("canceled_by") is None:
        raise ValueError("effect_set lost canceled by expression")
    fn = _named(tree, "function", "Run")
    blocks = [node for node in nodes(fn) if node.get("kind") == "effects_block"]
    if len(blocks) != 1 or len(_sequence(blocks[0].get("values"), "effects_block values")) != 2:
        raise ValueError("effects_block AST structure differs")


def _guarded_quantifier_roles(source: bytes, result: dict[str, Json]) -> None:
    quantified = [node for node in nodes(result.get("ast")) if node.get("kind") == "quantifier"]
    cases = (
        ("forall", b"i < items.Length", b"Valid(items[i])"),
        ("exists", b"flag", b"enabled"),
        ("forall", None, b"x == x"),
        ("exists", b"item is Some(n) && n > 0", b"n >= 1"),
    )
    after = 0
    for node, (kind, guard, body) in zip(quantified, cases, strict=True):
        if node.get("quantifier") != kind or ("guard" in node) != (guard is not None):
            raise ValueError("quantifier changed kind or guard presence")
        if guard is not None:
            after = source.index(b" when ", after) + len(b" when ")
            after = _exact_span(source, _object(node.get("guard"), "quantifier guard"), guard, after=after)
        after = _exact_span(source, _object(node.get("value"), "quantifier body"), body, after=after)


def _pin_and_guard_syntax_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    decode = _named(tree, "function", "Decode")
    expr_cases = [node for node in nodes(decode) if node.get("kind") == "expression_case"]
    if len(expr_cases) != 5:
        raise ValueError("pin/guard expression_case count differs")
    if "guard" in expr_cases[4]:
        raise ValueError("unguarded expression_case fabricated guard")
    for guarded in expr_cases[:4]:
        _object(guarded.get("guard"), "guarded expression_case guard")
    _exact_span(source, expr_cases[0], b"Header(== Protocol.Magic, len) when len > 0 => len")
    stmt_cases = [node for node in nodes(decode) if node.get("kind") == "case"]
    if len(stmt_cases) != 4 or "guard" in stmt_cases[0] or not isinstance(stmt_cases[1].get("guard"), dict):
        raise ValueError("pin/guard statement case guard roles differ")
    _exact_span(source, stmt_cases[1], b"Header(ver, len) when ver == expected => { return len; }")
    pins = [node for node in nodes(tree) if node.get("kind") == "pin_pattern"]
    if len(pins) != 9:
        raise ValueError(f"pin_pattern count differs: {len(pins)}")
    _exact_span(source, pins[0], b"== Protocol.Magic")
    _exact_span(source, pins[2], b"== (expected + 1)")
    use_guards = _named(tree, "function", "UseGuards")
    guarded_cases = [node for node in nodes(use_guards) if node.get("kind") == "expression_case"]
    if len(guarded_cases) != 2 or not isinstance(guarded_cases[0].get("guard"), dict):
        raise ValueError("guarded match arm lost guard role")
    _exact_span(source, guarded_cases[0], b"threshold when threshold == 1 => threshold")


def _as_pattern_syntax_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    extract = _named(tree, "function", "Extract")
    as_nodes = [node for node in nodes(extract) if node.get("kind") == "as_pattern"]
    if len(as_nodes) != 11:
        raise ValueError(f"as_pattern count differs: {len(as_nodes)}")
    whole_nested = next(node for node in as_nodes if _texts(node.get("name")) == ["whole"])
    _exact_span(
        source,
        whole_nested,
        b"Some(Ok(Packet(head: Header(v, l) as hdr, body: == expected as bodyVal) as pkt) as res) as whole",
    )
    graded_as = next(node for node in as_nodes if _texts(node.get("name")) == ["inner"])
    _object(graded_as.get("grade"), "graded as_pattern grade")
    _exact_span(source, graded_as, b"Some(x) as inner @ q")
    pair_local = next(node for node in nodes(extract) if node.get("kind") == "let_pattern")
    pair_pat = _object(pair_local.get("pattern"), "let_pattern as_pattern")
    if pair_pat.get("kind") != "as_pattern" or _texts(pair_pat.get("name")) != ["pair"]:
        raise ValueError("let_pattern as_pattern role differs")
    _exact_span(source, pair_pat, b"(a, b) as pair")
    let_else_node = next(node for node in nodes(extract) if node.get("kind") == "let_else")
    opt_pat = _object(let_else_node.get("pattern"), "let_else as_pattern")
    if opt_pat.get("kind") != "as_pattern" or _texts(opt_pat.get("name")) != ["opt"]:
        raise ValueError("let_else as_pattern role differs")
    _exact_span(source, opt_pat, b"Some((x, y) as xy) as opt")


def _chained_comparison_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    check_ranges = _named(tree, "function", "CheckRanges")
    chains = [node for node in nodes(check_ranges) if node.get("kind") == "comparison_chain"]
    if len(chains) != 11:
        raise ValueError(f"comparison_chain count differs: {len(chains)}")
    single = _object(_named(check_ranges, "let", "singleOk").get("value"), "single comparison")
    if single.get("kind") != "binary" or _texts(single.get("operator")) != ["<"]:
        raise ValueError("single comparison stopped producing binary node")
    expected = (
        ("asc", ["<=", "<", "=="], b"0 <= (a + b) < c == c"),
        ("desc", [">=", "==", ">"], b"d >= c == b > 0"),
        ("eqOnly", ["==", "=="], None),
    )
    for name, operators, spelling in expected:
        value = _object(_named(check_ranges, "let", name).get("value"), "comparison chain")
        if [_texts(op)[0] for op in _sequence(value.get("operators"), "chain operators")] != operators:
            raise ValueError(f"comparison chain {name} operators differ")
        if spelling is not None:
            _exact_span(source, value, spelling)
        if name == "asc" and (value.get("kind") != "comparison_chain"
                              or len(_sequence(value.get("operands"), "chain operands")) != 4):
            raise ValueError("ascending comparison chain kind or operand count differs")


def _runtime_syntax_roles(source: bytes, result: dict[str, Json]) -> None:
    tree = result.get("ast")
    negation = next(node for node in nodes(tree) if node.get("kind") == "not_pattern")
    _exact_span(source, negation, b"not Failed")
    inner = _object(negation.get("pattern"), "negated pattern")
    if inner.get("kind") != "constructor_pattern" or _texts(inner.get("name")) != ["Failed"]:
        raise ValueError("negated pattern lost its constructor child")
    alternatives = next(node for node in nodes(tree) if node.get("kind") == "or_pattern")
    _exact_span(source, alternatives, b"Ready or Complete")
    if _texts(alternatives.get("patterns")) != ["Ready", "Complete"]:
        raise ValueError("alternative patterns lost their ordered constructor children")
    grouped = next(node for node in nodes(tree) if node.get("kind") == "grouped_pattern")
    _exact_span(source, grouped, b"{Event.Timeout, RetryAt}(n)")
    if _texts(grouped.get("names")) != ["Event.Timeout", "RetryAt"] or _texts(grouped.get("arguments")) != ["n"]:
        raise ValueError("grouped pattern lost constructor order or its shared payload")
    output = next(node for node in nodes(tree) if node.get("kind") == "out_variable")
    _exact_span(source, output, b"out let count")
    if output.get("immutable") is not True or _texts(output.get("name")) != ["count"]:
        raise ValueError("immutable output lost its binding role")
    cleanup = next(node for node in nodes(tree) if node.get("kind") == "using_block")
    _exact_span(source, cleanup, b"using (let h = Open()?) { Inspect(in h); }")
    binding = _object(cleanup.get("binding"), "using block binding")
    body = _object(cleanup.get("body"), "using block body")
    if binding.get("kind") != "let" or body.get("kind") != "block":
        raise ValueError("scoped using changed its binding/body roles")
    update = next(node for node in nodes(tree) if node.get("kind") == "field_update")
    if _texts(update.get("name")) != ["First.Count"]:
        raise ValueError("nested update lost its qualified field path")
    _exact_span(source, update, b"First.Count = count")


_SOURCE_FIXTURE_CHECKS: dict[str, str] = {
    "runtime-syntax-conveniences": "_runtime_syntax_roles",
    "expressions-patterns-updates-guards-and-properties": "_ergonomic_expression_and_property_roles",
    "familiar-generic-calls-and-expression-arms": "_familiar_call_roles",
    "bounded-collection-iteration": "_collection_iteration_roles",
    "raw-strings-and-checked-formatting": "_raw_string_and_format_roles",
    "numeric-separator-values-patterns-and-indices": "_numeric_separator_roles",
    "callable-list-boundaries": "_callable_list_roles",
    "machine-and-hardware": "_next_projection_roles",
    "required-static-constants": "_required_static_roles",
    "compositional-constant-callables": "_compositional_constant_roles",
    "concise-authoring-syntax": "_concise_authoring_roles",
    "generic-binders-and-typed-initializers": "_binder_initializer_roles",
    "explicit-values-loans-and-options": "_explicit_value_roles",
    "explicit-pointer-operators": "_pointer_roles",
    "expression-local-bindings": "_expression_binding_roles",
    "shared-syntax-primitives": "_shared_primitive_roles",
    "shared-operator-values": "_shared_operator_roles",
    "shared-operator-precedence": "_shared_precedence_roles",
    "recursive-local-patterns": "_recursive_local_roles",
    "computed-types-and-family-application": "_computed_type_roles",
    "alias-and-effect-family-contracts": "_family_contract_roles",
    "literal-patterns-and-dependent-branches": "_literal_pattern_roles",
    "empty-dependent-elimination": "_empty_elimination_roles",
    "local-grades-and-evaluation": "_local_grade_roles",
    "domain-dictionaries-and-product-laws": "_domain_dictionary_roles",
    "disposal-clause-lifecycles": "_disposal_clause_roles",
    "generic-callable-annotation-composition": "_generic_callable_annotation_roles",
    "kinded-telescopes-and-associated-families": "_kinded_family_roles",
    "type-valued-dependent-matches": "_type_expression_roles",
    "callable-kinds-and-contract-effect-ownership": "_callable_kind_effect_roles",
    "effect-arrow-bounds": "_effect_arrow_roles",
    "typed-callable-values-and-scoped-loans": "_typed_callable_roles",
    "typed-callable-expression-composition": "_typed_callable_composition_roles",
    "typed-resource-errors-remain-syntax": "_typed_resource_error_roles",
    "indexed-family-and-constructor-contracts": "_indexed_family_contract_roles",
    "stable-literal-generic-arguments": "_stable_generic_literal_roles",
    "effect-operation-resource-contracts": "_effect_resource_roles",
    "container-resource-contracts": "_container_resource_roles",
    "named-handler-capabilities": "_named_handler_roles",
    "dependent-match-expressions-and-motives": "_dependent_match_roles",
    "graded-struct-fields": "_field_grade_roles",
    "generic-library-implementations": "_generic_impl_roles",
    "locally-quantified-callable-contracts": "_scoped_callable_roles",
    "mathematical-definitions-and-proofs": "_indexed_constructor_roles",
    "proof-calculations": "_calculation_roles",
    "represented-numeric-patterns": "_numeric_pattern_roles",
    "dependent-callable-telescopes": "_callable_telescope_roles",
    "product-types-values-and-patterns": "_product_roles",
    "explicit-structural-type-arguments": "_explicit_type_argument_roles",
    "structural-local-and-lambda-annotations": "_structural_annotation_roles",
    "graded-patterns-shared-ref-and-gats": "_graded_borrow_and_gat_roles",
    "zena-distinct-pipeline-and-using": "_zena_syntax_roles",
    "flow-effects-sets-cancellation-and-blocks": "_flow_effects_syntax_roles",
    "guarded-quantifiers": "_guarded_quantifier_roles",
    "pin-patterns-and-match-guards": "_pin_and_guard_syntax_roles",
    "as-patterns-whole-and-parts": "_as_pattern_syntax_roles",
    "chained-relational-comparisons": "_chained_comparison_roles",
}

_AST_FIXTURE_CHECKS: dict[str, str] = {
    "canonical-readable-calls": "_readable_call_roles",
    "binder-initializer-errors-remain-syntax": "_binder_initializer_error_roles",
    "explicit-values-errors-remain-syntax": "_explicit_error_roles",
    "expressions-and-closures": "_propagation_member_role",
    "local-grade-errors-remain-syntax": "_local_grade_error_roles",
    "disposal-errors-remain-syntax": "_disposal_error_roles",
    "function-types-grades-and-contracts": "_type_roles",
    "dependent-data-and-lifetimes": "_receiver_roles",
    "typed-locals-and-scoped-callbacks": "_typed_local_roles",
    "effects-handlers-and-disposal": "_handler_roles",
    "generic-effect-families": "_effect_generic_roles",
    "structured-tasks-and-cleanup": "_cancellation_roles",
    "unbraced-conditionals-and-annotation-lookahead": "_unbraced_if_roles",
    "callback-expressions-in-grades": "_callback_grade_roles",
}


def qualify(parse: Callable[[bytes], dict[str, Json]]) -> list[str]:
    """Exercise independent syntax cases; a failed oracle never passes a case."""
    _precedence_and_spans(parse)
    _literal_and_comment_boundaries(parse)
    _numeric_separator_limits(parse)
    passed = ["surface:independent-precedence-and-spans", "surface:literal-and-comment-boundaries",
              "surface:numeric-separator-suffixes-and-digit-limits"]
    for fixture in POSITIVE:
        source = fixture.source.encode("utf-8")
        try:
            result = parse(source)
        except HoldFastError as error:
            raise ValueError(f"surface fixture {fixture.name} failed at {error.line}:{error.column}: {error}") from error
        _argument_roles(source, result)
        found = {node.get("kind") for node in nodes(result.get("ast"))}
        missing = set(fixture.kinds) - found
        if missing:
            raise ValueError(f"surface fixture {fixture.name} lacks AST roles: {sorted(missing)}")
        if (source_check := _SOURCE_FIXTURE_CHECKS.get(fixture.name)) is not None:
            globals()[source_check](source, result)
        elif (ast_check := _AST_FIXTURE_CHECKS.get(fixture.name)) is not None:
            globals()[ast_check](result)
        passed.append(f"surface:{fixture.name}")
    _generic_probe_limits(parse)
    passed.append("surface:generic-probe-inspection-boundaries")
    for name, source, kind in NEGATIVE:
        try:
            parse(source)
        except HoldFastError as error:
            if error.kind != kind:
                raise ValueError(f"surface refusal {name}: expected {kind}, got {error.kind}") from error
            if name == "null-conditional" and ("(expr?).Member" not in error.message or "match" not in error.message):
                raise ValueError(f"surface refusal {name} omitted propagation/match assist guidance: {error.message}") from error
            if name.startswith("retired-generic-") and (
                (error.line, error.column) != (1, source.index(b"::<") + 1)
                or "F<T>" not in error.message or "(F<T>)" not in error.message
            ):
                raise ValueError(f"surface refusal {name} lost its location or migration guidance") from error
            if name.startswith("retired-plural-effect-") and (
                (error.line, error.column) != (1, source.index(b"effects") + 1)
                or "'effect'" not in error.message or "'~>'" not in error.message
            ):
                raise ValueError(f"surface refusal {name} lost its location or migration guidance") from error
        else:
            raise ValueError(f"surface refusal {name} unexpectedly parsed")
        passed.append(f"surface:refusal:{name}:{kind}")
    for newline in (b"\n", b"\r\n", b"\r"):
        source = b"// caf\xc3\xa9" + newline + b"module M;" + newline + b"public Unit F() { let x = #; }"
        try:
            parse(source)
        except HoldFastError as error:
            if (error.kind, error.line, error.column) != ("syntax", 3, 27):
                raise ValueError("surface newline/UTF-8 diagnostic oracle differs") from error
        else:
            raise ValueError("surface malformed expression unexpectedly parsed")
        annotation = (b"module M;" + newline + b"public Unit F() {" + newline
                      + b"    Core.Span<byte> local = #;" + newline + b"}")
        try:
            parse(annotation)
        except HoldFastError as error:
            if (error.kind, error.line, error.column) != ("syntax", 3, 29):
                raise ValueError("surface annotation-lookahead diagnostic position differs") from error
        else:
            raise ValueError("surface incomplete generic local unexpectedly parsed")
    passed.append("surface:newline-and-utf8-diagnostics")
    return passed
