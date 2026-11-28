# HoldFast language reference

The tables summarize syntax, semantics and prototype support. See the
[first-release contract](first-release.md) for primitive semantics, module rules and
ownership libraries, the [synchronous core](core-design.md) for loan and refinement
rules, and the [surface grammar](surface-grammar.md) for syntax.

## How to read this reference

The status column gives the supported form of each construct. A row can carry
several markers when support varies by form.

| Marker | Status | Owner |
| --- | --- | --- |
| **P** | Checked by the pure prototype and emitted as Gallina over `Nat` and `bool` | [Pure prototype](../tooling/pure-prototype.md#source-fragment) |
| **M** | Accepted by the opt-in mathematical elaborator, which emits CIC terms for kernel replay | [Mathematical elaborator](../tooling/elaboration-prototype.md#supported-mathematical-increment) |
| **S** | Parsed as located syntax by the development parser | [Surface grammar](surface-grammar.md#required-syntax) |
| **D** | Specified by a design contract. Prototype checking may cover narrower forms. | The linked contract |

P and M describe their respective checkers. The mathematical elaborator consumes
the surface parser's output. Production requirements are in the
[delivery plan](../../PLAN.md#holdfast-first-release-delivery).
The mathematical elaborator tracks solver-discharged obligations in its
[solver-trust ledger](../tooling/elaboration-prototype.md#supported-mathematical-increment).

Examples labeled **parsed** are accepted by
`python tools/run.py holdfast-parser parse --surface FILE`. Examples labeled **design**
show features outside the relevant prototype's supported subset.

## Lexical structure

| Element | Rule | Status |
| --- | --- | --- |
| Source text | Strict UTF-8. Identifiers are ASCII `[A-Za-z_][A-Za-z0-9_]*`. | P |
| Comments | `//` to end of line. Consecutive `///` lines can attach [documentation](../tooling/authoring-tools.md#documentation-comments) to a declaration. The surface entry also accepts nested `/* ... */` comments. | P (line comments), M (block comments) |
| Keywords | Reserved or contextual according to the [surface grammar](surface-grammar.md#required-syntax) and [lexer](../../tools/toolchain/parser/lexer.mll) | S |
| Naming | Types, constructors, members and type parameters use PascalCase; locals and parameters use camelCase ([common style](../tooling/authoring-tools.md#common-style)) | M |
| Integer literals | Decimal, `0x` hexadecimal and `0b` binary digits with `_` [separators](../tooling/authoring-tools.md#numeric-separators); a representation suffix (`0usize`, `0byte`) or the expected type selects the type | P (decimal `Nat`), M |
| Other literals | `true`, `false`, `()`, characters `'a'` with escapes, strings `"..."`, raw strings `"""..."""` and format templates `$"...{hole}..."`. Character and string contents may be Unicode. [Bytes and text](first-release.md#bytes-and-text) | P (`true`, `false`), M |

Token shape alone decides the syntax tree: there is no symbol table, type or
import-order input to parsing, and Menhir generation is strict and
conflict-free ([no ambiguous syntax](../assurance/verification-strategy.md#permanent-language-exclusions)).
In patterns, a path whose final segment begins with an uppercase letter is a
constructor. An unqualified name beginning with a lowercase letter or `_`
binds, except for the wildcard `_`. Any pattern in `match`, `is`, `let`/`var`,
or `let`/`var ... else` may also bind the matched whole alongside destructured
subpatterns via `Pattern as name` (with optional `@ grade`, using `as` instead of
`@` for use grades or `^` for bitwise XOR). Elaboration allows `Pattern as
name` freely in ghost/specification contexts, on copyable types, and on shared
`in` borrows (propagating read-only status across bound non-copyable handles),
while rejecting whole-plus-moved-part aliasing on owned/affine/non-copyable
types in executable code.
The mathematical checker rejects a whole-pattern binder whose spelling differs
only in its initial capitalization from a visible union constructor of the
matched type. For example, `none => ...` would accept every value of an
`Option`. Write `None` for the case, `_` for an admissible discard, or a
distinct binding name to retain the whole value. Parentheses preserve this rule.

## Declarations

| Construct | Syntax | Status |
| --- | --- | --- |
| Module | `module Name;` or, in the surface entry, `module Name.Path;`. The declaration opens every file. | P (single name), M (qualified path) |
| Import | `import Module.Path;` binds namespace `Path` (`Path.Operation(...)`). `import Module.Path as M;` binds namespace `M` and `import Module.Path { T, F as G };` selects explicit bare names. [Modules and packages](first-release.md#modules-and-packages) | M |
| Visibility | `public` or `private` on declarations. `internal` grants eligible [runtime helpers](first-release.md#package-effect-contracts) visibility to sibling modules in the same locked package instance. | M |
| Constant | `const T Name = expression;` at module or local scope, evaluated during compilation ([required-static constants](surface-grammar.md#required-static-constants)) | P |
| Function | Type-first `T Name(T1 a, T2 b) { ... }` or `=> expression;` | P |
| Constant-compatible function and static parameter | `const T Name(...)`; `T Name(const U config, V value)` | P |
| Mathematical definition | `definition T Name(...) => expression;`, with no runtime representation implied | M |
| Theorem and lemma | `theorem Name(...) ensures P proof { ... }`; `lemma` likewise | M |
| Record | `record Name(T1 Field1, ...)` with optional `invariant` clauses and a member body | M |
| Distinct wrapper | `distinct Name = T` with optional generics, `invariant` clauses, `.Value`/`.From`/`.Underlying`, and properties/methods; zero-wrapper runtime representation | M |
| Struct | `struct Name<...> { private fields; view ...; members }` | S |
| Union | `union Name { Case1(T x); Case2(); }`; nullary cases are declared with `()` and written bare in patterns and expressions | M |
| Property | `public T Name => expression;`: total, effect-free and allocation-free | M |
| Interface and implementation | `interface ISized<T> { ... }`, `impl ISized<Nat> { ... }`, used through `where T : ISized<T>` | M |
| Named effect set | `effect Name = calls(F) \| Other canceled by calls(Wrapper);` | M |
| Inductive and coinductive types | `inductive Name { Ctor(...); }`, `coinductive Name<T> { ... }` | S |

**Parsed example** (module, constant, functions and a static parameter):

```text
module Reference.Basics;

public const Nat Limit = 16;
public const Nat Twice(Nat x) => x + x;
public Nat Scale(const Nat factor, Nat value)
{
    const Nat multiplier = Twice(factor);
    return multiplier * value;
}
```

**Parsed example** (record with a named invariant, a property and a union):

```text
module Reference.Data;

public record Window(Nat Start, Nat Count)
    invariant Bounded: Start + Count <= 4096
{
    public Nat End => this.Start + this.Count;
}

public union Shape
{
    Point();
    Segment(Nat length);
}
```

**Parsed example** (interface, implementation and constrained use):

```text
module Reference.Interfaces;

public interface ISized<T>
{
    Nat Size(in T value);
}

public impl ISized<Nat>
{
    Nat Size(in Nat value) => value;
}

public Nat Total<T>(T first, T second) where T : ISized<T>
    => T.Size(in first) + T.Size(in second);
```

Use the implementing type or a receiver value to call an interface method.
`Size` takes a shared loan, so the call does not require `T` to be copyable.
[Interface resolution](first-release.md#interface-constraints-and-dispatch)

## Types

| Type | Meaning | Status |
| --- | --- | --- |
| `bool`, `Unit` | Exactly `false`/`true`, and the single value `()`; no integer truthiness | P (`bool`), M |
| `Nat` | Unbounded mathematical natural number. Runtime use needs a selected representation and range relation | P, M |
| `u8`…`u64`, `i8`…`i64`, `byte`, `usize` | Fixed-width target integers; `usize` has the target's XLEN width ([primitive semantics](first-release.md#primitive-semantics)) | M (closed values) |
| `int`, `uint`, `long`, `ulong` | Exact aliases exported by `HoldFast.Numerics`. Use the module rules to bring them into scope. [Numeric aliases](first-release.md#primitive-semantics) | M |
| `char` | One Unicode scalar value | M |
| Tuples `(A, B)` | Products, eliminated by tuple patterns | M |
| `Option<T>`, `Result<T, E>` | Library unions with `Some(v)`/`None` and `Ok(v)`/`Err(e)`; absence and failure are explicit cases | M |
| `Seq<T>`, `Vec<T, n>` | Specification sequence, and a mathematical vector of length `n` | M |
| `Span<byte>` | A byte span in the [packet validator's source model](first-release.md#first-slice-qualification) | M |
| `Span<T, count>` | View of `count` initialized elements with runtime `Length` and erased `Model : Seq<T>` | D ([ownership libraries](first-release.md#ownership-libraries)) |
| `Slots<T, capacity>` | Vacant-slot storage with live-prefix and vacant-suffix ranges. `.Capacity` always has type `usize`. Its mathematical index is `capacity`, whose representability is required at construction. | M |
| `TextBuilder<capacity>` | Bounded text buffer for allocation-free formatting | M |
| Generics `<T>`, `<ghost Nat n>` | Type parameters and erased value indices; declaration generics are rigid | M |
| `Type`, `Type<n>`, `Prop`, `Fn(A a) -> B` | Universes, propositions and dependent function types | M |
| `Fn(Nat n @ NatExact(q)) -> B` and `NatBound(q)` | Natural computation grades with separately reconstructed type uses. [Supported grade fragment](../tooling/elaboration-prototype.md#default-grade-checking) | M (pure definitions), D |
| `ghost T` | Erased, duplicable specification data with no computation use | M |
| `tracked T` | Erased resource evidence that cannot be copied | S |
| `Fn`, `FnMut`, `FnOnce` with `captures C` | Shared-call, exclusive-call and consuming-call function types with their capture sets | S |

There are no implicit conversions: use `T.From(x)` for infallible widening and
`T.TryFrom(x)` for a range-checked `Result`. There is no `null`, `T?` or
automatic `T`/`Option<T>` conversion
([exclusions](../assurance/verification-strategy.md#permanent-language-exclusions)).

**Parsed example** (generic and dependent signatures):

```text
module Reference.Types;

public definition T Identity<T>(T value) => value;
public definition Nat Length<T, ghost Nat n>(Vec<T, n> items) => n;
```

## Bindings

| Construct | Syntax | Status |
| --- | --- | --- |
| Immutable local | `let name = e;` or `let T name = e;` | P |
| Mutable local | `var name = e;` or `var T name = e;` | M |
| Local constant | `const T name = e;`, required-static | P |
| Pattern binding | `let (owner, receipt) = pair;`, `let Ready(buffer) = outcome;` | M |
| Early-exit guard | `let Some(v) = e else { return ...; }`, whose `else` block must leave the scope | M |
| Expression-local binding | `let name = e in body` | M |

Every local starts with `let`, `var` or `const`; a bare `T name = e;` is not a
local declaration. `let` makes the binding immutable but does not forbid writing
through an exclusive loan it holds. Type annotation and mutability are
independent choices ([binding table](../assurance/verification-strategy.md#surface-conventions)).

**Parsed example** (typed and inferred locals):

```text
module Reference.Bindings;

public Nat Sum(Option<Nat> maybe, Nat base)
{
    let Some(extra) = maybe else { return base; }
    var Nat total = base;
    total += extra;
    return total;
}
```

## Expressions and operators

Operators from weakest to strongest binding, as fixed by the
[parser](../../tools/toolchain/parser/parser.mly):

| Level | Operators and forms | Associativity | Status |
| --- | --- | --- | --- |
| 1 | Lambdas `x => e`, quantifiers `forall (T x) => P`, `let ... in`, `if (c) a else b` | Extend right | M |
| 2 | Implication `==>`, equivalence `<==>` | Right | M |
| 3 | `\|\|` | Left | P |
| 4 | `&&` | Left | P |
| 5 | `==`, `!=`, `<`, `<=`, `>`, `>=`, `e is Pattern` | Monotonic chains (`==`, `<`, `<=`, `>`, `>=`); none (`!=`, `is`) | P (`is`: M) |
| 6 | `lhs \|> rhs`, `lhs \|\|> rhs` | Left | M |
| 7 | Range `a..b` | None | M |
| 8 | Bitwise `\|` | Left | M |
| 9 | Bitwise `^` | Left | M |
| 10 | Bitwise `&` | Left | M |
| 11 | `+`, `-` | Left | P |
| 12 | `*`, `/`, `%` | Left | P |
| 13 | Record update `e with { Field = v, ... }` | Left | M |
| 14 | Prefix `!`, `-`, `~`, `*p`, `&place`, `move`, `in`, `ref`, `out` | Right | P (`!`), M (`-`, `~`, `move`, `in`, `ref`, `out`), S (rest) |
| 15 | Postfix call `f(...)`, member `.Name`, index `e[i]`, generic `F<T>`, propagation `e?` | Left | P (calls), M |
| 16 | Literals, names, `$`, `(e)`, tuples, `match`, holes `?name`, operator values `(+)` | n/a | P (literals, names, grouping), M |

Relational comparisons (`<`, `<=`, `>`, `>=`, `==`) chain monotonically in one
direction (`0 <= i < len`, `hi >= mid > lo`, `a == b == c`), evaluating each
middle operand once with short-circuit `&&` semantics so side effects, loans,
and affine expressions never double-evaluate. Mixed directions (such as
`a < b > c`) and `!=` in chains are rejected syntactically; parenthesize them
explicitly if intended. Short-circuit `&&` and `||`
evaluate the right operand only when needed. In expressions such as `Foo<T>.Bar`,
the token after the complete angle list selects generic application.
[Token-only rule](surface-grammar.md#bindings-match-arms-and-generic-calls)

For represented integers, ordinary `+`, `-` and `*` require a representable
result. Both `/` and `%` require a nonzero divisor. Signed division also
requires a representable quotient. The operation and its diagnostic use the
operand type's limits. Named `Checked*`, `Wrapping*` and `Saturating*` operations
have their own [primitive semantics](first-release.md#primitive-semantics).

For mathematical `Nat`, `a - b` requires evidence that `b <= a`, and both
`a / b` and `a % b` require evidence that `b != 0`. Use
`Nat.SaturatingSub(a, b)` to return zero when `b > a`. A quantified natural
ranges over all natural numbers. Computing a closed term can exceed the
elaborator's resource limit. [Pure arithmetic checks](../tooling/pure-prototype.md#extended-pure-expressions) ·
[Mathematical elaboration](../tooling/elaboration-prototype.md#natural-arithmetic)

| Form | Meaning | Status |
| --- | --- | --- |
| Labeled call `Copy(in source, target: ref dst)` | A positional prefix followed by labels in declaration order. Named functions and methods may give a parameter a stable external label with `Nat local as label`. | M (named functions and methods) |
| Member call `x.Method(a)` | Supplies the declaration's receiver loan; other arguments repeat their modes | M |
| Conditional `if (c) a else b` | Mandatory `else`; the same join as a two-arm match | M |
| Match expression | `match (e) { Pattern [when cond] => value, ... }`, exhaustive, optional final comma; `== expr` pins an outer value and `Pattern as name` binds whole plus parts | M |
| Pattern test `e is P` | A successful pattern (including `Pattern as name`) binds its variables in later `&&` operands, the `then` branch of an `if` guard and the consequent of `==>`. [Pattern test scope](surface-grammar.md#pattern-test-scope) | M |
| Record update `move base with { F = v }` | Declaration-order update; linear or affine records require `move` | M |
| Pipeline `e \|> f($, y)` | Evaluates the LHS once by value and binds `$` across the RHS (supporting calls, labeled args, expressions, `move $`, and `in $`; linear values allow at most one `move $`) | M |
| Tap pipeline `e \|\|> f(ref $)` / `ref x \|\|> f(ref $)` | Evaluates the LHS once, binds a mutable `$` across a mandatory `Unit` RHS (supporting `ref $`, `in $`, `shared ref $`, and `?` propagation; forbidding `move $`, non-`Unit` discards, and unexamined `Result`s), and yields the updated value; an explicit `ref` LHS writes the final value back to that place while forbidding aliasing in the RHS | M |
| Formatting `Format.Write(ref builder, $"n={n}")` | The mathematical builder model returns an updated `TextBuilder` observed through `Fits`, `Written` and `WrittenBytes`. A failed append preserves the bytes present before the call. The represented buffer API returns `Result<usize, CapacityError>`. | M (builder model), D (represented result) |

**Parsed example** (operators, a conditional expression and a match):

```text
module Reference.Expressions;

public Nat Clamp(Nat value, Nat limit)
    => if (value <= limit) value else limit;
public bool InRange(Nat value, Nat low, Nat high)
    => low <= value && value < high;
public Nat Headroom(Option<Nat> used, Nat capacity)
    => match (used) {
        Some(count) => Nat.SaturatingSub(capacity, count),
        None => capacity,
    };
public Nat Groups(Nat count, Nat size)
    requires size != 0
    => count / size;
```

## Statements and control flow

| Construct | Syntax | Status |
| --- | --- | --- |
| Block and return | `{ ...; return e; }`; an expression body checks as one return | P |
| Conditional statement | `if (c) { ... } else { ... }` | P |
| Match statement | `match (e) { Pattern [when cond] => { ... }, ... }`, exhaustive; `== expr` pins an outer value and `Pattern as name` binds whole plus parts | M |
| Range loop | `foreach (let i in low..high) invariant P { ... }` | M |
| Collection loop | `foreach (let x in xs)`, `foreach (in x in xs)`, `foreach (ref x in xs)`: value, shared-read and exclusive element iteration | S (located modes), D (represented iteration) |
| While loop | `while (c) invariant P decreases m { ... }` | M |
| Scoped disposal | `using (let h = init) { ... }` invokes `IDispose<T>.Dispose(in h)` returning `Unit` on fallthrough, `return`, and `?` in the body (skipping disposal if `?` exits from `init`) | M |
| Local effect confinement | `effects (!writes(x), !RawIO) { ... }` enforces tighter positive or negative (`!`) effect bounds over the block | M |
| `break`, `continue` | Leave or restart the innermost loop, closing local loans | M |
| Assignment | `x = e;`, `x += e;` and the other compound forms, on `var` locals, fields and indexed elements | M |
| Propagation | `e?` yields the payload of `Ok` or `Some`. On `Err` or `None`, it returns the failure from the enclosing function. | M |

A range loop supplies its bound, a representable increment and its decreasing
measure; only the functional invariant is authored. Every loop exit closes the
loans opened in the iteration ([loans and control flow](core-design.md#loans-and-control-flow)).
Scoped `using` blocks forbid moving or returning the managed resource, reject
escaping borrows or `break`/`continue` out of the `using` scope, and run nested
cleanup in LIFO order before enclosing returns complete.

**Parsed example** (statement match with a nullary case, pin pattern, and `when` guard):

```text
module Reference.Control;

public const Nat Magic = 42;

public Nat CountSome(Option<Nat> first, Option<Nat> second, Nat expected)
{
    var Nat count = 0;
    match (first)
    {
        Some(== Magic) => { count += 10; },
        Some(value) when value == expected => { count += 2; },
        Some(_) => { count += 1; },
        None => { },
    }
    if (second is Some(other) && other > 0) { count += 1; }
    return count;
}
```

**Parsed example** (a bounded loop with its invariant):

```text
module Reference.Loops;

public Nat CountTo(Nat limit)
{
    var Nat count = 0;
    foreach (let index in 0..limit)
        invariant count == index
    {
        count += 1;
    }
    return count;
}
```

## Loans and parameter modes

| Construct | Meaning | Status |
| --- | --- | --- |
| Value parameter `T x` | Passes a value where its resource rules permit copying. An unconstrained type parameter may contain owned fields. Use `owned T` and an explicit `move` for a generic transfer. | P |
| `owned T x` / `move x` | Consuming transfer; the moved-from binding is unusable | M |
| `in T x` / `in place` | Shared-read loan | M |
| `ref T x` / `ref place` | Initialized exclusive loan | M |
| `out T x` / `out place` | Initialization loan: no read before initialization, initialized on every normal return | M |
| `out var x` | Declares a fresh mutable output local in a standalone `Unit` call. Its type comes from the `out` parameter and its scope begins after the call | M (checked callee output) |
| Receiver `this`, `ref this.Tail` | The receiver and a receiver loan limited to a named view | M (`this`), S (views) |
| Named view `view Tail = slots[length], length grows;` | A part of a struct a signature can lend separately | S |
| Place-named loan `'input`, `'this.text`; `region 'r` | A loan tied to one parameter or field; a region parameter only where no place can be named | S |
| Returned loan `Result<ref<'table> V, E>` | Exclusive-loan design with a `restores` contract. The synchronous core admits [shared returned views](core-design.md#loans-and-control-flow). | S (syntax), D (exclusive return) |
| `*p`, `&place`, `p + n`, `p[i]` | Typed pointer and place operations under access contracts | S |

Executable calls that take or return potentially affine values require a
constructor or a function body checked for executable ownership. A mathematical
definition that manipulates such values remains available to specifications.

Each ordinary loan argument repeats its mode at the call site. The
[loan diagnostic](loan-analysis.md) proposes path-specific ends over explicit
flow facts. The [synchronous core](core-design.md#loans-and-control-flow) defines
restoration, iteration boundaries and when a loan can escape. Its
[receiver rule](core-design.md#two-phase-receiver-borrows) reserves an implicit
`ref` receiver before argument evaluation and activates the exclusive loan at
the call. [Borrow-analysis promotion](core-design.md#borrow-analysis-promotion)
specifies the evidence required to use these rules for source acceptance.

**Design example** (a place-named result view, after the
[primary design](../assurance/verification-strategy.md#dependent-results-and-place-named-loans)):

```text
module Reference.Loans;

public record PacketView<region 'source>(
    usize Consumed,
    in<'source> Span<byte> Payload,
    ghost Header Header)
    invariant Encodes(Header, Payload.Model);

public Result<PacketView<'input>, ParseError> ParsePrefix(in Span<byte> input)
    effects reads(input)
    ensures result.Model == Format.ParsePrefix(input.Model);
```

## Contracts

| Clause | Meaning | Status |
| --- | --- | --- |
| `requires P` | Entry condition the caller proves | M |
| `ensures P` | Exit condition; `result` names the returned value and `old(e)` evaluates `e` at entry | M |
| `where T : ISized<T>, IOrdered<T>` | Interface implementations required for the generic type parameter `T` | M |
| `restores P` | Predicate over the lender that holds when a returned loan ends; `final(x)` is the value the loan leaves behind | S (syntax), D (meaning, see [restoration contracts](../assurance/verification-strategy.md#flow-sensitive-loans-and-restoration-contracts)) |
| `invariant Name: P` | Named record or struct invariant conjunct, or a loop invariant | M |
| `decreases m` | Termination measure of a recursive definition or loop | M |
| `effects reads(a), writes(b), calls(f)` | Closed upper bound on reads, writes and calls, including transitive callees and captures; supports named effect sets, `\|` unions, `canceled by` encapsulation, and `!` prohibitions | M |
| `open (ref this, ref d) lifts A, B { ... }` | Opens only the listed invariant conjuncts. Unlifted conjuncts stay in force. The block re-establishes the lifted ones at its closing brace and forbids early exits. | M |

A `ref` view parameter's descriptor metadata (base, length and permissions) is
preserved by the call as an implied property of the mode; contracts state
content facts only. Exported `requires` and `ensures` clauses are obligations
under every preset; an unproved exported promise blocks acceptance. The checker
unions reads, writes and named calls, maps a callee's parameter effects onto the
actual places and charges the resulting bound at every call. A write followed
by restoration is still a write. The first release checks explicit closed
effect bounds at package exports and supports closed footprint inference for
eligible file-private and package-internal functions. See
[package effect contracts](first-release.md#package-effect-contracts) for
visibility and inference eligibility.
See [refinement, effects and staging](core-design.md#refinement-effects-and-staging).

The `Ok(slot)` pattern introduces `slot` separately in the consequent of each
clause. [Pattern test scope](surface-grammar.md#pattern-test-scope)

**Design example** (a returned exclusive loan with `restores` and `final`):

```text
module Reference.Contracts;

public Result<ref<'table> Value, TableFull> FindOrInsert<ghost Nat capacity>(
    ref Table<Key, Value, capacity> table, Key key)
    effects writes(table)
    ensures result is Ok(slot) ==> slot == old(table.Model).GetOr(key, Value.Default)
    restores result is Ok(slot) ==> table.Model == old(table.Model).Set(key, final(slot))
    ensures result is Err(_) ==> table.Model == old(table.Model);
```

**Parsed example** (selective invariant lifting):

```text
module Reference.Lifting;

public struct Buffer<ghost Nat capacity>
{
    private usize length;
    private Slots<byte, capacity> slots;
    invariant InitializedPrefix: LivePrefix(this.slots, this.length);
    invariant VacantSuffix: VacantRange(this.slots, this.length, capacity);

    public void Push(ref this, byte item)
        requires this.length < capacity
    {
        open (ref this) lifts InitializedPrefix, VacantSuffix
        {
            this.slots = Slots.Write(this.slots, this.length, item);
            this.length += 1;
        }
    }
}
```

## Proof mode

| Construct | Meaning | Status |
| --- | --- | --- |
| `proof { ... }` | Proof block whose steps elaborate to checked obligations and erase from runtime code | M |
| `assert P;`, `assert P by e;`, `assert P by (h1, h2, ...);`, `assert P by { ... }` | Intermediate fact, optionally justified by a lemma call, a multi-fact tuple of justifications, or a nested proof block | M |
| `calc { assert a == b; assert b == c; }` | Calculational chain of transitive equalities | M |
| `forall (T x) => P`, `exists (T x) => P` | Quantified propositions; a quantifier at the root of a clause is parenthesized | M |
| Named hole `?name` | Each occurrence reports its available expected type or proposition and local context. An open goal blocks the build. [Mathematical diagnostics](../tooling/elaboration-prototype.md#named-goals) | M |

Checking tries conversion, resource rules, linear arithmetic, domain lemmas and
explicit proof in that order; a timeout or unsupported formula leaves the goal
unresolved and proof search never weakens a contract
([refinement order](core-design.md#refinement-effects-and-staging)). Linear
arithmetic over bounded scalars is automatic; nonlinear facts need an explicit
step. [Typed holes and invalidation](core-design.md#typed-holes-and-invalidation)
own hole identity.

**Parsed example** (a lemma with a calculational proof):

```text
module Reference.Proofs;

public lemma AddZero(Nat n)
    ensures n + 0 == n
    proof
    {
        calc
        {
            assert n + 0 == n;
        }
        assert n + 0 == n;
    }
```

## Errors and failure

Executable failure is an explicit `Result` or `union` case. HoldFast has no
exceptions, panics, stack unwinding or `longjmp`
([R-05-100](https://github.com/symbiogenesis/VerifiedOS/blob/main/docs/spec.md#r-05-100)); an operation owes the absence of
unexpected traps under its entry conditions, and environmental faults keep the
target contract's classification ([loans and control flow](core-design.md#loans-and-control-flow)).
Checked arithmetic and conversions return `Result<T, ArithmeticError>` or
`Result<T, ConversionError>`. `e?` propagates an `Err` or `None` and keeps the
function's `out` initialization and cleanup duties. An unexamined `Result` or a
discarded tracked resource is an error, including `Result<Unit, E>`.
An executable function that owns a record or tuple containing verdicts owes
each component separately. An exhaustive union match transfers the obligation
to the selected payload bindings. Returning a whole aggregate forwards its
obligations. The prototype accepts transfers to constructors and executable
parameters with a checked verdict type. Passing a verdict through an abstract
type parameter requires a resource constraint outside the current fragment.

**Parsed example** (propagation and a checked operation):

```text
module Reference.Errors;

public Result<u32, ArithmeticError> AddTwice(u32 a, u32 b)
{
    let sum = CheckedAdd(a, b)?;
    return CheckedAdd(sum, b);
}
```

## Extensions outside the first release

The [extension index](../extensions/README.md) lists the designs outside the
first-release boundary. The [first-release grading contract](first-release.md#default-graded-checking)
covers the natural domains and separate type-use accounting. The
[graded selection protocol](../extensions/graded-foundation.md#extension-selection-and-qualification)
governs additional domains and grade-directed authoring tools.

| Construct | Extension | Status |
| --- | --- | --- |
| User-defined `domain` declarations and grade parameters over those domains | [Graded foundation](../extensions/graded-foundation.md) | S |
| `effect`, `handle`, `resume`, `dispose`, `rehandle`, `shallow` | [Handlers](../extensions/handlers-async.md) | S |
| `async`, `scope`, `spawn`, `await`, `commit`, `on cancel` | [Structured tasks](../extensions/handlers-async.md) | S |
| Cells, snapshots and local aliases | [Interior mutability](../extensions/interior-mutability.md) | D |
| Descriptors, derivation and generated declarations | [Metaprogramming](../extensions/metaprogramming.md) | D |
| `machine`, `hardware`, `state`, `register`, `transition`, `rule`, `schedule` | [Whole-system authorship](../extensions/unified-source-contract.md) | S |

`scope` names only a structured task scope; invariant lifting uses `open`.
