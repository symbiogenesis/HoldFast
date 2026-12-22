<!-- seo-title: HoldFast syntax and grammar reference -->
<!-- description: Look up HoldFast lexical rules, declarations and expressions, plus the Menhir entry points for the pure and wider surface grammars. -->

# HoldFast development surface grammar

For supported subsets and semantics, see the [language reference](reference.md)
and first-release [scope](first-release.md#release-boundary), [primitives](first-release.md#primitive-semantics)
and [modules](first-release.md#modules-and-packages). The parser supports
[required-static constants](#required-static-constants). Generic static binders,
derivation registration and quotation/splicing are [metaprogramming designs](../extensions/metaprogramming.md).

## Entry points

One authored Menhir grammar provides two public entries. `file` emits schema 1
for the pure prototype and parser comparison. `holdfast-parser parse --surface SOURCE`
selects `surface_file`, emitting schema 2 with a module name and declarations
in a `surface_file` node. Its generic-argument productions also serve the
internal application probe. Surface parsing has no translation fallback, and
pure translation rejects wider constructs.

Both entries retain half-open original-byte spans for nodes and names and
preserve numeric spellings, including underscores. Only digits count toward
the literal bound. [Separator and suffix rules](../tooling/authoring-tools.md#numeric-separators)
Both enforce UTF-8, source-byte, literal-digit, delimiter, syntax-depth, duration
and output limits and reject an initial byte-order mark at line 1, column 1.
Both skip `//` comments. Only the surface entry skips nested `/* ... */` comments,
subject to the nesting limit.

## Required syntax

`machine`, `hardware`, `state`, `register`, `transition`, `rule`, `next`,
`schedule` and `cycle` can name parameters, locals, expressions and members.
`when` is reserved for guards. In a hardware update, `next` precedes a storage
name with optional field and index projections.
The surface parser recognizes `loop` and `recur` contextually in
[ownership loops](#ownership-loops) and `calc` before a
[calculation block](#assertions-and-calculations).

`import Storage.Blocks as Blocks;` aliases a module namespace.
`import Storage.Blocks { Block, Empty as Free };` selects public names and
permits per-name aliases. The selection list is nonempty and accepts a trailing
comma. Aliases are located identifiers. [Import scope](first-release.md#modules-and-packages)

Grammar actions construct located syntax. Consumers check meaning and well-formedness.

| Area | Syntax acceptance |
| --- | --- |
| Modules and abstraction | Qualified module names, imports, aliases, namespaces, `public`, `private` and `internal` declarations, typed constants, interfaces and implementations, abstract signatures and definitions |
| Data and dependency | Records, tagged unions, nominal `distinct` wrappers, fields, constructors, named views, generic types and applications, typed ghost indices, region and capture parameters, grade parameters and annotations |
| Types and resources | Qualified and applied types, ownership, shared/exclusive loans and place-named lifetimes, ghost/tracked/scoped modifiers, function types with captures and effects, dependent binders and universe syntax |
| Contracts | Optionally named `requires`, `ensures`, `restores` and `invariant` clauses, effects (including negative `!` prohibitions and `canceled by` effect sets), selective invariant opening (`open (ref target) lifts Clause, ... { ... }`), and decreasing measures. `where T : IBound` constrains a generic type parameter. `old` and `final` are ordinary calls. |
| Expressions | Literal spellings (including multi-quote raw strings and interpolated format templates) and representation suffixes, qualified access, nested calls, indexing and ranges, explicit-placeholder pipelines (`\|>`, `$`), unary/arithmetic/comparison/logical operators, implication, pattern tests, explicit generic application, tuples, lambdas and named holes |
| Control | Immutable/mutable and typed locals, required-static local constants, scoped `using` disposal (`using let \| var h = init;`), local effect confinement blocks (`effect (...) { ... }`), assignments, blocks, returns, if/else, bounded-loop syntax, exhaustive-match syntax, break/continue and explicit propagation |
| Grades | Domain carrier/zero/one/add/mul/admits/interpret/laws declarations and parameter use grades |
| Effects and tasks | Effect operations and resumption bounds, deep/shallow handlers, return/operation clauses, resume/dispose/rehandle, async functions, structured task scopes (`scope (...) { ... }`)/spawn/await/commit and on-cancel cleanup |
| Mathematical proofs | Definitions, theorems and lemmas, `proof` blocks, `proof by` expressions, assertions and `calc` steps with optional `by` justifications, quantifiers, inductive and coinductive declarations, constructors, universes and typed holes |
| Architecture and hardware | Machine/hardware containers, state/register declarations, transitions/rules, guards, next-state assignments and explicit schedules/cycles |

Declarations are type-first and containers and loop bodies use braces.
Generic expressions such as `F<T>(arguments)` and `Foo<T>.Bar` follow the
[token-only angle-argument rule](#bindings-match-arms-and-generic-calls).
Each nested argument list closes with one `>`. Arguments can be values or
lifetimes. Parenthesize relational value arguments and use named shift operations.
Parenthesize callable return types that are themselves callable. Lambdas and
quantifiers use `=>`, and quantifiers require typed binders. Function types use
`->`. End a bare assertion or an expression justification with a semicolon,
as in `assert P;` or `assert P by e;`. A block justification ends at its
closing brace. Architecture and hardware consumers must supply transition or
circuit interpretations.

Bounded, token-only lookahead distinguishes type-first local and callback
annotations (qualified, applied or parenthesized type followed by a binder)
from expressions. It preserves lexeme positions and pure-entry tokenization.

`Type<u>` names a universe-indexed type.
`rehandle` shares the body and clause syntax of `handle`.
Inductive and coinductive constructors omit `()` when nullary and can specify
result indices with `: TYPE`, as in `Nil : Vec<T, 0>;`.

```hf
module Syntax.Examples;
universe u;
public definition Nat Twice(Nat x) => x + x;
public Nat Increment(Nat x)
    requires x > 0
    ensures result > x
    => x + 1;
public inductive Natural { Zero; Succ(Natural predecessor); }
public coinductive Stream<T> { More(T head, Stream<T> tail); }
public lemma Reflexive(Nat n)
    ensures n == n
    proof { assert n == n; }
public theorem Witness() ensures exists (Nat n) => n == 0;
public machine Counter invariant Bounded: value <= 10 {
    state u8 value = 0;
    transition Step() when (value < 10) { next value = value + 1; }
}
public hardware RegisterCounter {
    register u64 count = 0;
    rule Tick() when (count < 10) { next count = count + 1; }
    schedule Main { Tick; }
    cycle 1;
}
```

`Reflexive` includes its proof. The declaration of `Witness` gives only a
statement, so parsing it supplies no proof. The finite-state checker can
explore `Counter` from zero through ten. The
[whole-file fixture](../../tools/tests/fixtures/surface.hf) combines dependent
data, contracts, loans and task cleanup. Independent fixtures cover every row.

<a id="acceptance-and-evidence"></a>

## Syntax and fixtures

### Finite-state machines

Use `machine` with one or more named `invariant Label: EXPR` or
`always Label: EXPR` clauses before its body for a finite model. Here
`always` is contextual. It introduces a contract with role `always`, a located
name and a Boolean value that may use `old(field)`.
Declare each `state` with a type and initializer. A `transition` has a name, an
empty parameter list, an optional parenthesized `when` guard, and a block of
`next` assignments. The arena example models cancellation with a live grant,
quiescence, release before reissue, and a late completion across two generations.
[Arena lifecycle source](../../examples/arena_lifecycle.hf) ·
[State and transition semantics](reference.md#finite-state-model-checking)

### Composable type and resource syntax

These forms serve both the [graded foundation](../extensions/graded-foundation.md#functions-and-application)
and [borrow rules](core-design.md#loans-and-control-flow).

- Callable types use the declaration parameter telescope, including optional
  names, grades and nested ownership modifiers (`Fn(Nat n, byte x @ q) -> Vec<byte, n>`).
  Located `parameter` nodes carry `name`, `type` and `grade`. Omitted names
  are null. Lambdas also accept use grades (`(byte x @ q) => x`). The checker
  infers type-use demands.
- `Unit` has value `()`. Products such as `(T, U)` and `(x, y)` may nest and
  need at least two components. Single-component parentheses group. Unit nodes
  are `type`, `unit` and `unit_pattern`, and product nodes are `tuple_type`,
  `tuple` and `tuple_pattern`. Use `(owner, receipt) => ...` in a match and
  `let (owner, receipt) = value;` or `var` for an explicit local pattern.
  `_` is a `wildcard_pattern` whose discard permission requires elaboration.
  In generic arguments, parentheses alone denote a value expression. Prefix
  structural types with `type`, as in `Result<type (owned Packet, tracked Receipt), Error>`.
  The prefix works with other type forms and is optional for `Result<Unit, Error>`.
- Parametric aliases use the generic telescope, as in
  `alias Callback<grade q : NatExact> = Fn(byte x @ q) -> byte;`.
  Dependent records supply pairs and indexed unions supply outcome-dependent
  resources. `Box`, `Result`, `Option`, cells, guards and protocol tokens
  use ordinary library types and operations without implicit disposal.

Compose these forms with place-named loans, captures, restoration, nested
reborrows, typestate, dynamic-borrow conflicts and cleanup. Independent AST
assertions distinguish parameters from dependent result indices, check grade
binding and preserve nested pattern/type roles and original byte spans. Reject
incomplete binders or grades, malformed products or patterns and nesting
exhaustion. Leave duplication, tracked-token loss, stale snapshots and loans
across suspension to semantic checking.

### Dependent elimination and library interfaces

The foundation's [dependent elimination](../extensions/graded-foundation.md#dependent-data-and-elimination)
uses the existing record, union and pattern forms. A nonempty expression match
has comma-separated expression arms, with one optional trailing comma, under
the [match arm grammar](#bindings-match-arms-and-generic-calls):

```hf
definition Vec<byte, packet.Length> Contents(Packed<byte> packet) =>
    match (packet) as whole : Vec<byte, whole.Length> {
        Packed(length, bytes) => bytes,
    };
```

Both match forms accept `as NAME : TYPE`, binding the scrutinee in the motive.
The located `match_motive` has `name` and `type`. An omitted `motive` is null.
The checker handles branch substitution and resource compatibility.

Expression matches use `match_expression` and `expression_case` with
`pattern`, optional `guard` and `value`. They work with calls, operators,
lambdas, proofs and nested matches. Statement matches emit a `match` node
with one `case` node per arm. Write `PATTERN [when EXPR] =>` followed by a
statement or block. Guards use
`s_contract_expression` and require `bool` without loan mutation. A guarded
arm contributes neither to exhaustiveness nor to coverage of later arms.

Fields and record or constructor parameters accept `@ GRADE` before any
initializer and store null for an omitted `grade`. Records can represent
graded boxes and retained callback environments.

Implementations use the declaration `generics` and `contracts` nodes, as in
`impl<T, grade q : NatExact> Box<T, q> : IDup where T : IRepeatable<q> { ... }`.
Elaboration checks generic binding, coherence and laws. Parenthesize a callable
target to delimit its effects, as in
`impl (Fn() -> Nat ~> Read) : ICallable requires Law() { ... }`.

### Generic interface constraints

Give each constrained parameter a `where` clause, as in
`where T : ISized, IOrdered where U : ISized`. Bounds name interfaces, optionally
qualified, without a final comma. The parameter supplies `This` and `<...>`
instantiates remaining types, grades or indices. Use `requires` for preconditions.
A located `type_constraint` in `contracts` stores a located `parameter` and
nonempty `bounds` array. [Binding and witness resolution](first-release.md#interface-constraints-and-dispatch)

### Callable types and contracts

Use `~>` after a signature to introduce its effect bound. A declaration takes
comma-separated entries, as in `~> reads(src), writes(dst)`. Use `~> none` for
an explicit empty bound. Eligible helpers can omit the clause and let the
checker infer their effects. [Package effect contracts](first-release.md#package-effect-contracts)

A callable type puts `~>` after its result and optional captures. Write one
effect as `Fn() -> Nat ~> Read` and group several as `Fn() -> Nat ~> (Read, Log)`.
The parentheses keep commas in the effect list distinct from the surrounding
parameter or type arguments. `Fn() -> Unit` takes no arguments.
`Fn(Unit) -> Unit` takes one, whose value is `()`.

`effect Name { ... }` declares a family of operations. With an equals sign,
`effect Name = ...;` names a reusable set. Inside a function,
`effect (!RawIO) { ... }` confines the enclosed code. In a generic parameter
list, `effect E` binds an effect parameter. The plural spelling `effects` is
reserved so an old set declaration cannot be mistaken for a field declaration.
[Named sets and confinement](../effect-system/index.md#name-and-confine-effects)

Callable types reuse the telescope and put optional contracts after the effect bound.

```hf
alias Update<T> = Fn<region 'loan>(scoped ref<'loan> T value) -> Unit
    with { requires Valid(value); restores Valid(value); };
```

Each declaration contract in `with` ends in a semicolon. This delimiter
distinguishes callback and enclosing contracts without name resolution.
`function_type` stores `generics` and `contracts`, empty when omitted.
Elaboration checks binders, loan ancestry, escape, invocation and disposal.

Independent fixtures distinguish motive and branch binders and check dependent
indices, field grades, local regions, contract ownership and original UTF-8
byte spans. Include malformed neighbors and syntax-valid incompatible branches,
escaping loans and incorrect grade or resource use.

### Resource contracts and lexical handler capabilities

Effect operations put declaration contracts after any resumption bound and
before the semicolon. An `effect_operation` stores reply type, parameter grades,
resumption allowance and resource transitions separately. Its `contracts` array
is empty when omitted.

```hf
effect Exchange<T> {
    owned T Replace(owned T replacement @ NatExact(1)) resumes(0..1)
        requires Ready: Available(replacement)
        ensures Handoff: Returned(result)
        restores WriteBack: Closed(result)
        ~> writes(Storage);
}
```

Record, interface, machine and hardware declarations store their own
`contracts` between the generic telescope and opening brace, as in
`interface IRepeatable<grade q : NatExact> requires Admits(This, q) { ... }` and
`record LocalCell<T> invariant Closed(this) { ... }`. Interface and module
callable signatures use bodyless functions
(`T Read() requires Readable(this) ensures Stable(result);`). Interface laws
use bodyless `lemma` or `theorem` declarations
(`lemma ReadLaw(Handle target) ensures Owns(target);`). Lemmas and theorems
place `requires`, `decreases` and any `where` before one or more `ensures` in
`contracts`. End with `proof { ... }` for a proof block, `proof by e;` for a
single postcondition, or `;` for a statement alone. The surface reserves `trait`, `operation`,
`handle`, `open` and `lifts`. In the pure entry, `trait`, `operation`,
`open` and `lifts` are identifiers.

After `requires`, `ensures`, `restores` or `invariant`, an optional unqualified
identifier followed by `:` names the clause. This adds a located `name` to its
`contract`. The `value` span begins at the predicate. Unnamed clauses omit
the `name` field. The same rule applies to theorem and lemma preconditions
and postconditions. [Checking and identity](reference.md#contracts)

`invariant InitializedPrefix: LivePrefix(this.slots, 0usize, this.length)`
names a conjunct that can be opened during an update.
`open (ref this) lifts InitializedPrefix, VacantSuffix { ... }` temporarily
opens a nonempty list of named conjuncts and permits a trailing comma.
The `open_invariant` node holds `resources`, located identifiers in `lifts`
and a `body`. The structured task `scope (...) { ... }` node holds only
`resources` and `body`. Elaboration checks preservation, conjunct
independence, grade laws and operation effects.

`handle (body()) as chosen { ... }` names a lexical perform capability.
`as NAME` also follows the expression in `handle shallow` and `rehandle`.
The `handle` or `rehandle` node stores the located name in `capability` or null
when omitted. `chosen.Choose()` uses ordinary call/member syntax.

The capability scopes over the handled expression only. Nesting, shadowing,
outer forwarding and rehandling preserve distinct syntax identities.
Checking resolves binding, frame identity, escape, resumption, capture across
open invariants, `Dup`, `Dispose` and restoration.
[Handler lookup rules](../extensions/handlers-async.md#handler-lookup-capture-and-return)

Independent fixtures must assert operation/container/member contract ownership,
named and unnamed predicates, selective `open (...) lifts ...` clause
lists (including trailing commas) beside task `scope` blocks,
dependent reply indices, parameter-grade and resumption-bound attachment, named
and unnamed handler associations, and original UTF-8 byte spans. Compose these
forms with loans, guarded updates, two-step bulk relocation (`CopyRepresentation`
and `TransferType`), indexed outcomes, shallow rehandling and explicit
disposal. Refuse incomplete contract expressions, malformed named clauses
(`invariant : expr`, `requires Clause:`), named `decreases` measures,
empty or malformed `lifts` lists (`lifts {}`, `lifts , Clause`, `lifts A,, B`),
`open` without `lifts`, `scope (...) lifts ...`, `open` or `lifts` used as a
surface identifier, and incomplete capability binders without
publishing an AST. Syntactically valid violations of capability scope or resource
rules must still parse.

### Type-valued computations and uniform library laws

Type parameters may state a kind using the existing type syntax:
`Box<T : Type<u>, grade q : NatExact>`. A type-mode `generic_parameter`
keeps its `type` field null for a bare binder and records the kind when supplied.
Associated types likewise accept an optional `: TYPE` kind before contracts and
their optional definition; `associated_type.kind_annotation` is null when absent.
Universe formation, conversion and dependent substitution remain checking duties.
Parenthesize a callable kind so its effects stay distinct from declaration contracts.

Explicit `type TYPE` expressions inject structural types into ordinary definitions,
calls and dependent matches. A `type_expression` has a `type` field containing the
located type node. For example, an ordinary type family can return
`match (flag) { true => type (T, T), false => type Unit, }`.
Like lambdas and quantifiers, these forms occupy a complete expression; group them
when used as operator operands. Parenthesize a callable payload, as in
`type (Fn(T value) -> T ~> Read)`, to delimit its effects.
This reuses callable, product and library types
instead of introducing separate type-level function or box primitives.
Bare Boolean, string, character and named-hole generic arguments use their existing
expression nodes, alongside numbers, lifetimes and parenthesized expressions.
Named arguments remain unresolved syntax; this introduces no stable-value judgment.

A callable value may reuse the complete callable type before `=>`:

```hf
FnOnce<region 'loan>(scoped ref<'loan> T value @ NatExact(1)) -> T
    captures Environment ~> Read
    with { requires Open(value); restores Closed(value); }
    => Read(in value)
```

The `typed_lambda` node contains `signature` (the existing `function_type`) and
`body`; its parameters, grades, local regions, captures, effects and contracts
therefore have the same syntax as a callable annotation. Existing inferred lambdas
retain their current nodes. Naming parameters, capture completeness, repeatability,
loan escape and per-call resource transitions require elaboration.

Union, inductive and coinductive declarations accept ordinary declaration contracts
between their generic telescope and body. Constructors accept them after the
optional result type. Pure `definition` declarations accept them after their parameter telescope and before `=>`. Associated types accept them before an optional `=` definition.
Each of these nodes exposes a `contracts` array, empty when omitted. Thus domain
laws, graded storage, indexed outcomes and type families share the existing
contract language; their laws do not acquire parser authority.
Effects following a bare callable constructor result still belong to that callable;
parenthesize the result to attach an effects contract to the constructor itself.

Independent fixtures must compose kinded binders, type-valued matches, explicit
callable signatures, scoped loans and graded library resources. Assert contract
ownership, signature/body roles, dependent indices, literal spellings and original
UTF-8 byte spans. Refuse incomplete kinds, type expressions, callable signatures
and contracts without an AST; syntax-valid erasure, ownership and grade violations
must still parse.

### Local grades, domain members and disposal clauses

Local value bindings reuse the parameter and field use-grade annotation:
`let value @ q = Make();`, `let T value @ q = Make();` and
`var T value @ q = Make();` (bare `T value @ q = Make();` without `let` or `var`
is refused as syntax). The `let` and `var` nodes
expose a nullable `grade` field alongside `type` and `value`. Both inferred and
explicitly typed bindings accept the same grade expression. Product-pattern
bindings retain their existing form; component modalities belong in their data
types. Checking the binding's allowance, evaluation effects and subsequent uses
remains subject to the [graded foundation](../extensions/graded-foundation.md#functions-and-application).
In particular, zero demand does not erase an effectful initializer.

Named function or method parameters supply call-site argument labels directly
from their declared parameter names (`Nat offset` allows `Read(offset: 3)` or
`Read(3)`). Parameter names in one telescope must be distinct. An interface
supplies the parameter names used as caller labels (`impl` declarations may
choose their own local parameter names without breaking interface callers).

The domain roles `carrier`, `zero`, `one`, `add`, `mul`, `admits`, `interpret`
and `laws` introduce entries inside a domain. In value positions they are ordinary
identifiers, including parameter names and member names after a dot. Ordinary paths, type paths
and member expressions can therefore refer to a domain dictionary without new
operator or projection primitives:

```hf
definition NatExact.carrier AddZero(NatExact.carrier value) =>
    NatExact.add(value, NatExact.zero);
```

These names preserve the existing located path/member AST forms. For example, `definition Nat add(Nat zero, Nat one) => zero + one;` uses three role names as ordinary values.
Domains also reuse the existing generic telescope and declaration contracts,
for example `domain Product<A : GradeDomain, B : GradeDomain>
requires Compatible(A, B) { carrier (A.carrier, B.carrier); ... }`.
Their `generics` and `contracts` arrays are empty when omitted. Compatible product
domains therefore need no separate grammar primitive or assumed algebraic law.

Handlers accept an explicit disposal clause, using the same expression or block
body as their operation and return clauses:

```hf
handle (Run()) as chosen {
    Choose() with k => resume k(true),
    return value => value,
    dispose reason => { Cleanup(reason); return (); },
}
```

A `disposal_clause` has a located `name` for the disposal-reason binder and a
`body`. It composes with deep/shallow handlers and rehandlers, sharing their
comma-delimited clause list. The [handler lifecycle](../extensions/handlers-async.md#handler-lookup-capture-and-return)
owns its intended resource context and lexical restrictions: the handler's own
perform capability is absent in its clauses. A disposal clause describes the
declared disposal graph; capture and ordinary return do not invoke it. Parsing neither
invokes cleanup nor supplies a resource-restoration proof; duplicate clauses,
unbound capabilities and invalid disposal bodies still parse as semantic errors.
The existing `dispose continuation` computation retains its separate syntax.

Annotation lookahead must accept callable types inside generic local and lambda
annotations, including nested results, loan modifiers, grades and effects.
Arrows in these types must not close generic argument lists. Independent fixtures
must distinguish local allowance, initializer and lambda-parameter grades, domain
member/path spans, and operation/return/disposal clause ownership. Include nested
handlers, syntax-valid resource violations, malformed neighboring spellings and
bounded-lookahead exhaustion.

### Computed types and uniform elimination

The stable type-valued computations of the [graded foundation](../extensions/graded-foundation.md#stable-telescope-and-dependency-bookkeeping)
can appear wherever a type is expected, through `type[EXPR]`. A `computed_type`
node stores the ordinary expression in its `value` field. This delimited form
reuses calls, dependent matches, local indices and library operations:

```hf
definition Type<u> Select<T : Type<u>>(bool pair) =>
    match (pair) { true => type (T, T), false => type T, };
alias Selected<T : Type<u>, ghost bool pair> requires Stable(pair) =
    type[Select<T>(pair)];
type[Select<T>(pair)] Read<T : Type<u>>(bool pair);
```

Computed types also work directly as generic arguments, as in
`Box<type[Select<T>(flag)]>`, and in fields, parameters, callable signatures,
local annotations and lambda annotations. The existing `type TYPE` expression
injects structural types into values; `type[EXPR]` uses a type-valued expression
as a type. The checker establishes stability, purity, universe formation,
conversion, erasure, and resource availability. Effectful or ill-kinded type
expressions can still parse.

Aliases accept existing declaration contracts after their generic telescope and
before `=`. Effect families accept them before their opening brace. Their
`contracts` arrays are empty when omitted and distinct from operation or callable
contracts. Grade-domain laws, capture requirements and family invariants therefore
reuse the same contract language as records and other library definitions.

An empty sum's value eliminator uses `match (impossible) as whole : T {}`.
Its `match_expression` node has an empty `cases` array and the existing optional
motive. Like lambdas and type injection, an empty value match occupies a complete
expression; group it when applying operators or postfix operations. A semicolon
distinguishes an empty-match expression statement from the retained bare empty
statement match. Nonempty expression matches use the comma-separated arms above.
Whether the scrutinee has an empty type and which resources can
reach that branch are checking obligations; syntax supplies no inhabitant or
proof. String and character literal patterns reuse their lexical spelling in
`string_pattern` and `character_pattern` nodes, with the same `value` field as
their expression literals; they introduce no decoding or equality operation.

Independent fixtures must compose computed types with kinded parameters,
dependent results, scoped loans, local grades and callable contracts. Assert
expression/type roles, alias/family/member contract ownership, empty-match motive
and statement/expression boundaries, literal pattern spellings and original UTF-8 byte spans.
Include malformed neighbors, bounded nesting and syntactically valid semantic errors.

### Shared operators and local elimination

Parenthesized symbolic arithmetic, bitwise, comparison, and Boolean operators
are ordinary expression atoms. Unary `!` and `~` also accept this form.
Examples include `(+)`, `(%)`, `(&)`, `(==>)` and `(!)`. A located `operator`
node retains its located `name`; its span includes parentheses while the name's
span covers only the symbol. Unary and binary uses share `(-)`, `(*)` and `(&)`;
elaboration determines the selected operation and arity under the pointer/loan
rules below and applies the [natural arithmetic boundary](../tooling/elaboration-prototype.md#natural-arithmetic).
Operator values compose with calls,
members, generic application, tuples, lambdas, computed types and ordinary
declaration contracts. Grade-domain entries use these same expressions, including
their existing `(+)` and `(*)` spellings, without a separate domain-value grammar.
Assignment, range, propagation and keyword computations are not operator values.

Local elimination reuses constructor and recursive patterns:
`let Some(value) = optional;` and
`var Ready((owner, receipt)) = outcome;`. Qualified constructors are
accepted. A single parenthesized pattern groups
it, producing `group_pattern` with a `pattern` child; products still require at
least two components. Grouping works in local elimination, match arms and pattern
tests. Local pattern bindings retain `let_pattern`/`var_pattern` with `pattern`
and `value` fields. A bare lowercase local name retains the existing inferred binding form;
a local nullary constructor pattern uses a qualified uppercase path, as in `let Result.Empty = outcome;`.
Union and inductive constructor declarations start with an uppercase letter.
An unqualified name starting with a lowercase letter or `_` binds, except for
the wildcard `_`. A final segment starting with an uppercase letter identifies
a constructor. Write a nullary case such as `None` without parentheses in a
pattern. Component grades remain in their data types. Refutability, constructor arity,
exhaustiveness, ownership and resource disposal are elaboration obligations, so
syntactically valid mistakes still parse.

The grammar shares operator productions between binary expressions and operator
values, and shares recursive type-modifier construction across ordinary,
callable, generic and local-annotation types. Preserve precedence, associativity,
contract ownership, every child in syntax-depth accounting and the pure entry's
schema. Independent fixtures must assert operator and nested pattern roles,
original UTF-8 byte spans, higher-order application and domain compatibility;
exercise every operator spelling and malformed neighboring forms, syntax-valid
resource mistakes and nesting limits.

Typed local initializers share fields and children across contexts. The
enclosing statement or expression binding supplies the node kind and span.
Local annotations use lexical disambiguation, and literal patterns have their
own node kinds. The [native fixtures](#native-qualification) cover these roles
alongside nested types, generic binders, quantifiers, and lambda boundaries.

#### Pattern test scope

A successful `e is P` introduces `P`'s bindings on its true path. In `L && R`,
the right operand runs only if the left is true and sees its true-path bindings.
When both operands succeed, the conjunction carries the bindings from both.
Parentheses preserve this flow. An `if` condition makes its true-path bindings
visible only in the `then` branch. A direct pattern guard refines the scrutinee
to the pattern in `then` and to its complement in `else`.

In `A ==> B`, check `B` with the bindings available on `A`'s true path, just
as in the `then` branch of `if (A) B else true`. For Boolean implication, a
false antecedent yields `true` without evaluating `B`. Thus in
`ensures result is Ok(slot) ==> slot == expected`, `slot` is in scope throughout
the consequent. A conjunction in the antecedent can introduce more bindings,
as in `(left is Some(x) && right is Some(y)) ==> x == y`.

Only a direct `is` test, grouping and `&&` forward bindings to a containing
guard's true path. In particular, `||` carries no new bindings between its
operands or out to a containing guard. An implication exports no bindings to a
surrounding expression or branch. Names already in scope remain visible inside
nested expressions, so `item is Some(n) ==> (n == 0 || n >= limit)` can use `n`
in both disjuncts. For independently well-scoped Boolean operands, `!A || B`
gives the same truth value as `A ==> B`. Resolve names using the authored
operator before applying the Boolean identity.

#### Quantifier guards

Both `forall` and `exists` accept an optional `when` after the parameter
list. The parameters are in scope in the guard and the body. Check the body
assuming the guard succeeded, including any bindings introduced on its
[true path](#pattern-test-scope).

For example, `ensures (forall (usize i) when 0 < i && i < items.Length => items[i - 1] <= items[i])`
states that each adjacent pair is ordered. For a property of the elements
alone, write `ensures items.Model.All(item => Valid(item))`.
[Sequence models](first-release.md#sequence-models-and-iteration)

A guarded `forall` holds if every value selected by the guard satisfies
the body. It is true when the guard selects no values. A guarded `exists`
requires a witness satisfying both the guard and the body, so it is false
when the guard selects no values. For example,
`assert exists (Nat n) when n < 3 => n == 2 by witness(2);`.

### Expression-local bindings

An ordinary expression may bind a shared subexpression with
`let NAME = EXPR in EXPR`, including the existing optional type and use-grade
annotations. Recursive local patterns use the same constructor/product/group
forms as statement elimination. For example, a type family can compute
`let chosen = Select(flag) in chosen`; a computed type can use
`type[let chosen = Select(flag) in chosen]`. A contract or match arm can bind a
library result without a new type-family, borrow or protocol primitive.

A located `let_expression` contains a `binding` (the existing `let` or
`let_pattern` node) and a `body`. The binding covers `let` through its initializer;
the outer node includes the body. The binder's scope is the body, not the
initializer; name resolution, refutability, grades, effects and resource disposal
remain checking obligations. Bindings associate to the right and occupy a full
expression, like lambdas and quantifiers. Group them for postfix/operator use.
Statement bindings end in a semicolon. Expression-local bindings belong to the
surface entry point.

Independent fixtures must compose nested bindings with dependent types, callable
contracts, grades, constructor patterns, matches and lambdas; distinguish
initializer/body and binder scopes in the AST and preserve UTF-8 byte spans.
Refuse missing initializers, delimiters and bodies; keep syntax-valid resource
errors accepted. Preserve nesting limits, strict conflict-free generation and
every existing surface and pure qualification case.

### Explicit values, loans and absence

The parser records explicit parameter modes and absence cases. Elaboration
checks conversions, exhaustiveness, and authority.
[Language exclusions](../assurance/verification-strategy.md#permanent-language-exclusions)

Ordinary type-first parameters pass values. The surface entry parses `in`,
`ref` and `out` as `modified_type` nodes in types and `unary` nodes in
expressions, with an optional place-named lifetime on the type. The pure
entry diagnoses loan modes as unsupported. Prefix `*` dereferences and prefix
`&` derives an address or loan. Multiplication, bitwise conjunction, and
parenthesized operator values use distinct AST forms. Prefixes associate right.
Postfix indexing and calls bind
more tightly. Pointer arithmetic uses the existing additive and indexing forms.
Named library types carry pointer representations; no C declarator or `T*` type
suffix is introduced. `->` remains a function-type arrow.

Member calls retain ordinary member/call syntax. The
[receiver rule](core-design.md#two-phase-receiver-borrows) supplies
the selected declaration's receiver loan, including a named view such as
`ref this.Tail`; other arguments retain explicit loan modifiers. Resolution,
once-only receiver evaluation, argument order and overlap remain semantic
obligations. A call rejected for an overlapping argument or an ineligible receiver
still parses; the parser neither chooses a view nor delays a loan.

`let` and `var` locals have distinct AST roles. A nonconstant local with a type
annotation starts with `let T` or `var T`. `Option<T>`, `Some(value)`, `None`
and their constructor patterns use ordinary library syntax. The surface entry
rejects bare `null`, `T?` annotations, null-forgiving postfix `!`, `??` and `?.`.
Postfix `?` denotes explicit propagation. Prefix `?name` denotes a named hole.
Propagation followed by member access uses `(Read()?).Value`.
The contiguous spelling `Read()?.Value` is refused with a diagnostic explaining
that `?` is early-return propagation rather than C# null-conditional `?.` and
offering `(Read()?).Value` (to propagate) or a `match` skeleton (to handle
locally) under the [assist-don't-coerce tooling](../tooling/authoring-tools.md#compiler-verified-assist-dont-coerce-tooling).
The parser still accepts incomplete option matches, immutable writes, mistyped
arithmetic, missing/mismatched loan modifiers and forbidden sharing as located
syntax for the semantic consumer to report the appropriate obligation.

Use the symbol families consistently:

| Symbols | Syntax roles |
| --- | --- |
| `(...)` | Calls, parameter telescopes, grouping, products and parenthesized operator values; grammar context fixes the role |
| `{...}` | Declaration/statement/proof bodies, match arms, handler clauses and explicitly introduced callable contracts |
| `[...]` | Indexing; `type[...]` explicitly introduces a computed type |
| `<...>` | Generic parameters and arguments. Expression `<...>` follows the [token-only rule](#bindings-match-arms-and-generic-calls). |
| `->`, `=>`, `==>`, `<==>` | Callable result, lambda/operation/quantifier/match/handler body, implication and equivalence respectively |
| `\|`, `\|\|`, `&`, `&&`, `^`, `~` | Bitwise and Boolean operators with separate fixed precedence; prefix `&` derives an address/loan |
| `*`, `+`, `-` | Multiplication and additive operators; prefix `*` dereferences a pointer and prefix `-` negates |
| `@`, `'place`, `?`, `?name` | Use grade, lifetime identity, propagation and named hole respectively |
| `\|>`, `$` | Explicit-placeholder pipeline operator (weaker than range/bitwise/arithmetic, tighter than comparisons/`is`) and LHS placeholder |

Independent fixtures must check default/explicit binding roles, nested
`Option<Option<T>>` and exhaustive constructor matches, value/`in`/`ref`/`out`/
`owned` signatures and arguments, `out` lifetime annotations, unary versus binary
`*`/`&`, pointer arithmetic/indexing, operator values and original UTF-8 spans.
Refuse malformed adjacent forms, C pointer declarators, nullable/null-forgiving
spellings, missing unary operands and non-monotonic or `!=` chained comparisons.
Keep semantically invalid neighbors as positive syntax fixtures, including
partial matches, implicit conversion attempts, immutable reassignment and
overlapping/shared-mutation attempts. Their acceptance is no semantic verdict.

### Concise authoring syntax

- **Unit.** The type is `Unit` and the value and pattern are `()`. A
  `Unit`-returning block function can omit the final `return ();`.
- **Receiver name.** Declarations, contracts, views, captures, and lifetimes
  can refer to the receiver as `this`, as in `ref this.Tail` and `'this.text`.
  Access follows the [receiver rule](core-design.md#two-phase-receiver-borrows).
- **Range loops.** `foreach (let index in lower..upper) { ... }` binds an
  immutable index over the half-open range. It accepts the ordinary loop
  contracts. [Loop and exit rules](core-design.md#loans-and-control-flow)
- **Labeled calls.** Write a positional prefix followed by labeled arguments
  in declaration order, as in
  `Copy(in source, target: ref destination, count: length)`. Each label must
  name the next parameter. An unnamed parameter accepts positional arguments
  only. Each `argument` node contains a nullable `label` and a `value`.
  Both pure routes and mathematical elaboration validate labels. Either
  spelling evaluates arguments once, left to right, under the same loan,
  grade, dependency, capture, effect, and exit rules.
- **Output locals.** `out var name` produces an `out_variable` node spanning
  both keywords and the binder. The mathematical elaborator accepts it,
  including after a label, in a standalone `Unit` call with a checked output.
  Each name must be fresh in the environment and within the call. The new
  names enter scope together after the call and last until block exit.
- **Inferred lambda parameters.** `value => value + 1`,
  `(value) => value + 1`, and `(left, right) => left + right` omit parameter
  types. The `lambda_parameter` node records a null annotation. Elaboration
  uses the expected type or reports an unresolved parameter type.
- **Expression function bodies.** `Nat F(Nat x) requires x > 0 => x;`
  has an `expression_body` spanning the arrow through the semicolon. It
  checks like a single return under the same effect and resource rules.
- **Compound assignment.** `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=` and
  `^=` are single tokens. A statement such as `flags |= mask;` retains
  its target, located operator and right operand in an `assignment` node.
  Assignment cannot appear in an expression or serve as an operator value.
  [Assignment semantics](reference.md#statements-and-control-flow)
- **Contract expressions.** Parenthesize an outer lambda, quantifier,
  expression-local binding, or type value in an ordinary contract clause,
  for example `requires (forall (Nat n) => Valid(n))`. This distinguishes
  the inner arrow from a function body. Nested forms such as
  `requires items.Model.All(x => x > 0)` need no extra parentheses.
  Theorem and lemma clauses accept outer quantifiers directly.
- **Trailing commas.** Nonempty parameter, argument, generic, callable,
  constructor and constructor pattern lists permit one trailing comma.
  The same rule applies to tuple types and values, [ownership loop](#ownership-loops)
  bindings and local `effect (...)` lists. A tuple needs at least two
  elements. `(x)` groups one expression and `(x,)` is invalid.
- **Tuple destructuring.** Omit the trailing comma when the pattern's
  parentheses share a line. Include it when they are on different lines.
  The parser checks each pair independently in bindings, `match` arms and
  `is` tests. A line break inside a comment or literal counts. Wrapping
  the expression after `=` has no effect on the pattern.
- **Pattern bindings.** Token shape separates
  [bindings and constructors](#shared-operators-and-local-elimination).
  `== EXPR` makes a `pin_pattern` whose expression has bitwise-or precedence.
  It is available in `match`, `is`, and `let` or `var` guards with `else`.
  The comparison uses the outer environment, without sibling pattern
  bindings or mutation. `Pattern as name` forms a left-associative
  `as_pattern` with an unqualified lowercase or underscore-prefixed
  non-wildcard binder and an optional `@ grade`.
- **Comparison chains.** `0 <= i < len`, `hi >= mid > lo`, and `a == b == c`
  produce a `comparison_chain` with `operands` and `operators`. A single
  comparison stays `binary`. Chains reject `!=` and direction changes.
- **Nominal wrappers.** `distinct Name<...> = TYPE` accepts record-style
  invariant clauses and a semicolon or member body. It emits a `distinct`
  node. [Wrapper semantics](reference.md#declarations)
- **Pipelines.** `lhs |> rhs` is left-associative and binds `$` within its
  right operand. It binds more tightly than comparisons and `is`, and
  more loosely than ranges and bitwise or arithmetic operators. The AST
  uses `pipe` and `pipe_placeholder`. Unary `move $` and `in $` retain
  their ordinary roles.
- **Scoped disposal.** `using let h = init;` or `using var h = init;`
  emits a `using` node containing the local binding. The declaration can
  include the ordinary type and grade annotations. Its scope is the
  remainder of the enclosing block.
  [Disposal rules](reference.md#statements-and-control-flow)

Qualification compares labeled and positional calls with dependent parameters,
callable values, generic arguments, shadowing, and loans. It checks chained
comparisons for single evaluation of reached operands and compares expression
bodies with single-return blocks modulo source provenance. Exercise malformed
labels, mixed-direction chains, loop exits, rebinding versus loan writes, and
lambdas that need an expected type, including graded loan callbacks.
[Editor hints](../tooling/lsp-prototype.md#authoring-hints)

<a id="familiar-authoring-migration"></a>

### Bindings, match arms, and generic calls

Local bindings use `let [T] name = value;` or `var [T] name = value;`.
Both pure routes accept typed immutable `Nat` and `bool` locals, whose
schema-1 `type` field is null when omitted. An annotation must match the
initializer. The formatter preserves the authored form.

In these [tuple bindings](#concise-authoring-syntax), only the outer
pattern in the second binding spans multiple lines.

```hf
let (count, ready) = status;
let (
    owner,
    (receipt, token),
) = package;
```

Match arms begin with `Pattern [when EXPR] =>`. In an expression match,
separate the arm values with commas and optionally add a trailing comma.
In a statement match, each arm contains one statement or block and may end
with a comma.
Mathematical definition bodies use `definition ... => EXPR;` or the pure
block form described in [concise syntax refinements](#concise-syntax-refinements). Initializers,
constants, type aliases, associated-type aliases, and grade-domain equations
use `=`.

In an expression, a postfix `<` starts generic application when a complete
nonempty argument list ends in `>` and the next token is one of the following.

```text
( ) ] } : ; , . ? == != | |> ^ && || & [ => ~> < <= >= is as
```

Otherwise `<` is a binary operator. The lexer matches longer tokens first.
In `F<T>>=x` it reads the closing `>` and then `>=`. Use spaces in
`F<T> == x` to keep the closing angle and equality tokens separate. `?name`
is a single named-hole token, distinct from postfix `?`.
[Related C# rule](https://learn.microsoft.com/dotnet/csharp/language-reference/language-specification/lexical-structure#625-grammar-ambiguities)

Type positions accept angle lists directly. Generic arguments can include
dependent values, lifetimes, structural and computed types, and parenthesized
expressions, with an optional final comma.

| Expression | Parse |
| --- | --- |
| `Outer(F<A, B>(7))` | One argument, a generic call |
| `Outer(F < A, B > 7)` | Two comparison arguments |
| `Outer(F < A, B > &value)` | One argument, a bitwise expression. Write `Outer((F < A), B > &value)` to get two comparisons. |
| `(f < n) > x` | Two explicitly grouped comparisons |
| `Choose<(a < b)>(value)` | A generic call with a grouped comparison argument |
| `Library.F<T>(value)`, `factory()<T>(value)` | Generic calls on a qualified or computed callee |
| `Foo<T>.Bar`, `Apply(Identity<Nat>, value)` | Generic application before member access or an argument separator |
| `(F<T>) > x` | A grouped generic application before comparison |

Probes share the source, delimiter, depth, and duration limits and inspect
at most 200,000 tokens in aggregate per parse. Budget exhaustion refuses
the parse. A successful syntax decision stands even when semantic checking
later fails.

Qualification covers local binding roles, shadowing and reassignment,
alias identity and range conversions, empty and nonempty match arms,
nested patterns and motives, and the body delimiters. Generic fixtures
cover grouping, nested applications, higher-order values, loan modes,
comments, newlines, UTF-8 spans, incomplete delimiters, and probe exhaustion.

### Ownership loops

The [bounded ownership loop](reference.md#ownership-loops) adds a primary
expression and two statements. The loop body is a braced block.

```text
ownership-loop = "loop" "(" binding { "," binding } [ "," ] ")"
                 invariant { invariant } "decreases" expression block
binding        = type identifier "=" expression
invariant      = "invariant" [ identifier ":" ] expression
repeat-step    = "recur" "(" expression { "," expression } [ "," ] ")" ";"
value-break    = "break" expression ";"
```

The lexer recognizes `loop` at the start of a primary when the opening parenthesis
introduces a type, name and `=` under the bounded type-first lookahead.
The ordinary type grammar includes [`tracked` types](reference.md#types).
`loop(x)` remains a call. Inside an ownership loop body, an unqualified
`recur(...);` occupying a whole statement denotes a repeat step. A
qualified call such as `Worker.recur(x);` remains a call. These decisions
use syntax alone. The prefix probe shares the generic-application budget.
Checking the [jump target](core-design.md#ownership-loops) belongs to the
semantic consumer.

An `ownership_loop` contains ordered `loop_binding` nodes with their types
and initializers, the contracts and the body. Each `recur` records ordered
arguments. A `value_break` holds one expression. The tree keeps the original
byte spans, including each `move` site. The enclosing
statement supplies its own terminator, as in `let job = loop (...) ... { ... };`.
Missing arguments, malformed headers and missing measures fail during parsing.
The [worker and publication checker](../tooling/ownership-loops.md)
checks arity, types, ownership and progress within its two clients.

### Ergonomic authoring and bounded collection iteration

The parser preserves unsuffixed literals for contextual inference.
[Contextual inference](first-release.md#contextual-inference)

Collection loops accept value, shared-read, and exclusive element modes and an
optional element type or use grade.

```hf
foreach (let item in values) { ConsumeValue(item); }
foreach (let byte item in values) { ConsumeByte(item); }
foreach (in item in values) { Inspect(in item); }
foreach (ref byte item in values) { Update(ref item); }
foreach (in item, let i in keys) { if (item == key) { return i; } }
foreach (ref byte item, let i in dst) { item = src[i]; }
```

An untyped value binder over a range, including a parenthesized range, emits
`foreach` with `name`, `range`, `contracts`, and `body`. Other forms emit
`foreach_collection` with `name`, nullable `type`, `mode` (`value`, `in`, or
`ref`), `collection`, `contracts`, and `body`. Both nodes include `grade` when
authored. Contracts precede the body. An explicit type or loan mode on a range
is kept for semantic checking. Value iteration requires copy permission and
`in` and `ref` grant scoped element loans. [Iterator laws and release qualification](first-release.md#ownership-libraries)

Any collection element binder can be followed by `, let` and one fresh name.
The `foreach_collection` node then includes the located name as `index`.
The immutable zero-based index is in scope in the loop contracts and body.
It has type `usize` for spans and slots and `Nat` for vectors and sequences.
Ranges already bind the range value and reject an additional index.
[Indexed lending](loan-analysis.md#indexed-collection-iteration)

Sequence model expressions such as `items.Model.All(x => x > 0)` reuse
ordinary member, call, and lambda syntax in contracts.
[Sequence models](first-release.md#sequence-models-and-iteration)

**Raw strings.** An opening run of at least three double quotes pairs with
a closing run of the same length. A multiline literal starts with a newline
after the opening delimiter and ends on a separate closing line. Each
nonblank content line keeps at least the closing line's indentation. The
`string` and `string_pattern` nodes preserve spelling and source span.
[Text semantics](first-release.md#bytes-and-text)

**Format templates.** `$"..."` emits `interpolated_string` with the original
spelling in `value`. Holes use `{expr}` or `{expr:spec}`. An expression may
nest within the delimiter budget. A format specifier must be nonempty and
contain no whitespace or quotes. Write `{{` and `}}` for literal braces.
The lexer refuses unterminated templates, empty holes or specifiers, and
unescaped closing braces. A template is an expression, and a pattern cannot
contain one. The represented API checks templates inside calls such as
`builder.Write($"...")`, using a static `IFormat<T>` for each hole and
returning `Result<usize, CapacityError>`. [Formatting contract](first-release.md#bytes-and-text)

**Conditional expressions.** `if (COND) THEN else ELSE` emits
`if_expression` with `condition`, `then`, and `else`. The final branch is
required. At statement start, group the expression to distinguish it from
a statement `if`.

**Constructor-pattern labels and record updates.** A constructor pattern can
start with positional subpatterns and continue with `label: pattern`.
The parser emits a `labeled_pattern` with `label` and `pattern`. Checking
matches labels in declaration order. A postfix `BASE with { Field = EXPR, ... }`
produces a `with_expression` with `value` and a nonempty array of
`field_update` children. It accepts a trailing comma and binds at unary
precedence, so `move base with { ... }` updates a moved value. Linear or
affine records require the explicit move. Update expressions evaluate
left to right in declaration order.

**Early-exit bindings.** A `let` or `var` constructor pattern followed by
`= EXPR else { ... }` emits `let_else` or `var_else` with `pattern`,
`value`, and `else`. The else block ends at its closing brace and must
leave the scope, accounting for the unmatched resources. On success the
bindings remain in scope. [Pattern scope](#pattern-test-scope)

**Expression properties.** A module, record, union, or implementation can
declare `[visibility] [ghost] T Name [contracts] => EXPR;`. The `property`
node carries `name`, `type`, `contracts`, `value`, and declaration
`modifiers`. Property syntax omits parameters, effects, and setters and
refuses `async` and `const`. Elaboration checks totality and the absence of
effects and allocation. [Properties](reference.md#declarations)

Qualification covers all collection modes, grouped ranges, nested loops,
contracts, and exits. It checks raw literals with embedded quotes and
backslashes, format specifiers and escaped braces, and syntax-valid errors
in formatting and loan checking. Check both AST roles and malformed
neighbors for conditional expressions, labeled patterns, updates, guards,
and properties, along with missing binders and loop delimiters. Represented
inference and iterator qualification require cases through their actual
semantic consumers. [Native qualification](#native-qualification)

### Assertions and calculations

```text
assertion      = "assert" expression assertion-tail
calculation    = "calc" "{" operand ";" step { step } "}"
step           = relation operand assertion-tail
relation       = "==" | "<" | "<=" | ">" | ">="
assertion-tail = ";" | "by" expression ";" | "by" block
```

At statement start, `calc` followed by `{` introduces a
[proof calculation](reference.md#calculational-proofs). Elsewhere it
remains an identifier, as in `calc(x)`. Each operand has the precedence
of a comparison operand, including pipelines. Parenthesize expressions
that bind more loosely. The parser rejects changes of direction.
It rejects `!=` even in a single step. The relation begins the step,
with no placeholder for the preceding operand. A block ends at its
closing brace.

An `assert` node contains `value` and `by`. A `calc` node contains
`start` and a nonempty `steps` array. Each `calc_step` records the
located `operator`, the new `value` and `by`. In both forms `by` is null,
an expression or a block. A justification block can contain local
bindings, assertions and calculations.

### Concise syntax refinements

These forms shorten existing constructs rather than adding authority, proof
rules or runtime primitives. Their checking and tooling coverage is recorded
in the [language reference](reference.md). A consumer that does not support a
form must refuse it, not approximate its meaning.

**Negated and alternative patterns.** `value is not None` means
`!(value is None)`. An alternative pattern, such as `None or Invalid`,
uses a single match arm for either case. The initial forms admit only
nonbinding patterns, including wildcards whose discard is independently
legal. Negation binds no names, evaluates the subject once, and does not
discard or move it. An alternative uses the same scrutinee and tests
alternatives in source order; coverage, reachability, discards, loans,
grades and branch obligations must be valid for every alternative
individually. Initially alternative arms require a copyable scrutinee
and omit guards; the scrutinee cannot carry a pending result-verdict
obligation. A shared arm is not a permission to join distinct resources
or to duplicate the subject. Binding patterns (including `as` binders)
inside either form are refused.
[Pattern test scope](#pattern-test-scope) ·
[Resource joins](core-design.md#dependency-and-joins)

**Immutable output locals.** `InitBounds(10, out let low, out let high);`
has the initialization and freshness rules of `out var`. The standalone
call must return `Unit`; its callee must initialize each output on every
normal return. No output name is visible during argument evaluation.
After a successful call, the new names enter scope together and are
immutable bindings. This does not relax the ordinary loan or ownership
rules (including writes through an exclusive loan).
[Loan modes](reference.md#loans-and-parameter-modes)

**Unchanged-value contracts.** As the complete predicate of an `ensures` clause,
`unchanged(dst.Base, dst.Length)` abbreviates
`(dst.Base == old(dst.Base) && dst.Length == old(dst.Length))`.
The name is contextual in this position; elsewhere it remains an ordinary
identifier. Parenthesize an ordinary call to a callable named
`unchanged` to distinguish it from the clause shorthand. The nonempty
argument list uses the authored order. Every argument must
be an admissible pure value expression of the same equality-capable type
at entry and exit, and individually support the existing `old` checks.
An exit-only variable, including `result`, cannot make its entry snapshot
well formed. This syntax states equality of observed values only. Temporary
writes that restore the value still count as writes; no footprint,
restoration, no-write, access or authority promise is inferred.
[Contract and effect rules](reference.md#contracts)

**Pure definition blocks.** A mathematical definition may use a block of
immutable local bindings followed by exactly one final value return:

```hf
definition Nat Calculate(Nat x)
{
    let doubled = x + x;
    let adjusted = doubled + 1;
    return adjusted * adjusted;
}
```

This elaborates as
`let doubled = x + x in let adjusted = doubled + 1 in adjusted * adjusted`
with the existing annotation, scope, dependency, grade, purity and
termination checks. It is not an imperative function body: assignment,
`var`, control-flow statements, cleanup, effects and early returns are not
admitted. The expression-body form remains available.
[Expression-local bindings](#expression-local-bindings)

**Concise proofs.** When a theorem or lemma has one `ensures P`,
`proof {}` asks the checker to prove `P` with no intermediate steps.
It elaborates to `proof { assert P; }` and reports failure at the
`ensures` clause. Comments inside the braces leave that meaning intact.
Ending the declaration with `;` supplies no proof. This shorthand applies
only to the declaration body. An empty `by {}` supplies no evidence.
[Number theory examples](../../examples/number_theory.hf)

Use `proof by` to supply a justification directly.

```hf
lemma AddZero(Nat n)
    ensures n + 0 == n
    proof by AddZeroRight(n);
```

The proof means `proof { assert n + 0 == n by AddZeroRight(n); }`.
Multiple postconditions keep the explicit proof block. The ordinary
premises, termination, proof checking, obligations and replay remain
unchanged. A proof assertion of an existential can directly supply a
witness, for example `assert exists (Nat n) => n + 1 == 2 by witness(1);`.
For a single binder the expression supplies one witness, even when the
witness is a pair. For successive binders, `witness((a, b))` supplies
two witnesses. Check each expression against its binder's type after
substituting earlier witnesses. Prove the optional [guard](#quantifier-guards)
and the body at the chosen witnesses. A wrong witness, unresolved proof
or unsupported goal cannot become an assumption.
The witness name is contextual in a direct
`by witness(e)` justification
(including a short declaration proof). Elsewhere it is an ordinary identifier;
parenthesize an ordinary call to distinguish it from witness introduction.
[Proof mode](reference.md#proof-mode)

In a lemma or theorem proof of a proposition, or an assertion's `by`
block, `let (x, h) = evidence;` opens an existential proof. The right
side can be a lemma call, a proof in scope or an existential proposition
such as `(exists (Nat i) => n == d * i)` that the checker must first
prove. Each name except the last binds one witness. The last binds the
proof of the remaining proposition, including any guard. Use `_` to
omit a name. The fact is still available to proof search. These bindings
are local to the proof and cannot supply an executable result.
[Example with two witnesses](../tooling/elaboration-prototype.md#divisibility-and-packing)

**Nested record updates.** `table with { First.Count = count }` updates
the selected field of a copyable record without repeating its receiver.
Resolve every segment as a declared instance field of a copyable record;
non-copyable records along the updated paths, computed properties and
duplicate or overlapping ancestor/descendant paths are refused. Evaluate
the receiver once and each initializer once, in recursive declaration
order. Paths must be authored in that order, which shares common prefixes
without reading or evaluating a receiver again. Construct the completed
nested records with all existing field-type, dependent-index and invariant
checks. This is a value update, not mutation or a new form of loan.
[Record update syntax](#ergonomic-authoring-and-bounded-collection-iteration)

**Scoped using blocks.** `using (let h = Open()?) { Work(in h); }`
is equivalent to `{ using let h = Open()?; Work(in h); }`.
The existing initializer, lexical scope, cleanup and effect rules apply;
an initializer that propagates failure does not establish a cleanup
obligation. On success the resource is disposed at the end of this block,
including supported early exits, in reverse establishment order with
nested resources. The shorter spelling does not admit any exit that
the ordinary using declaration would reject.
[Disposal rules](reference.md#statements-and-control-flow)

**Contextual literals.** Prefer `buffer[0]`, `value == 42` or
`0..buffer.Length` when their checked context uniquely determines the
representation. Keep explicit widths for unresolved or deliberately
represented values. This uses existing inference, not new default widths,
numeric conversions or relaxed bounds.
[Contextual inference](first-release.md#contextual-inference)

The schema-2 parser retains the authored forms: `not_pattern` contains a
pattern; `or_pattern` contains alternatives; `out_variable` has an
`immutable: true` field for `out let`; `using_block` contains its binding
and body; dotted field-update names retain the full path span. A contextual
`unchanged` node contains its values; a block definition retains its block;
`proof_by` and `witness` contain the authored justification value.
Lowering these forms does not rewrite the authenticated source envelope.

The parser qualification must retain exact authored tokens and source spans.
Semantic consumers compare each shorter form with its existing equivalent,
including invalid neighbors, and prove the same obligations. Formatting
preserves authored spellings rather than rewriting either direction.

### Required-static constants

`const` has three uses.

- On a function, it marks a pure body for symbolic checking and compile-time
  evaluation. The function also accepts runtime calls. Ordinary pure functions remain
  eligible when called with static arguments.
- On a parameter, it requires a static argument at every call, including
  labeled, generic, partial and higher-order calls. A function can forward
  that parameter to another static parameter.
- On a value declaration, it requires an explicit type and an initializer
  that can be evaluated at compile time. Use the resulting value by name.
  For example, `Limit` can index `Vec<Nat, Limit>`. Writing `Limit()`
  would attempt to call a value.

```holdfast-check
module StaticExample;

public const Nat Square(Nat value) => value * value;
public const Nat Limit = Square(4);
public Nat Scale(const Nat factor, Nat value) {
    const Nat multiplier = Square(factor);
    return multiplier * value;
}
public Nat Runtime(Nat value) => Scale(factor: Limit, value: value);
```

`Runtime` supplies the static value `Limit` to `Scale`, so `multiplier`
evaluates to 256 while `value` is still a runtime input. Passing that same
runtime input as `factor` would fail. Runtime arguments retain their
call-by-value evaluation order. Erasure from the executable requires its
own evidence.

Constant declarations at module, container or local scope can refer to
earlier constants and pure calls with static arguments. A reference to a
surrounding runtime local or unmarked ghost or generic parameter fails,
even in a dead branch. Forward references, cycles, mutation, unsupported
effects or resources, and opaque calls also fail. Locals inside a pure call
with static arguments are available during that evaluation.

The evaluator checks work, reduction, numeric and output limits. Exhaustion
fails the static check. The evaluator works on typed expressions independently
of the host's word width, without host `eval` or parsing emitted Gallina.
Evaluation grants no ownership, duplication, implicit conversion or proof.
The pure prototype evaluates `Nat` and `bool`. The
mathematical prototype also evaluates `Unit`, `char`, represented words and
bounded static vectors. Its [static table evaluator](../tooling/elaboration-prototype.md#frozen-static-tables)
can freeze string literal bytes. Image placement determines whether a table
initializes static storage or is copied into a local value.

Both Menhir schemas preserve declaration order and the optional Boolean
`const` flag on functions and parameters. A `constant` or `constant_local`
node carries the name, type and initializer. Mathematical callable types,
lambdas and substitutions preserve static parameter requirements. Editor
navigation, hover and symbol queries use the checked declarations and
invalidate stale snapshots after an invalid edit.

Qualification covers both static and runtime calls, specialization,
forwarding, dependent indices and higher-order calls. Refusal cases include
ill-typed or missing initializers, reassignment, invalid static dependencies
and resource exhaustion. Editor tests check signatures, navigation and source
spans after token, UTF-8 and mixed-newline edits.
[Pure evaluation](../tooling/pure-prototype.md#source-fragment) ·
[Parser qualification](../tooling/parser.md)

### Native qualification

`menhir --strict --infer --explain` with zero unresolved conflicts, no unchecked runtime dependency, locked generator/compiler checks, fresh-generation comparison, full AST/precedence/span/error/budget/comment/literal fixtures, and `holdfast-parser qualify` binding all inputs with separate pure and surface verdicts ([parser qualification](../tooling/parser.md)).
