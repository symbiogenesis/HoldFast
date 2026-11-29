# HoldFast development surface grammar

This document specifies located syntax. The [first-release contract](first-release.md#release-boundary)
selects the synchronous subset and defines [primitive semantics](first-release.md#primitive-semantics)
and [module rules](first-release.md#modules-and-packages). The
[language reference](reference.md) describes which constructs each prototype checks.

The [constant syntax](#required-static-constants) covers required-static evaluation
in the development parser. Generic static parameter binders, derivation registration,
and quotation/splicing are [metaprogramming designs](../extensions/metaprogramming.md).

## Entry points

One authored Menhir grammar owns two public entry points. Its internal
generic-application probe shares the surface entry's generic-argument productions.
The `file` entry and schema 1 serve the pure prototype and its parser comparison. The
`surface_file` entry, selected with `holdfast-parser parse --surface SOURCE`, emits
schema 2 and a `surface_file` node with a module name and declarations. It has no
translation fallback. Pure translation continues to reject wider constructs.
All syntax nodes and names carry original-byte, half-open spans; numeric literals
retain their spelling, including underscores between digits of one base. The
[separator contract](../tooling/authoring-tools.md#numeric-separators) owns placement and
suffix boundaries; only actual digits count toward the literal bound. The
UTF-8, source-byte, literal-digit, delimiter, syntax-depth, duration and output
bounds apply to both entries. Save source as UTF-8 without an initial byte-order
mark, which both entries reject at line 1, column 1. Both entries skip `//` line
comments. The surface entry also skips nested `/* ... */` comments subject to
the nesting limit.

## Required syntax

The machine and hardware words `machine`, `hardware`, `state`, `register`,
`transition`, `rule`, `next`, `schedule`, and `cycle` are contextual
in value positions (`when` is reserved for pattern guards). Ordinary code can use the contextual words as parameter names, local
bindings, expression names, and members. In a hardware update, `next` precedes
a named storage place with optional field and index projections.

An import takes a module path and an optional namespace alias, as in
`import Storage.Blocks as Blocks;`. A selective form lists public names between braces and permits a
per-name alias, as in `import Storage.Blocks { Block, Empty as Free };`. The
list is nonempty and permits a trailing comma. Each alias is a located identifier. The
[module contract](first-release.md#modules-and-packages) defines its scope.

The surface entry recognizes the following forms. Grammar actions construct
located syntax. Semantic consumers check well-formedness and meaning.

| Area | Syntax acceptance |
| --- | --- |
| Modules and abstraction | Qualified module names, imports, aliases, namespaces, public/private declarations, typed constants, interfaces and implementations, abstract signatures and definitions |
| Data and dependency | Records, structs, tagged unions, nominal `distinct` wrappers, fields, constructors, named views, generic types and applications, typed ghost indices, region and capture parameters, grade parameters and annotations |
| Types and resources | Qualified and applied types, ownership, shared/exclusive loans and place-named lifetimes, ghost/tracked/scoped modifiers, function types with captures and effects, dependent binders and universe syntax |
| Contracts | Requires, ensures, restores, effects (including negative `!` prohibitions and `canceled by` effect sets), unnamed and named (`invariant Clause: EXPR`) invariants, selective invariant opening (`open (ref target) lifts Clause, ... { ... }`), and decreasing measures. `where T : IBound` constrains a generic type parameter. `old` and `final` are ordinary calls. |
| Expressions | Literal spellings (including multi-quote raw strings and interpolated format templates) and representation suffixes, qualified access, nested calls, indexing and ranges, explicit-placeholder pipelines (`\|>`, `$`), unary/arithmetic/comparison/logical operators, implication, pattern tests, explicit generic application, tuples, lambdas and named holes |
| Control | Immutable/mutable and typed locals, required-static local constants, scoped `using` disposal (`using let \| var h = init;`), local effect confinement blocks (`effects (...) { ... }`), assignments, blocks, returns, if/else, bounded-loop syntax, exhaustive-match syntax, break/continue and explicit propagation |
| Grades | Domain carrier/zero/one/add/mul/admits/interpret/laws declarations and parameter use grades |
| Effects and tasks | Effect operations and resumption bounds, deep/shallow handlers, return/operation clauses, resume/dispose/rehandle, async functions, structured task scopes (`scope (...) { ... }`)/spawn/await/commit and on-cancel cleanup |
| Mathematical proofs | Definitions, theorem/lemma statements, proof blocks, assertions with optional `by` expression or block justifications, calculations, quantifiers, inductive/coinductive declarations and constructors, universes and typed holes |
| Architecture and hardware | Machine/hardware containers, state/register declarations, transitions/rules, guards, next-state assignments and explicit schedules/cycles |

The surface uses type-first declarations and braced containers.
Generic expressions such as `F<T>(arguments)` and `Foo<T>.Bar` use the
[token-only angle-argument rule](#bindings-match-arms-and-generic-calls).
Nested type arguments close with individual `>` tokens. Shifts may use named
operations. Generic arguments admit values and lifetimes. Parentheses delimit
relational expressions used as generic values.
Loop bodies use braces. A function type returning another function type puts that
result in parentheses. Lambdas use `=>`; function types use `->`. Quantifiers use
typed binders followed by `=>`. Proof commands end in semicolons. Architecture/hardware
syntax supplies no transition or circuit interpretation by itself.

Type-first local and callback annotations use bounded lexical lookahead to
distinguish a qualified, applied or parenthesized type followed by a binder from
an expression.
This classification consults token shape, with no symbol table or type judgment.
It preserves the original lexeme positions and the pure entry's tokenization.

The mathematical and machine syntax uses the following spellings.
`Type<u>` names a universe-indexed type, and `effect E` is a generic
effect parameter. `rehandle` takes the same body-and-clauses shape as `handle`.
Inductive/coinductive constructors omit `()` when nullary and may add `: TYPE` before their semicolon to
state result indices, for example `Nil : Vec<T, 0>;`.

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
    requires n >= 0
    ensures forall (Nat x) => x == x
    proof { assert n == n; assert n == n by Reflexive(n); ?step; }
public theorem Witness() ensures exists (Nat n) => n == 0;
public machine Counter {
    state Nat value = 0;
    transition Step() when (value < 10) { next value = value + 1; }
}
public hardware RegisterCounter {
    register u64 count = 0;
    rule Tick() when (count < 10) { next count = count + 1; }
    schedule Main { Tick; }
    cycle 1;
}
```

Proof holes and theorem signatures parse without establishing a theorem. The
[whole-file grammar fixture](../../tools/tests/fixtures/surface.hf) combines
dependent data, contracts, loans and task cleanup. The independent qualification
fixtures exercise every feature row above.

<a id="acceptance-and-evidence"></a>

## Syntax and fixtures

### Composable type and resource syntax

The [graded foundation](../extensions/graded-foundation.md#functions-and-application) and
[borrow rules](core-design.md#loans-and-control-flow) use the same parameter,
data and elimination forms throughout the surface:

- Callable types accept the declaration parameter telescope, including optional
  names, grades and nested ownership modifiers: `Fn(Nat n, byte x @ q) -> Vec<byte, n>`.
  Every callable parameter is a located `parameter` node with `name`, `type` and
  `grade` fields; an unnamed argument has a null name. A lambda parameter accepts
  the same optional use grade, for example `(byte x @ q) => x`. Type-use demands
  remain inferred under the foundation's rules, not a second authored annotation.
- `Unit` is the unit type and `()` its value; `(T, U)` and `(x, y)` are product types and
  values. Parentheses around one type or value only group it. Products contain
  at least two components and may nest. Type, value and pattern nodes preserve
  their distinct roles (`type` for `Unit`, `unit`, `unit_pattern`, `tuple_type`,
  `tuple`, `tuple_pattern`). A product pattern uses existing binding patterns:
  `(owner, receipt) => ...`. Local elimination uses
  `let (owner, receipt) = value;`, with an explicit pattern node;
  `var` supports the same shape. A bare `_` is a `wildcard_pattern`, whose
  permission to discard a resource is an elaboration obligation.
  In generic arguments, bare parentheses retain their existing value-expression
  meaning. Prefix a structural type argument with `type`, as in
  `Result<type (owned Packet, tracked Receipt), Error>`; a named type such as
  `Unit` in `Result<Unit, Error>` needs no `type` prefix. This also accepts other
  type forms and avoids guessing whether `(a, b)` names types or values.
- Parametric aliases reuse the existing generic telescope:
  `alias Callback<grade q : NatExact> = Fn(byte x @ q) -> byte;`.
  Named dependent records supply dependent pairs, and indexed unions supply
  outcome-dependent resources. `Box`, `Result`, `Option`, cells, guards and
  protocol tokens remain ordinary library types and operations; they acquire
  no special parser authority or implicit disposal.

Qualification must compose these forms with place-named loans, captures,
restoration, nested reborrows, typestate transitions, dynamic-borrow conflict
branches and cleanup. Independent AST assertions must distinguish parameter
names from their dependent result indices, attach grades to the correct binder,
and retain nested pattern/type roles and original byte spans. Refusal fixtures
cover incomplete binders/grades, malformed products and patterns, and nesting
exhaustion. Syntax-valid examples of duplication, tracked-token loss, stale
snapshot use, and borrowing across suspension proceed to semantic checking.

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

Both expression matches and statement matches accept the optional
`as NAME : TYPE` motive. The name binds the scrutinee in the result type; branch
substitution and resource compatibility remain checking obligations. A located
`match_motive` node records its `name` and `type`. A match without an annotation
has a null `motive`. Expression matches use `match_expression` and
`expression_case` nodes with `pattern`, optional `guard`, and `value` fields; statement matches use
`match` and `case` nodes with `PATTERN [when EXPR] => { ... }` or `PATTERN [when EXPR] => STMT` arms
(`case PATTERN:` is refused as syntax). Guard expressions parse as contract expressions (`s_contract_expression`) and require `bool` without mutating loans; guarded arms do not discharge exhaustiveness or cover later arms. Incomplete
motives and mixed arm delimiters are refused. Expression
matches compose with calls, operators, lambdas, proofs and nested matches.

Ordinary fields accept the same optional `@ GRADE` as record and constructor
parameters, before an optional initializer. Their `grade` field is null when
omitted. Thus a graded box or retained callback environment can use `record`
presentation without a special storage primitive.

Implementation declarations reuse the generic telescope and declaration
contracts. For example, `impl<T, grade q : NatExact> Box<T, q> : IDup
where T : IRepeatable<q> { ... }` has one interface bound.
Their `generics` and `contracts` fields contain the same located nodes as other
declarations. Generic binding, instance coherence and the supplied laws are
elaboration obligations. A callable implementation target is parenthesized,
for example `impl (Fn() -> Nat effects(Read)) : ICallable requires Law() { ... }`, so its effect
bound stays distinct from implementation contracts.

### Generic interface constraints

An interface bound on a generic declaration uses `where T : ISized`.
Give each constrained type parameter its own `where` clause and list its bounds
with commas, as in `where T : ISized, IOrdered where U : ISized`.
Each bound names an interface type, including a qualified name when needed;
the constrained type parameter supplies `This` implicitly, and any arguments
inside `<...>` instantiate remaining interface parameters (types, grades, or indices). An expression precondition uses `requires`.

A located `type_constraint` node in the declaration's `contracts` array has a
located `parameter` identifier and a nonempty `bounds` array of named types.
The bound list has no trailing comma. Generic binding and witness selection
follow the [interface resolution rules](first-release.md#interface-constraints-and-dispatch).

### Callable types and contracts

Callable types reuse that telescope too, for example
`Fn<region 'loan>(scoped ref<'loan> T value) -> Unit`. Their optional contracts are
explicitly delimited after captures and effects:

```hf
alias Update<T> = Fn<region 'loan>(scoped ref<'loan> T value) -> Unit
    with { requires Valid(value); restores Valid(value); };
```

The `with` block contains existing declaration contracts, each terminated by a
semicolon. `function_type` nodes expose `generics` and `contracts` arrays, empty
when omitted. Local binders, loan ancestry, scoped escape, callable invocation
laws and closure disposal require checking; syntax alone grants none of them.
The delimiters distinguish a callback's contract from its enclosing operation's
contract without name resolution or a second contract language.

Independent fixtures must distinguish the motive binder from branch binders,
retain dependent indices, field grades, locally bound regions and contract
ownership, and check original UTF-8 byte spans. Include malformed neighbors and
syntax-valid examples with incompatible branches, escaping loans or invalid
grade/resource use. These extensions keep ancillary boxes, cells, guards and protocols
as ordinary library definitions over shared syntax.

### Resource contracts and lexical handler capabilities

Effect operations reuse declaration contracts after their optional resumption
bound and before the terminating semicolon. Their `effect_operation` nodes expose
a `contracts` array, empty when omitted. The reply type, parameter grades,
resumption allowance and resource transitions remain separate syntax fields:

```hf
effect Exchange<T> {
    owned T Replace(owned T replacement @ NatExact(1)) resumes(0..1)
        requires Available(replacement)
        ensures Returned(result)
        restores Closed(result)
        effects writes(Storage);
}
```

Record, interface, machine and hardware containers accept the same
declaration contracts between their generic telescope and opening brace. Their
`contracts` arrays distinguish container laws from member contracts, for example
`interface IRepeatable<grade q : NatExact> requires Admits(This, q) { ... }` and
`record LocalCell<T> invariant Closed(this) { ... }`. Abstract callable
signatures inside interfaces and modules use ordinary bodyless function
declarations (`T Read() requires Readable(this) ensures Stable(result);`), and
interface proof laws use bodyless `lemma`/`theorem` declarations
(`lemma ReadLaw(Handle target) ensures Owns(target);`). Theorem and lemma
declarations put `requires` and `decreases` clauses and any generic `where`
bounds before one or more `ensures` clauses in their `contracts`
array before `proof { ... }` or `;`; colon-delimited theorem propositions are
refused. The surface entry reserves `trait`, `operation`, and `handle`. Proof signatures
require a `lemma` or `theorem` declaration with its contracts. The pure entry
treats `trait` and `operation` as identifiers. An `invariant` clause may
carry an optional identifier before a colon (`invariant InitializedPrefix: LivePrefix(this.slots, 0usize, this.length)`),
adding a located `name` field to the `contract` node while unnamed `invariant`
clauses omit `name`. An `open` statement names the invariant conjuncts it
temporarily opens (`open (ref this) lifts InitializedPrefix, VacantSuffix { ... }`,
allowing one optional trailing comma). Its `open_invariant` node has `resources`,
a nonempty `lifts` array of located clause identifiers and a `body`; `open`
without `lifts` is refused. `scope (...) { ... }` remains the structured task
scope, whose `scope` node has `resources` and `body` and no `lifts` field.
`open` and `lifts` are reserved keywords in the surface lexer and remain ordinary
identifiers in the pure entry. These forms only preserve
proposed obligations; proving invariant preservation, selective conjunct
independence, lawful grades and operation effects remains an elaboration duty.

The [handler lookup rules](../extensions/handlers-async.md#handler-lookup-capture-and-return)
permit an explicit name for the perform capability of a handler instance:
`handle (body()) as chosen { ... }`. The optional `as NAME` follows the handled
expression and also applies to `handle shallow` and `rehandle`. Each `handle` or
`rehandle` node has a nullable `capability` field holding the located name. Existing
unnamed handlers retain null. Qualified calls such as `chosen.Choose()` reuse
ordinary call/member syntax, without adding another operation primitive.

The capability's intended scope is the handled expression; the handler's clauses
are checked without that capability. Nested bindings, shadowing, forwarding to an
outer capability and rehandling retain distinct syntax identities. Parsing neither
resolves those bindings nor permits an escaping capability, duplicate resumption
or open invariant across capture. Lexical selection, frame identity, `Dup`,
`Dispose` and restoration remain checking obligations under the linked rules.

Independent fixtures must assert operation/container/member contract ownership,
named and unnamed `invariant` clauses, selective `open (...) lifts ...` clause
lists (including trailing commas) beside task `scope` blocks,
dependent reply indices, parameter-grade and resumption-bound attachment, named
and unnamed handler associations, and original UTF-8 byte spans. Compose these
forms with loans, guarded updates, two-step bulk relocation (`CopyRepresentation`
and `TransferType`), indexed outcomes, shallow rehandling and explicit
disposal. Refuse incomplete contract expressions, malformed named invariants
(`invariant : expr`, `invariant Clause:`), named `requires`/`ensures` clauses,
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
`type (Fn(T value) -> T effects(Read))`, to delimit its effects.
This reuses callable, product and library types
instead of introducing separate type-level function or box primitives.
Bare Boolean, string, character and named-hole generic arguments use their existing
expression nodes, alongside numbers, lifetimes and parenthesized expressions.
Named arguments remain unresolved syntax; this introduces no stable-value judgment.

A callable value may reuse the complete callable type before `=>`:

```hf
FnOnce<region 'loan>(scoped ref<'loan> T value @ NatExact(1)) -> T
    captures Environment effects(Read)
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
- **Contract expressions.** Parenthesize an outer lambda, quantifier,
  expression-local binding, or type value in an ordinary contract clause,
  for example `requires (forall (Nat n) => Valid(n))`. This distinguishes
  the inner arrow from a function body. Nested forms such as
  `requires items.Model.All(x => x > 0)` need no extra parentheses.
  Theorem and lemma clauses accept outer quantifiers directly.
- **Trailing commas.** Nonempty parameter, argument, generic, callable,
  constructor, and pattern lists permit one trailing comma. A tuple must
  still have at least two elements.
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

Match arms use `Pattern [when EXPR] => ...` with commas as separators.
Mathematical definition bodies use `definition ... => EXPR;`. Initializers,
constants, type aliases, associated-type aliases, and grade-domain equations
use `=`.

In an expression, a postfix `<` starts generic application when a complete
nonempty argument list ends in `>` and the next token is one of the following.

```text
( ) ] } : ; , . ? == != | |> ^ && || & [ => < <= >= is as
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
```

An untyped value binder over a range, including a parenthesized range, emits
`foreach` with `name`, `range`, `contracts`, and `body`. Other forms emit
`foreach_collection` with `name`, nullable `type`, `mode` (`value`, `in`, or
`ref`), `collection`, `contracts`, and `body`. Both nodes include `grade` when
authored. Contracts precede the body. An explicit type or loan mode on a range
is kept for semantic checking. Value iteration requires copy permission and
`in` and `ref` grant scoped element loans. [Iterator laws and release qualification](first-release.md#ownership-libraries)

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

**Assertions.** The forms `assert EXPR;`, `assert EXPR by EXPR;`, and
`assert EXPR by { ... }` emit `assert` with `value` and a `by` field
that is null, an expression, or a block. A justification block contains
`let` and `assert` steps and ends at its closing brace.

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

### Required-static constants

Three placements: `const T F(...)` (static-capable + runtime-callable), `T F(const U input, V value)` (static param `input`, runtime `value`), `const T Name = EXPR;` (compile-time initialized value)—no separate `const`-only function kind or `const(expr)`. Constant-compatible functions check pure bodies symbolically (static args make evaluator locals static; existing pure functions stay eligible; unsupported effects/resources/mutation/opaque calls fail even in dead branches). `const` params enforce static args at all calls (positional, labeled, generic, partial, higher-order; unmarked runtime/ghost binders never promote via dead branches/inlining; forwarding preserves `const`; specialization computes static locals while retaining runtime CBV order without proving backend erasure). Both Menhir schemas and Python preserve optional Boolean `const` on functions/params (no invented/repeated flags; math callable types/lambdas/substitution preserve it).

```hf
public const Nat Square(Nat value) => value * value;
public const Nat Limit = Square(4);
public Nat Scale(const Nat factor, Nat value) {
    const Nat multiplier = Square(factor);
    return multiplier * value;
}
public Nat Runtime(Nat value) => Scale(factor: Limit, value: value);
```

`Square(value)` works at runtime; `Scale` refuses unmarked runtime `factor`. [Static table evaluator](../tooling/elaboration-prototype.md#frozen-static-tables) also freezes bounded vectors and string literal bytes (image placement governs static storage init vs local copy).

`const T Name = EXPR;` requires an explicit type (module/container/local) and denotes a value (`Limit` indexes `Vec<Nat, Limit>`; `Limit()` is invalid; `Fn()` and `Fn(Unit)` remain distinct arities). Initializers accept earlier constants and pure calls on static args (refusing surrounding runtime/let/var/unmarked ghost/generic refs even in dead branches, forward refs, and cycles; bounded work/reduction/numeric/output limits with no runtime fallback, host-width reliance, implicit conversion/ownership/`Dup`/erasure/proof, or `ghost` promotion). Pure prototype evaluates `Nat`/`bool`; math prototype adds `Unit`, `char`, represented words, and bounded static vectors without parsing emitted Gallina or host `eval`. Both parsers preserve declaration order (`declarations` `constant` nodes and `constant_local` with `name`, `type`, `value`); editor navigation/hover/symbols expose constants without evaluating them, omitting redundant hints and invalidating snapshots on bad initializers.

Acceptance: independent literal/arithmetic/comparison/constant/pure-call/local-eval tests across pure and math routes (incl. dependent indices); refusals for wrong types, runtime/erased inputs, dead forbidden deps, forward/cyclic refs, reassignment/calls, missing type/init, bad spans, exhaustion, UTF-8/mixed-newline edits; compositional tests for dual runtime/static calls, static-factor specialization, forwarding, labeled calls, dependent/HO preservation, symbolic checking/closed eval, token mutations, and overlay signatures/navigation (strict conflict-free Menhir; no literal folding alone proves folding theorems, correspondence, or backend admission).

### Native qualification

`menhir --strict --infer --explain` with zero unresolved conflicts, no unchecked runtime dependency, locked generator/compiler checks, fresh-generation comparison, full AST/precedence/span/error/budget/comment/literal fixtures, and `holdfast-parser qualify` binding all inputs with separate pure and surface verdicts ([parser qualification](../tooling/parser.md)).
