/* SPDX-License-Identifier: Apache-2.0 */
%{
open Ast
let optional = function None -> Null | Some value -> value.syntax
let children = function None -> [] | Some value -> [value]
let strings values = Array (List.map (fun value -> String value) values)
let const_fields = function None -> [] | Some _ -> [("const", Boolean true)]
let optional_json = Option.value ~default:Null
let optional_field key = function None -> [] | Some value -> [(key, value.syntax)]
let grade_fields = optional_field "grade"
let apply_type_prefixes last prefixes value =
  List.fold_right (fun (first, modifier, lifetime) acc ->
    make "modified_type" first last
      [("modifier", String modifier); ("lifetime", optional lifetime); ("type", acc.syntax)]
      (acc :: children lifetime))
    prefixes value
let refuse_syntax first message = raise (Refusal ("syntax", first.Lexing.pos_cnum, message))
let refuse_bare_local first =
  refuse_syntax first "local declaration requires 'let' or 'var' before its type (write 'let T x = e;' or 'var T x = e;')"
let with_declaration_modifiers first last modifiers value =
  match value.syntax with
  | Object ((("kind", String kind) as tag) :: ("span", _) :: fields) ->
      let constant = match List.filter ((=) "const") modifiers with
        | [] -> false
        | [_] -> true
        | _ -> refuse_syntax first "repeated const declaration modifier" in
      if kind = "property" && List.mem "async" modifiers then
        refuse_syntax first "expression properties are total and synchronous";
      let tag, fields, modifiers =
        if not constant then tag, fields, modifiers else match kind with
        | "field" ->
          if List.assoc "value" fields = Null || List.assoc "grade" fields <> Null then
            refuse_syntax first "a constant value requires an initializer and has no use grade";
          if List.hd (List.rev modifiers) <> "const" then
            refuse_syntax first "a constant value places const immediately before its type";
          ("kind", String "constant"), List.remove_assoc "grade" fields, List.filter ((<>) "const") modifiers
        | "function" | "definition" -> tag, fields, modifiers
        | _ -> refuse_syntax first "const modifies a function or an initialized value" in
      { value with syntax = Object
          (tag :: ("span", offsets first last) :: (fields @ [("modifiers", strings modifiers)])) }
  | _ -> value
let binary first last operator left right =
  make "binary" first last [("operator", operator); ("left", left.syntax);
                            ("right", right.syntax)] [left; right]
let name_text = function
  | Object (("text", String text) :: _) -> text
  | _ -> ""
let ensures_predicate first value =
  (* Only a complete, unqualified call in ensures is the contextual form. *)
  match value.syntax with
  | Object (("kind", String "call") :: ("span", span) :: fields) ->
      (match List.assoc_opt "callee" fields, List.assoc_opt "arguments" fields with
       | Some (Object (("kind", String "name") :: _ :: ("name", callee) :: _)), Some (Array args)
           when name_text callee = "unchanged" ->
           if args = [] then refuse_syntax first "unchanged requires at least one expression";
           let values = List.map (function
             | Object arg when List.assoc_opt "label" arg = Some Null -> List.assoc "value" arg
             | _ -> refuse_syntax first "unchanged does not accept labeled arguments") args in
           { value with syntax = Object [("kind", String "unchanged"); ("span", span); ("values", Array values)] }
       | _ -> value)
  | _ -> value
let contextual_witness first value =
  match value.syntax with
  | Object (("kind", String "call") :: ("span", span) :: fields) ->
      (match List.assoc_opt "callee" fields with
       | Some (Object callee)
         when List.assoc_opt "kind" callee = Some (String "name")
           && (match List.assoc_opt "name" callee with
               | Some spelled -> name_text spelled = "witness"
               | None -> false) ->
           (match List.assoc_opt "arguments" fields with
            | Some (Array [Object argument]) when List.assoc_opt "label" argument = Some Null ->
                { value with syntax = Object [("kind", String "witness"); ("span", span);
                  ("value", List.assoc "value" argument)] }
            | _ -> refuse_syntax first "'by witness(...)' requires one unlabeled witness value")
       | _ -> value)
  | _ -> value
let build_comparison first last left tail =
  match tail with
  | [(op, right)] -> binary first last op left right
  | _ ->
      let ops = List.map (fun (op, _) -> name_text op) tail in
      if List.mem "!=" ops then
        refuse_syntax first "chained comparisons cannot include '!='; parenthesize or combine with '&&'";
      let has_asc = List.exists (fun o -> o = "<" || o = "<=") ops in
      let has_desc = List.exists (fun o -> o = ">" || o = ">=") ops in
      if has_asc && has_desc then
        refuse_syntax first
          "chained comparisons must be monotonic (use '<'/'<=' with '==' or '>'/'>=' with '==')";
      let operands = left :: List.map snd tail in
      let operators = List.map fst tail in
      make "comparison_chain" first last
        [("operands", array operands); ("operators", Array operators)]
        operands
let is_constructor_spelling text =
  let start = match String.rindex_opt text '.' with None -> 0 | Some dot -> dot + 1 in
  start < String.length text && text.[start] >= 'A' && text.[start] <= 'Z'
let is_binder_spelling text =
  not (String.contains text '.') && String.length text > 0
  && (text.[0] = '_' || (text.[0] >= 'a' && text.[0] <= 'z'))
let build_pattern first last target values grade =
  let spelling = name_text target in
  match values with
  | None ->
      if spelling = "_" then begin
        if grade <> None then
          refuse_syntax first "wildcard pattern '_' cannot carry a use grade '@'";
        make "wildcard_pattern" first last [] []
      end else if is_constructor_spelling spelling then begin
        if grade <> None then
          refuse_syntax first "constructor pattern cannot carry a use grade '@'";
        make "constructor_pattern" first last [("name", target); ("arguments", Array [])] []
      end else if is_binder_spelling spelling then
        make "binding_pattern" first last
          ([("name", target)] @ grade_fields grade) (children grade)
      else
        refuse_syntax first
          "pattern binder must be an unqualified lowercase or '_' identifier; constructor patterns require an uppercase constructor name"
  | Some [] ->
      refuse_syntax first
        ("nullary constructor pattern '" ^ spelling ^ "()' must be written bare without '()' (write '" ^ spelling ^ "')")
  | Some args ->
      if not (is_constructor_spelling spelling) then
        refuse_syntax first ("constructor pattern '" ^ spelling ^ "' requires an uppercase constructor name")
      else if grade <> None then
        refuse_syntax first "constructor pattern cannot carry a use grade '@'"
      else
        make "constructor_pattern" first last [("name", target); ("arguments", array args)] args
let build_as_pattern first last pattern binder grade =
  let spelling = name_text binder in
  if spelling = "_" then
    refuse_syntax first "wildcard '_' cannot be used as an 'as' pattern binder"
  else if not (is_binder_spelling spelling) then
    refuse_syntax first "pattern 'as' binder must be an unqualified lowercase or '_' identifier"
  else
    make "as_pattern" first last
      ([("pattern", pattern.syntax); ("name", binder)] @ grade_fields grade)
      (pattern :: children grade)
let rec has_pattern_binder = function
  | Object (("kind", String ("binding_pattern" | "as_pattern")) :: _) -> true
  | Object fields ->
      List.exists (fun (key, value) ->
        List.mem key ["pattern"; "patterns"; "arguments"] && has_pattern_binder value) fields
  | Array values -> List.exists has_pattern_binder values
  | _ -> false
let require_closed_patterns first patterns =
  if List.exists (fun p -> has_pattern_binder p.syntax) patterns then
    refuse_syntax first "negated and alternative patterns cannot introduce bindings"
let rec is_range = function
  | Object (("kind", String "range") :: _) -> true
  | Object (("kind", String "group") :: ("span", _) :: ("value", value) :: _) -> is_range value
  | _ -> false
%}

%token MODULE PUBLIC NAT BOOL LET CONST RETURN IF ELSE TRUE FALSE
%token LPAREN RPAREN LBRACE RBRACE SEMICOLON COMMA EQUAL PLUS STAR EQ LE EOF
%token <string> IDENT DECIMAL
%token PRIVATE INTERNAL ASYNC RECORD UNION INTERFACE IMPL IMPORT ALIAS NAMESPACE AS
%token OWNED MOVE IN REF OUT GHOST TRACKED SCOPED SHARED REGION CAPTURES GRADE DOMAIN
%token REQUIRES ENSURES RESTORES WHERE EFFECTS INVARIANT DECREASES PROGRESS
%token DISTINCT USING
%token VIEW GROWS TYPE PROOF
%token EFFECT RESUMES HANDLE SHALLOW WITH RESUME DISPOSE REHANDLE
%token AWAIT SCOPE OPEN LIFTS SPAWN COMMIT ON CANCEL CANCELED VAR FOREACH WHILE MATCH BREAK CONTINUE
%token DEFINITION THEOREM LEMMA INDUCTIVE COINDUCTIVE UNIVERSE FORALL EXISTS ASSERT BY
%token MACHINE HARDWARE STATE REGISTER TRANSITION RULE WHEN NEXT SCHEDULE CYCLE
%token FN FNMUT FNONCE IS PATTERN_NOT PATTERN_OR CARRIER ZERO ONE ADD MUL ADMITS INTERPRET LAWS
%token LBRACKET RBRACKET DOT COLON AT QUESTION RANGE ARROW EFFECT_ARROW FATARROW IMPLIES IFF PIPE DOLLAR
%token MINUS SLASH PERCENT LT GT GE NE AND OR NOT AMP BAR CARET TILDE
%token PLUS_ASSIGN MINUS_ASSIGN STAR_ASSIGN SLASH_ASSIGN MOD_ASSIGN
%token ANGLE_GENERIC_OPEN
%token ANNOTATION_OPEN LAMBDA_OPEN
%token <string * string> NUMBER
%token <string> LIFETIME STRING CHARACTER HOLE ANNOTATION_NAME
%token <string * Ast.node list> INTERPOLATED_STRING
%start <Ast.node * int * bool> format_expression
%start <Ast.node> file
%start <Ast.node> surface_file
%start <unit> generic_application_prefix

%%

/* Parse the expression in an interpolation hole and report whether a format specifier follows. */
format_expression:
  value=s_expression RBRACE { value, $endpos.Lexing.pos_cnum, false }
| value=s_expression COLON { value, $endpos.Lexing.pos_cnum, true }

/* The lexer supplies tokens after '<' to classify a possible generic application. */
generic_application_prefix:
  comma_nonempty_list(s_type_argument) GT s_generic_follower { () }

/* See [generic disambiguation](../../../docs/language/surface-grammar.md#bindings-match-arms-and-generic-calls). */
s_generic_follower:
  s_open_paren | RPAREN | RBRACKET | RBRACE | COLON | SEMICOLON | COMMA | DOT | QUESTION
| EQ | NE | BAR | PIPE | CARET | AND | OR | AMP | LBRACKET | FATARROW | EFFECT_ARROW
| LT | ANGLE_GENERIC_OPEN | LE | GE | IS | AS { () }

file:
  MODULE module_name=name SEMICOLON declarations=nonempty_list(pure_declaration) EOF
    { make "file" $startpos $endpos(declarations)
        [("name", module_name); ("declarations", array declarations)] declarations }

/* Inline the optional modifier to share the prefix with constant declarations. */
pure_declaration:
  PUBLIC constant=ioption(CONST) result=value_type function_name=name LPAREN
  parameters=comma_list(parameter) RPAREN body=function_body
    { make "function" $startpos $endpos
        ([("name", function_name); ("result", result.syntax);
          ("parameters", array parameters); ("body", body.syntax)] @ const_fields constant)
        (result :: body :: parameters) }
| PUBLIC CONST value_type=value_type constant_name=name EQUAL value=expression SEMICOLON
    { make "constant" $startpos $endpos [("name", constant_name); ("type", value_type.syntax);
        ("value", value.syntax)] [value_type; value] }

name:
  spelling=IDENT { name $startpos $endpos spelling }

value_type:
  NAT { make "type" $startpos $endpos [("name", String "Nat")] [] }
| BOOL { make "type" $startpos $endpos [("name", String "bool")] [] }

function_body:
  value=block { value }
| FATARROW value=expression SEMICOLON
    { make "expression_body" $startpos $endpos [("value", value.syntax)] [value] }

parameter:
  constant=option(CONST) parameter_type=value_type parameter_name=name
    { make "parameter" $symbolstartpos $endpos
        ([("name", parameter_name); ("type", parameter_type.syntax)] @ const_fields constant)
        [parameter_type] }

block:
  LBRACE bindings=list(binding) terminal=exit RBRACE
    { if List.compare_length_with bindings 64 > 0 then
        (let first = $startpos in
         raise (Refusal ("limit", first.Lexing.pos_cnum,
                         "block exceeds 64 bindings")));
      make "block" $startpos $endpos
        [("bindings", array bindings); ("exit", terminal.syntax)] (terminal :: bindings) }

binding:
  LET binding_name=name EQUAL value=expression SEMICOLON
    { make "let" $startpos $endpos
        [("name", binding_name); ("value", value.syntax)] [value] }
| LET annotation=value_type binding_name=name EQUAL value=expression SEMICOLON
    { make "let" $startpos $endpos
        [("name", binding_name); ("type", annotation.syntax); ("value", value.syntax)] [annotation; value] }
| value_type name EQUAL expression SEMICOLON { refuse_bare_local $startpos }
| binding_name=name EQUAL value=expression SEMICOLON
    { make "reassignment" $startpos $endpos
        [("name", binding_name); ("value", value.syntax)] [value] }
| CONST value_type=value_type constant_name=name EQUAL value=expression SEMICOLON
    { make "constant_local" $startpos $endpos [("name", constant_name); ("type", value_type.syntax);
        ("value", value.syntax)] [value_type; value] }

exit:
  RETURN value=expression SEMICOLON
    { make "return" $startpos $endpos [("value", value.syntax)] [value] }
| IF LPAREN condition=expression RPAREN yes=block ELSE no=block
    { make "if" $startpos $endpos
        [("condition", condition.syntax); ("then", yes.syntax); ("else", no.syntax)]
        [condition; yes; no] }

expression:
  value=left_binary(conjunction, s_disjunction_operator) { value }

conjunction:
  value=left_binary(comparison, s_conjunction_operator) { value }

comparison:
  value=sum { value }
| left=sum op=comparison_operator right=sum
    { binary $startpos $endpos op left right }

comparison_operator:
  EQ { name $startpos $endpos "==" } | LE { name $startpos $endpos "<=" }
| NE { name $startpos $endpos "!=" } | LT { name $startpos $endpos "<" }
| GT { name $startpos $endpos ">" } | GE { name $startpos $endpos ">=" }

sum:
  value=left_binary(product, s_sum_operator) { value }
plus_operator:
  PLUS { name $startpos $endpos "+" }

product:
  value=left_binary(unary, s_product_operator) { value }
star_operator:
  STAR { name $startpos $endpos "*" }

unary:
  value=atom { value }
| operator=negation_operator value=unary
    { make "unary" $startpos $endpos
        [("operator", operator); ("value", value.syntax)] [value] }

negation_operator:
  NOT { name $startpos $endpos "!" }

atom:
  value=DECIMAL { make "nat" $startpos $endpos [("value", String value)] [] }
| TRUE { make "bool" $startpos $endpos [("value", Boolean true)] [] }
| FALSE { make "bool" $startpos $endpos [("value", Boolean false)] [] }
| value=name { make "name" $startpos $endpos [("name", value)] [] }
| callee=name LPAREN arguments=comma_list(call_argument(expression, name)) RPAREN
    { make "call" $startpos $endpos
        [("callee", callee); ("arguments", array arguments)] arguments }
| qualifier=NAT DOT callee=name LPAREN arguments=comma_list(call_argument(expression, name)) RPAREN
    { make "call" $startpos $endpos
        [("qualifier", name $startpos(qualifier) $endpos(qualifier) "Nat"); ("callee", callee);
         ("arguments", array arguments)] arguments }
| LPAREN value=expression RPAREN
    { make "group" $startpos $endpos [("value", value.syntax)] [value] }

/* Both entries retain argument roles, original spans and the value child. */
call_argument(expression, identifier):
  value=expression
    { make "argument" $startpos $endpos [("label", Null); ("value", value.syntax)] [value] }
| label=identifier COLON value=expression
    { make "argument" $startpos $endpos [("label", label); ("value", value.syntax)] [value] }

surface_file:
  MODULE module_name=s_path SEMICOLON declarations=list(s_declaration) EOF
    { make "surface_file" $startpos $endpos(declarations)
        [("name", module_name); ("declarations", array declarations)] declarations }

s_identifier:
  value=s_value_identifier { value }
| value=ANNOTATION_NAME { name $startpos $endpos value }
s_type_identifier:
  value=s_plain_value_identifier { value }
| value=ANNOTATION_NAME { name $startpos $endpos value }
s_plain_value_identifier:
  value=IDENT { name $startpos $endpos value }
| NAT { name $startpos $endpos "Nat" }
| BOOL { name $startpos $endpos "bool" }
s_value_identifier:
  value=s_plain_value_identifier { value }
| STATE { name $startpos $endpos "state" }
| REGISTER { name $startpos $endpos "register" }
| TRANSITION { name $startpos $endpos "transition" }
| RULE { name $startpos $endpos "rule" }
| NEXT { name $startpos $endpos "next" }
| SCHEDULE { name $startpos $endpos "schedule" }
| CYCLE { name $startpos $endpos "cycle" }
| MACHINE { name $startpos $endpos "machine" }
| HARDWARE { name $startpos $endpos "hardware" }
| CARRIER { name $startpos $endpos "carrier" }
| role=s_domain_role { name $startpos $endpos role }

%inline s_path:
  value=s_qualified_name(s_identifier) { value }
s_qualified_name(head):
  first=head rest=list(s_path_segment)
    { if rest = [] then first else name $startpos $endpos (String.concat "." (name_text first :: rest)) }

s_modifier:
  PUBLIC { "public" } | PRIVATE { "private" } | INTERNAL { "internal" }
| ASYNC { "async" } | CONST { "const" }

s_declaration:
  modifiers=list(s_modifier) declaration=s_decl
    { with_declaration_modifiers $symbolstartpos $endpos modifiers declaration }

s_decl:
  IMPORT path=s_path tail=s_import_tail SEMICOLON
    { let fields, parts = tail in make "import" $startpos $endpos (("name", path) :: fields) parts }
| ALIAS alias=s_identifier generics=s_generics contracts=list(s_declaration_clause) EQUAL value=s_type SEMICOLON
    { make "alias" $startpos $endpos [("name", alias); ("generics", array generics);
        ("contracts", array contracts); ("type", value.syntax)] (value :: generics @ contracts) }
| NAMESPACE path=s_path members=s_declaration_body
    { make "namespace" $startpos $endpos [("name", path); ("declarations", array members)] members }
| kind=s_container_kind container_name=s_identifier generics=s_generics
  contracts=list(s_declaration_clause) members=s_declaration_body
    { make kind $startpos $endpos [("name", container_name); ("generics", array generics);
        ("contracts", array contracts); ("declarations", array members)] (generics @ contracts @ members) }
| IMPL generics=s_generics target=s_nonfunction_type COLON iface=s_constraint_bound
  contracts=list(s_declaration_clause) members=s_declaration_body
    { make "impl" $startpos $endpos
        [("target", target.syntax); ("interface", iface.syntax); ("generics", array generics);
         ("contracts", array contracts); ("declarations", array members)]
        (target :: iface :: generics @ contracts @ members) }
| RECORD record_name=s_identifier generics=s_generics parameters=s_parameter_list
  contracts=list(s_declaration_clause) tail=s_record_tail
    { make "record" $startpos $endpos [("name", record_name); ("generics", array generics);
        ("parameters", array parameters); ("contracts", array contracts); ("declarations", array tail)]
        (generics @ parameters @ contracts @ tail) }
| RECORD record_name=s_identifier generics=s_generics contracts=list(s_declaration_clause)
  members=s_declaration_body
    { make "record" $startpos $endpos [("name", record_name); ("generics", array generics);
        ("parameters", Array []); ("contracts", array contracts); ("declarations", array members)]
        (generics @ contracts @ members) }
| DISTINCT distinct_name=s_identifier generics=s_generics EQUAL value=s_nonfunction_type
  contracts=list(s_declaration_clause) tail=s_record_tail
    { make "distinct" $startpos $endpos [("name", distinct_name); ("generics", array generics);
        ("type", value.syntax); ("contracts", array contracts); ("declarations", array tail)]
        (value :: generics @ contracts @ tail) }
| kind=s_sum_kind sum_name=s_identifier generics=s_generics
  contracts=list(s_declaration_clause) LBRACE cases=list(s_constructor) RBRACE
    { make kind $startpos $endpos [("name", sum_name); ("generics", array generics);
        ("contracts", array contracts); ("constructors", array cases)] (generics @ contracts @ cases) }
| DOMAIN domain_name=s_identifier generics=s_generics contracts=list(s_declaration_clause)
  LBRACE entries=list(s_domain_entry) RBRACE
    { make "domain" $startpos $endpos [("name", domain_name); ("generics", array generics);
        ("contracts", array contracts); ("entries", array entries)] (generics @ contracts @ entries) }
| EFFECT effect_name=s_identifier generics=s_generics contracts=list(s_declaration_clause)
  LBRACE operations=list(s_effect_operation) RBRACE
    { make "effect" $startpos $endpos [("name", effect_name); ("generics", array generics);
        ("contracts", array contracts); ("operations", array operations)] (generics @ contracts @ operations) }
| EFFECTS effect_name=s_identifier EQUAL value=s_contract_expression canceled=option(s_effect_canceled) SEMICOLON
    { make "effect_set" $startpos $endpos
        [("name", effect_name); ("value", value.syntax); ("canceled_by", optional canceled)]
        (value :: children canceled) }
| VIEW view_name=s_identifier EQUAL parts=separated_nonempty_list(COMMA, s_view_part) SEMICOLON
    { make "view" $startpos $endpos [("name", view_name); ("parts", array parts)] parts }
| TYPE type_name=s_identifier generics=s_generics kind=option(s_kind_annotation)
  contracts=list(s_declaration_clause) definition=option(s_type_definition) SEMICOLON
    { make "associated_type" $startpos $endpos [("name", type_name); ("generics", array generics);
        ("kind_annotation", optional kind); ("contracts", array contracts);
        ("definition", optional definition)] (generics @ children kind @ contracts @ children definition) }
| UNIVERSE universe=s_identifier SEMICOLON
    { make "universe" $startpos $endpos [("name", universe)] [] }
| DEFINITION header=s_callable_sig contracts=list(s_declaration_clause) value=s_definition_body
    { let result, definition_name, generics, parameters = header in
      make "definition" $startpos $endpos [("name", definition_name); ("result", result.syntax);
        ("generics", array generics); ("parameters", array parameters); ("contracts", array contracts);
        ("value", value.syntax)] (result :: value :: generics @ parameters @ contracts) }
| kind=s_theorem_kind theorem_name=s_identifier generics=s_generics parameters=s_parameter_list
  pre=list(s_theorem_precontract) post=nonempty_list(s_theorem_ensures) body=s_theorem_body
    { (match body with
       | Some {syntax = Object (("kind", String "proof_by") :: _); _} when List.length post <> 1 ->
           refuse_syntax $startpos(body) "proof by requires exactly one ensures clause"
       | _ -> ());
      let contracts = pre @ post in
      make kind $startpos $endpos [("name", theorem_name); ("generics", array generics);
        ("parameters", array parameters); ("contracts", array contracts); ("body", optional body)]
        (generics @ parameters @ contracts @ children body) }
| kind=s_storage_kind value_type=s_type storage_name=s_identifier value=s_value_definition SEMICOLON
    { make kind $startpos $endpos [("name", storage_name); ("type", value_type.syntax);
        ("value", value.syntax)] [value_type; value] }
| kind=s_rule_kind rule_name=s_identifier parameters=s_parameter_list
  guard=option(s_guard) body=s_block
    { make kind $startpos $endpos [("name", rule_name); ("parameters", array parameters);
        ("guard", optional guard); ("body", body.syntax)] (body :: parameters @ children guard) }
| SCHEDULE schedule_name=s_identifier LBRACE rules=list(s_schedule_entry) RBRACE
    { make "schedule" $startpos $endpos [("name", schedule_name); ("rules", array rules)] rules }
| CYCLE value=s_expression SEMICOLON
    { make "cycle" $startpos $endpos [("value", value.syntax)] [value] }
| header=s_callable_header contracts=list(s_declaration_clause) body=s_function_body cancel=option(s_cancel)
    { let result, function_name, generics, parameters = header in
      make "function" $startpos $endpos [("name", function_name); ("result", result.syntax);
        ("generics", array generics); ("parameters", array parameters); ("contracts", array contracts);
        ("body", optional body); ("cancel", optional cancel)]
        (result :: generics @ parameters @ contracts @ children body @ children cancel) }
| value_type=s_type property_name=s_identifier contracts=list(s_obligation) FATARROW value=s_expression SEMICOLON
    { make "property" $startpos $endpos [("name", property_name); ("type", value_type.syntax);
        ("contracts", array contracts); ("value", value.syntax)]
        (value_type :: value :: contracts) }
| value_type=s_type field_name=s_identifier grade=option(s_grade) value=option(s_value_definition) SEMICOLON
    { make "field" $startpos $endpos [("name", field_name); ("type", value_type.syntax);
        ("grade", optional grade); ("value", optional value)]
        (value_type :: children grade @ children value) }

/* Functions keep an inlined header to disambiguate properties and fields; other callables share s_callable_sig. */
%inline s_callable_header:
  result=s_type callable_name=s_identifier generics=s_generics parameters=s_callable_parameters
    { result, callable_name, generics, parameters }
s_callable_sig:
  header=s_callable_header { header }
s_callable_parameters:
  s_parameter_open parameters=comma_list(s_parameter) RPAREN { parameters }
s_parameter_open:
  LPAREN | LAMBDA_OPEN { () }

s_as_identifier:
  AS value=s_identifier { value }
s_import_tail:
  { [], [] }
| visible=s_as_identifier { [("alias", visible)], [] }
| LBRACE items=comma_nonempty_list(s_import_item) RBRACE { [("items", array items)], items }
s_import_item:
  exported=s_identifier visible=option(s_as_identifier)
    { make "import_item" $startpos $endpos [("name", exported); ("alias", optional_json visible)] [] }

s_container_kind:
  INTERFACE { "interface" }
| MACHINE { "machine" } | HARDWARE { "hardware" }
s_sum_kind:
  UNION { "union" } | INDUCTIVE { "inductive" } | COINDUCTIVE { "coinductive" }
s_theorem_kind:
  THEOREM { "theorem" } | LEMMA { "lemma" }
s_theorem_precontract:
  role=s_theorem_precontract_role value=s_expression
    { make "contract" $startpos $endpos [("role", String role); ("value", value.syntax)] [value] }
| value=s_type_constraint { value }
s_theorem_precontract_role:
  REQUIRES { "requires" } | DECREASES { "decreases" }
s_theorem_ensures:
  ENSURES value=s_expression
    { let value = ensures_predicate $startpos(value) value in
      make "contract" $startpos $endpos [("role", String "ensures"); ("value", value.syntax)] [value] }
s_theorem_body:
  SEMICOLON { None } | PROOF body=s_block { Some body }
| PROOF body=s_proof_by { Some body }
s_proof_by:
  BY value=s_by_expression SEMICOLON
    { make "proof_by" $startpos $endpos [("value", value.syntax)] [value] }
s_definition_body:
  FATARROW value=s_expression SEMICOLON { value }
| LBRACE bindings=list(s_definition_binding) result=s_definition_return RBRACE
    { let statements = bindings @ [result] in
      make "block" $startpos $endpos [("statements", array statements)] statements }
s_definition_binding:
  LET binding=s_local_initializer SEMICOLON
    { let suffix, fields, parts = binding in
      make ("let" ^ suffix) $startpos $endpos fields parts }
s_definition_return:
  RETURN value=s_expression SEMICOLON
    { make "return" $startpos $endpos [("value", value.syntax)] [value] }
s_storage_kind:
  STATE { "state" } | REGISTER { "register" }
s_rule_kind:
  TRANSITION { "transition" } | RULE { "rule" }
s_declaration_body:
  LBRACE members=list(s_declaration) RBRACE { members }
s_paren_expression:
  LPAREN value=s_expression RPAREN { value }
s_guard:
  WHEN value=s_paren_expression { value }
s_schedule_entry:
  rule_name=s_path SEMICOLON { make "schedule_entry" $startpos $endpos [("name", rule_name)] [] }
s_record_tail:
  SEMICOLON { [] } | members=s_declaration_body { members }
s_type_definition:
  EQUAL value=s_type { value }
s_value_definition:
  EQUAL value=s_expression { value }
s_function_body:
  SEMICOLON { None } | value=s_block { Some value }
| FATARROW value=s_expression SEMICOLON
    { Some (make "expression_body" $startpos $endpos [("value", value.syntax)] [value]) }
s_cancel:
  ON CANCEL body=s_block { body }
s_constructor:
  constructor_name=s_identifier parameters=option(s_constructor_parameters) tail=s_constructor_tail SEMICOLON
    { let result, contracts = tail in
      let params = match parameters with
        | None -> []
        | Some (open_pos, []) ->
            refuse_syntax open_pos "nullary constructor declaration omits '()' (write 'Name;')"
        | Some (_, values) -> values in
      if not (is_constructor_spelling (name_text constructor_name)) then
        refuse_syntax $startpos(constructor_name) "constructor declaration requires an uppercase initial";
      make "constructor" $startpos $endpos [("name", constructor_name); ("parameters", array params);
        ("result", optional result); ("contracts", array contracts)] (params @ children result @ contracts) }
s_constructor_parameters:
  open_p=LPAREN values=comma_list(s_parameter) RPAREN { $startpos(open_p), values }
/* An effects clause after a bare callable result qualifies that callable.
   Group the result to put the effects clause on the constructor itself. */
s_constructor_tail:
  contracts=list(s_contract) { None, contracts }
| COLON result=s_nonfunction_type contracts=list(s_contract)
| COLON result=s_qualified_function_type contracts=list(s_obligation) { Some result, contracts }
s_view_part:
  value=s_expression grows=option(GROWS)
    { make "view_part" $startpos $endpos [("value", value.syntax); ("grows", Boolean (grows <> None))] [value] }
s_domain_entry:
  CARRIER value=s_type SEMICOLON
    { make "domain_entry" $startpos $endpos [("role", String "carrier"); ("value", value.syntax)] [value] }
| role=s_domain_role value=s_expression SEMICOLON
    { make "domain_entry" $startpos $endpos [("role", String role); ("value", value.syntax)] [value] }
s_domain_role:
  ZERO { "zero" } | ONE { "one" } | ADD { "add" } | MUL { "mul" }
| ADMITS { "admits" } | INTERPRET { "interpret" } | LAWS { "laws" }
s_effect_operation:
  header=s_callable_sig resumes=option(s_resumes) contracts=list(s_declaration_clause) SEMICOLON
    { let result, operation_name, generics, parameters = header in
      make "effect_operation" $startpos $endpos [("name", operation_name); ("result", result.syntax);
        ("generics", array generics); ("parameters", array parameters); ("resumes", optional resumes);
        ("contracts", array contracts)] (result :: generics @ parameters @ children resumes @ contracts) }
s_resumes:
  RESUMES value=s_paren_expression { value }

s_generics:
  { [] } | s_generic_open values=comma_nonempty_list(s_generic_parameter) GT { values }
s_generic_open:
  LT | ANGLE_GENERIC_OPEN { () }
s_generic_parameter:
  generic_name=s_identifier kind=option(s_kind_annotation)
    { make "generic_parameter" $startpos $endpos [("mode", String "type"); ("name", generic_name);
        ("type", optional kind)] (children kind) }
| GHOST value_type=s_type generic_name=s_identifier
    { make "generic_parameter" $startpos $endpos [("mode", String "ghost"); ("name", generic_name);
        ("type", value_type.syntax)] [value_type] }
| REGION lifetime=LIFETIME
    { make "generic_parameter" $startpos $endpos [("mode", String "region");
        ("name", name $startpos(lifetime) $endpos(lifetime) lifetime); ("type", Null)] [] }
| EFFECT generic_name=s_identifier
    { make "generic_parameter" $startpos $endpos [("mode", String "effect"); ("name", generic_name); ("type", Null)] [] }
| CAPTURES generic_name=s_identifier
    { make "generic_parameter" $startpos $endpos [("mode", String "captures"); ("name", generic_name); ("type", Null)] [] }
| GRADE generic_name=s_identifier COLON value_type=s_type
    { make "generic_parameter" $startpos $endpos [("mode", String "grade"); ("name", generic_name);
        ("type", value_type.syntax)] [value_type] }
s_kind_annotation:
  COLON value=s_nonfunction_type { value }

s_type:
  value=s_modified_type(s_any_type_atom) { value }
s_any_type_atom:
  value=s_type_atom | value=s_function_type { value }
%inline s_qualified_function_type:
  value=s_modified_type(s_function_type) { value }
%inline s_nonfunction_type:
  value=s_modified_type(s_type_atom) { value }
s_modified_type(base):
  value=base { value }
| prefixes=nonempty_list(s_type_prefix) value=base
    { apply_type_prefixes $endpos prefixes value }
s_type_prefix:
  modifier=s_type_modifier lifetime=option(s_loan_lifetime) { $startpos, modifier, lifetime }
s_type_modifier:
  value=s_type_only_modifier | value=s_loan_mode { value }
s_type_only_modifier:
  OWNED { "owned" } | GHOST { "ghost" } | TRACKED { "tracked" } | SCOPED { "scoped" }
s_loan_mode:
  IN { "in" } | REF { "ref" } | OUT { "out" } | SHARED REF { "shared_ref" }
s_loan_lifetime:
  s_generic_open value=LIFETIME GT
    { make "lifetime" $startpos $endpos [("name", name $startpos(value) $endpos(value) value)] [] }
s_type_atom:
  value=s_named_type(s_qualified_name(s_type_identifier)) | value=s_computed_type
| value=s_parenthesized_type(s_open_paren) { value }
s_named_type(path):
  type_name=path arguments=s_type_arguments
    { make "type" $startpos $endpos [("name", type_name); ("arguments", array arguments)] arguments }
/* Local annotations require ANNOTATION_OPEN for the same group and tuple rules. */
s_parenthesized_type(opening):
  opening body=s_parenthesized_type_body { body $startpos }
s_parenthesized_type_body:
  value=s_type RPAREN
    { fun first -> make "group_type" first $endpos [("type", value.syntax)] [value] }
| first=s_type COMMA rest=separated_nonempty_list(COMMA, s_type) RPAREN
    { let types = first :: rest in
      fun first_pos -> make "tuple_type" first_pos $endpos [("types", array types)] types }
s_computed_type:
  TYPE LBRACKET value=s_expression RBRACKET
    { make "computed_type" $startpos $endpos [("value", value.syntax)] [value] }
s_open_paren:
  LPAREN | ANNOTATION_OPEN | LAMBDA_OPEN { () }
s_parameter_list:
  LPAREN parameters=comma_list(s_parameter) RPAREN { parameters }
s_function_type:
  mode=s_function_mode generics=s_generics parameters=s_parameter_list ARROW result=s_nonfunction_type
  captures=option(s_capture_type) effects=loption(s_type_effects) contracts=loption(s_callable_contracts)
    { make "function_type" $startpos $endpos [("mode", String mode); ("generics", array generics); ("parameters", array parameters);
        ("result", result.syntax); ("captures", optional captures);
        ("effects", array effects);
        ("contracts", array contracts)]
        (result :: generics @ parameters @ children captures @ contracts @ effects) }
s_callable_contracts:
  WITH LBRACE contracts=list(terminated(s_contract, SEMICOLON)) RBRACE { contracts }
s_function_mode:
  FN { "Fn" } | FNMUT { "FnMut" } | FNONCE { "FnOnce" }
s_capture_type:
  CAPTURES capture=s_path { make "capture" $startpos $endpos [("name", capture)] [] }
s_type_effects:
  EFFECTS s_open_paren effects=comma_list(s_type) RPAREN { effects }
| EFFECT_ARROW value=s_named_type(s_qualified_name(s_type_identifier)) { [value] }
| EFFECT_ARROW s_open_paren effects=comma_nonempty_list(s_type) RPAREN { effects }
s_effect_canceled:
  CANCELED BY value=s_contract_expression { value }
s_type_arguments:
  { [] } | s_generic_open values=comma_nonempty_list(s_type_argument) GT { values }
s_type_argument:
  value=s_generic_type | value=s_operator_value { value }
| TYPE value=s_type { make "type_argument" $startpos $endpos [("type", value.syntax)] [value] }
| value=s_literal | value=s_hole { value }
| value=LIFETIME { make "lifetime" $startpos $endpos [("name", name $startpos $endpos value)] [] }
| LPAREN value=s_expression RPAREN { make "group" $startpos $endpos [("value", value.syntax)] [value] }
/* Bare parentheses in generic arguments remain value syntax. Structural types
   have an explicit `type` introducer. */
%inline s_generic_type:
  value=s_modified_type(s_generic_type_atom) { value }
s_generic_type_atom:
  value=s_named_type(s_qualified_name(s_type_identifier))
| value=s_computed_type | value=s_function_type { value }
s_parameter:
  constant=option(CONST) value_type=s_type parameter_name=option(s_identifier) grade=option(s_grade)
    { make "parameter" $symbolstartpos $endpos
        ([("name", optional_json parameter_name);
          ("type", value_type.syntax); ("grade", optional grade)] @ const_fields constant)
        (value_type :: children grade) }
s_grade:
  AT value=s_expression { value }
s_declaration_clause:
  value=s_contract | value=s_type_constraint { value }
s_type_constraint:
  WHERE parameter=s_identifier COLON bounds=separated_nonempty_list(COMMA, s_constraint_bound)
    { make "type_constraint" $startpos $endpos [("parameter", parameter); ("bounds", array bounds)] bounds }
s_constraint_bound:
  value=s_named_type(s_qualified_name(s_type_identifier)) { value }
s_contract:
  value=s_obligation { value }
| s_effect_introducer values=separated_nonempty_list(COMMA, s_contract_expression)
    { make "effects" $startpos $endpos [("values", array values)] values }
%inline s_effect_introducer:
  EFFECTS | EFFECT_ARROW { () }
s_obligation:
  role=s_contract_role value=s_contract_expression
    { let value = if role = "ensures" then ensures_predicate $startpos(value) value else value in
      make "contract" $startpos $endpos [("role", String role); ("value", value.syntax)] [value] }
| INVARIANT value=s_contract_expression
    { make "contract" $startpos $endpos [("role", String "invariant"); ("value", value.syntax)] [value] }
| INVARIANT clause=s_identifier COLON value=s_contract_expression
    { make "contract" $startpos $endpos [("role", String "invariant"); ("name", clause); ("value", value.syntax)] [value] }
s_contract_role:
  REQUIRES { "requires" } | ENSURES { "ensures" } | RESTORES { "restores" }
| DECREASES { "decreases" } | PROGRESS { "progress" }

s_block:
  LBRACE statements=list(s_statement) RBRACE
    { make "block" $startpos $endpos [("statements", array statements)] statements }

/* Matched and unmatched statements make nearest-else association structural. */
%inline s_statement:
  value=s_statement_with(s_simple_statement) { value }
s_if_condition:
  IF s_open_paren condition=s_expression RPAREN { condition }
s_statement_with(simple):
  value=s_closed_statement_with(simple) | value=s_open_statement_with(simple) { value }
s_closed_statement_with(simple):
  value=simple { value }
| condition=s_if_condition yes=s_closed_statement_with(simple) ELSE no=s_closed_statement_with(simple)
    { make "if" $startpos $endpos [("condition", condition.syntax); ("then", yes.syntax); ("else", no.syntax)] [condition; yes; no] }
s_open_statement_with(simple):
  condition=s_if_condition yes=s_statement_with(simple)
    { make "if" $startpos $endpos [("condition", condition.syntax); ("then", yes.syntax); ("else", Null)] [condition; yes] }
| condition=s_if_condition yes=s_closed_statement_with(simple) ELSE no=s_open_statement_with(simple)
    { make "if" $startpos $endpos [("condition", condition.syntax); ("then", yes.syntax); ("else", no.syntax)] [condition; yes; no] }
s_simple_statement:
  value=s_nonempty_simple_statement { value }
| parts=s_empty_match
    { let value, motive = parts in
      make "match" $startpos $endpos [("value", value.syntax); ("motive", optional motive);
        ("cases", Array [])] (value :: children motive) }
s_nonempty_simple_statement:
  value=s_block { value }
| CONST value_type=s_type constant_name=s_identifier value=s_value_definition SEMICOLON
    { make "constant_local" $startpos $endpos [("name", constant_name); ("type", value_type.syntax);
        ("value", value.syntax)] [value_type; value] }
| WHILE condition=s_paren_expression loop=s_loop_tail
    { let contracts, body = loop in
      make "while" $startpos $endpos [("condition", condition.syntax); ("contracts", array contracts); ("body", body.syntax)]
        (condition :: body :: contracts) }
| FOREACH LPAREN mode=s_iteration_mode binding=s_iteration_binding IN collection=s_expression RPAREN
  loop=s_loop_tail
    { let contracts, body = loop in
      let binding_name, annotation, grade = binding in
      if mode = "value" && annotation = None && is_range collection.syntax then
        make "foreach" $startpos $endpos
          ([("name", binding_name); ("range", collection.syntax);
            ("contracts", array contracts); ("body", body.syntax)] @ grade_fields grade)
          (collection :: body :: contracts @ children grade)
      else make "foreach_collection" $startpos $endpos
        ([("name", binding_name); ("type", optional annotation); ("mode", String mode);
          ("collection", collection.syntax); ("contracts", array contracts); ("body", body.syntax)]
         @ grade_fields grade)
        (children annotation @ collection :: body :: contracts @ children grade) }
| kind=s_local_kind binding=s_local_initializer SEMICOLON
    { let suffix, fields, parts = binding in
      make (kind ^ suffix) $startpos $endpos fields parts }
| kind=s_local_kind pattern=s_local_pattern tail=s_else_tail
    { let value, otherwise = tail in
      make (kind ^ "_else") $startpos $endpos
        [("pattern", pattern.syntax); ("value", value.syntax); ("else", otherwise.syntax)]
        [pattern; value; otherwise] }
| kind=s_local_kind pattern=s_else_pin_pattern tail=s_else_tail
    { let value, otherwise = tail in
      make (kind ^ "_else") $startpos $endpos
        [("pattern", pattern.syntax); ("value", value.syntax); ("else", otherwise.syntax)]
        [pattern; value; otherwise] }
| s_typed_initializer SEMICOLON { refuse_bare_local $startpos }
| RETURN value=option(s_expression) SEMICOLON
    { make "return" $startpos $endpos [("value", optional value)] (children value) }
| BREAK SEMICOLON { make "break" $startpos $endpos [] [] }
| CONTINUE SEMICOLON { make "continue" $startpos $endpos [] [] }
| PROOF body=s_block { make "proof" $startpos $endpos [("body", body.syntax)] [body] }
| ASSERT value=s_expression justification=s_assert_tail
    { let by_node, parts = justification in
      make "assert" $startpos $endpos [("value", value.syntax); ("by", by_node)] (value :: parts) }
| SCOPE values=s_resource_list body=s_block
    { make "scope" $startpos $endpos [("resources", array values); ("body", body.syntax)] (body :: values) }
| USING binding=s_using_binding SEMICOLON
    { make "using" $startpos $endpos [("binding", binding.syntax)] [binding] }
| USING s_open_paren binding=s_using_block_binding RPAREN body=s_block
    { make "using_block" $startpos $endpos
        [("binding", binding.syntax); ("body", body.syntax)] [binding; body] }
| OPEN values=s_resource_list clauses=s_lifts body=s_block
    { make "open_invariant" $startpos $endpos [("resources", array values); ("lifts", Array clauses);
        ("body", body.syntax)] (body :: values) }
| EFFECTS s_open_paren values=separated_nonempty_list(COMMA, s_contract_expression) RPAREN body=s_block
    { make "effects_block" $startpos $endpos
        [("values", array values); ("body", body.syntax)] (body :: values) }
| parts=s_match_head cases=nonempty_list(s_match_case) RBRACE
    { let value, motive = parts in
      make "match" $startpos $endpos [("value", value.syntax); ("motive", optional motive);
        ("cases", array cases)] (value :: children motive @ cases) }
| NEXT target=s_next_place value=s_value_definition SEMICOLON
    { make "next" $startpos $endpos [("target", target.syntax); ("value", value.syntax)] [target; value] }
| target=s_statement_expression operator=s_assignment value=s_expression SEMICOLON
    { make "assignment" $startpos $endpos [("target", target.syntax); ("operator", operator); ("value", value.syntax)] [target; value] }
| value=s_statement_expression SEMICOLON
    { make "expression_statement" $startpos $endpos [("value", value.syntax)] [value] }
s_annotation_type:
  value=s_annotation_type_atom { value }
| modifier=s_type_only_modifier lifetime=option(s_loan_lifetime) value=s_annotation_type
    { make "modified_type" $startpos $endpos [("modifier", String modifier);
        ("lifetime", optional lifetime); ("type", value.syntax)] (value :: children lifetime) }
| modifier=s_loan_mode lifetime=ioption(s_loan_lifetime) value=s_annotation_type
    { make "modified_type" $startpos $endpos [("modifier", String modifier);
        ("lifetime", optional lifetime); ("type", value.syntax)] (value :: children lifetime) }
s_annotation_type_atom:
  value=s_named_type(s_annotation_path) | value=s_computed_type | value=s_function_type
| value=s_parenthesized_type(ANNOTATION_OPEN) { value }
s_loop_tail:
  contracts=list(s_contract) body=s_block { contracts, body }
s_iteration_mode:
  LET { "value" } | IN { "in" } | REF { "ref" }
s_iteration_binding:
  binding_name=s_identifier grade=option(s_grade) { binding_name, None, grade }
| annotation=s_type binding_name=s_identifier grade=option(s_grade) { binding_name, Some annotation, grade }
s_assert_tail:
  SEMICOLON { Null, [] }
| BY justification=s_by_expression SEMICOLON
| BY justification=s_block { justification.syntax, [justification] }
s_by_expression:
  value=s_expression { contextual_witness $startpos value }
s_resource_list:
  LPAREN values=comma_list(s_expression) RPAREN { values }
s_lifts:
  LIFTS clauses=comma_nonempty_list(s_identifier) { clauses }
s_annotation_path:
  first=ANNOTATION_NAME rest=list(s_path_segment)
    { name $startpos $endpos (String.concat "." (first :: rest)) }
s_path_segment:
  DOT value=s_identifier { name_text value }
%inline s_local_kind:
  LET { "let" } | VAR { "var" }
s_using_kind:
  LET { "let" } | VAR { "var" }
s_using_binding:
  kind=s_using_kind initialized=s_local_initializer
    { let suffix, fields, parts = initialized in
      make (kind ^ suffix) $startpos $endpos fields parts }
s_using_block_binding:
  LET initialized=s_local_initializer
    { let suffix, fields, parts = initialized in
      make ("let" ^ suffix) $startpos $endpos fields parts }
s_else_tail:
  value=s_value_definition ELSE otherwise=s_block { value, otherwise }
/* The statement or expression supplies the surrounding keyword, terminator and span. */
s_local_initializer:
  binding_name=s_identifier grade=option(s_grade) value=s_value_definition
    { "", [("name", binding_name); ("type", Null);
        ("grade", optional grade); ("value", value.syntax)], value :: children grade }
| binding=s_typed_initializer
    { let fields, parts = binding in "", fields, parts }
| pattern=s_local_pattern value=s_value_definition
    { "_pattern", [("pattern", pattern.syntax); ("value", value.syntax)], [pattern; value] }
%inline s_typed_initializer:
  value_type=s_annotation_type binding_name=s_identifier grade=option(s_grade) value=s_value_definition
    { [("name", binding_name); ("type", value_type.syntax);
       ("grade", optional grade); ("value", value.syntax)], value_type :: value :: children grade }
s_assignment:
  EQUAL { name $startpos $endpos "=" } | PLUS_ASSIGN { name $startpos $endpos "+=" }
| MINUS_ASSIGN { name $startpos $endpos "-=" } | STAR_ASSIGN { name $startpos $endpos "*=" }
| SLASH_ASSIGN { name $startpos $endpos "/=" } | MOD_ASSIGN { name $startpos $endpos "%=" }
s_match_arm_head:
  pattern=s_arm_pattern guard=option(s_expression_guard) FATARROW { pattern, guard }
s_arm_pattern:
  first=s_pattern rest=list(s_alternative_pattern)
    { match rest with
      | [] -> first
      | _ -> let patterns = first :: rest in
          require_closed_patterns $startpos patterns;
          make "or_pattern" $startpos $endpos [("patterns", array patterns)] patterns }
s_alternative_pattern:
  PATTERN_OR pattern=s_pattern { pattern }
s_match_case:
  arm=s_match_arm_head statement=s_statement_with(s_nonempty_simple_statement) option(COMMA)
    { let pattern, guard = arm in
      make "case" $startpos $endpos(statement)
        ([("pattern", pattern.syntax); ("statements", array [statement])] @ optional_field "guard" guard)
        (pattern :: statement :: children guard) }
s_match_motive:
  AS scrutinee=s_identifier grade=option(s_grade) COLON value_type=s_type
    { make "match_motive" $startpos $endpos
        ([("name", scrutinee); ("type", value_type.syntax)] @ grade_fields grade)
        (value_type :: children grade) }
s_match_expression_case:
  arm=s_match_arm_head value=s_expression
    { let pattern, guard = arm in
      make "expression_case" $startpos $endpos
        ([("pattern", pattern.syntax); ("value", value.syntax)] @ optional_field "guard" guard)
        (pattern :: value :: children guard) }
s_expression_guard:
  WHEN value=s_contract_expression { value }
/* Sharing the header avoids competing empty case-list reductions while sharing
   scrutinee/motive parsing across empty, statement, and expression matches. */
s_match_head:
  MATCH value=s_paren_expression motive=option(s_match_motive) LBRACE
    { value, motive }
s_empty_match:
  parts=s_match_head RBRACE { parts }
s_as_pattern(atom):
  value=atom { value }
| pattern=s_as_pattern(atom) tail=s_pattern_as_tail
    { let binder, grade = tail in build_as_pattern $startpos $endpos pattern binder grade }
s_pattern_as_tail:
  AS binder=s_identifier grade=option(s_pattern_grade) { binder, grade }
%inline s_pattern:
  value=s_as_pattern(s_pattern_atom) { value }
s_pattern_atom:
  target=s_path values=option(s_pattern_arguments) grade=option(s_pattern_grade)
    { build_pattern $startpos $endpos target values grade }
| value=s_product_pattern { value }
| value=s_pin_pattern { value }
| payload=s_literal_payload
    { let kind, fields = payload in make (kind ^ "_pattern") $startpos $endpos fields [] }
s_pin_pattern:
  EQ value=s_bit_or
    { make "pin_pattern" $startpos $endpos [("value", value.syntax)] [value] }
s_pattern_grade:
  AT value=s_range { value }
s_pattern_arguments:
  s_parameter_open values=comma_list(s_pattern_argument) RPAREN { values }
s_pattern_argument:
  pattern=s_pattern { pattern }
| label=s_identifier COLON pattern=s_pattern
    { make "labeled_pattern" $startpos $endpos [("label", label); ("pattern", pattern.syntax)] [pattern] }
/* A bare local name is an inferred binder. A constructor pattern here needs
   arguments or a qualified path. */
%inline s_local_pattern:
  value=s_as_pattern(s_local_pattern_atom) { value }
s_local_pattern_atom:
  value=s_product_pattern { value }
| first=s_value_identifier values=s_pattern_arguments
    { build_pattern $startpos $endpos first (Some values) None }
| first=s_value_identifier rest=nonempty_list(s_path_segment) values=option(s_pattern_arguments)
    { let target = name $startpos(first) $endpos(rest) (String.concat "." (name_text first :: rest)) in
      build_pattern $startpos $endpos target values None }
%inline s_else_pin_pattern:
  value=s_as_pattern(s_pin_pattern) { value }
s_product_pattern:
  s_parameter_open RPAREN { make "unit_pattern" $startpos $endpos [] [] }
| s_parameter_open value=s_pattern RPAREN
    { make "group_pattern" $startpos $endpos [("pattern", value.syntax)] [value] }
| s_parameter_open first=s_pattern COMMA rest=separated_nonempty_list(COMMA, s_pattern) RPAREN
    { let patterns = first :: rest in make "tuple_pattern" $startpos $endpos [("patterns", array patterns)] patterns }

s_expression:
  value=s_statement_expression { value }
| condition=s_if_condition yes=s_expression ELSE no=s_expression
    { make "if_expression" $startpos $endpos [("condition", condition.syntax);
        ("then", yes.syntax); ("else", no.syntax)] [condition; yes; no] }
s_statement_expression:
  value=s_implication { value }
| LET initialized=s_local_initializer IN body=s_expression
    { let suffix, fields, parts = initialized in
      let binding = make ("let" ^ suffix) $startpos $endpos(initialized) fields parts in
      make "let_expression" $startpos $endpos
        [("binding", binding.syntax); ("body", body.syntax)] [binding; body] }
| parts=s_empty_match
    { let value, motive = parts in
      make "match_expression" $startpos $endpos [("value", value.syntax); ("motive", optional motive);
        ("cases", Array [])] (value :: children motive) }
| TYPE value=s_nonfunction_type
    { make "type_expression" $startpos $endpos [("type", value.syntax)] [value] }
| signature=s_function_type body=s_arrow_body
    { make "typed_lambda" $startpos $endpos [("signature", signature.syntax); ("body", body.syntax)] [signature; body] }
| quantifier=s_quantifier_kind s_parameter_open parameters=comma_nonempty_list(s_parameter) RPAREN
  guard=option(s_expression_guard) FATARROW value=s_expression
    { make "quantifier" $startpos $endpos
        ([("quantifier", String quantifier); ("parameters", array parameters); ("value", value.syntax)]
         @ optional_field "guard" guard)
        (value :: parameters @ children guard) }
| LAMBDA_OPEN parameters=comma_list(s_lambda_parameter) RPAREN body=s_arrow_body
    { make "lambda" $startpos $endpos [("parameters", array parameters); ("body", body.syntax)] (body :: parameters) }
| parameter_name=s_value_identifier body=s_arrow_body
    { let parameter = make "lambda_parameter" $startpos(parameter_name) $endpos(parameter_name)
        [("type", Null); ("name", parameter_name); ("grade", Null)] [] in
      make "lambda" $startpos $endpos [("parameters", array [parameter]); ("body", body.syntax)] [body; parameter] }
s_quantifier_kind:
  FORALL { "forall" } | EXISTS { "exists" }
s_lambda_parameter:
  constant=option(CONST) value_type=s_annotation_type parameter_name=s_identifier grade=option(s_grade)
    { make "lambda_parameter" $symbolstartpos $endpos
        ([("type", value_type.syntax); ("name", parameter_name);
          ("grade", optional grade)] @ const_fields constant) (value_type :: children grade) }
| parameter_name=s_value_identifier grade=option(s_grade)
    { make "lambda_parameter" $startpos $endpos [("type", Null); ("name", parameter_name);
        ("grade", optional grade)] (children grade) }
s_arrow_body:
  FATARROW body=s_lambda_body { body }
s_lambda_body:
  value=s_expression | value=s_block { value }
/* Recursing on the left or right gives the corresponding associativity. Ranges
   allow a single operator at their level; comparisons accept monotonic chains.
   Lead combinators forbid LAMBDA_OPEN only at the leading token of
   s_statement_expression while sharing the canonical hierarchy everywhere else. */
left_binary(operand, operator):
  value=operand { value }
| left=left_binary(operand, operator) op=operator right=operand
    { binary $startpos $endpos op left right }
left_binary_lead(head, tail, operator):
  value=head { value }
| left=left_binary_lead(head, tail, operator) op=operator right=tail
    { binary $startpos $endpos op left right }
right_binary(operand, operator):
  value=operand { value }
| left=operand op=operator right=right_binary(operand, operator)
    { binary $startpos $endpos op left right }
right_binary_lead(head, tail, operator):
  value=head { value }
| left=head op=operator right=right_binary(tail, operator)
    { binary $startpos $endpos op left right }
/* Ordinary obligation and effects clauses use the canonical operator grammar.
   Parenthesize a lambda, quantifier, local binding or type value to use it in these clauses. */
%inline s_contract_expression:
  value=right_binary(s_disjunction, s_implication_operator) { value }
%inline s_implication:
  value=right_binary_lead(s_lead_disjunction, s_disjunction, s_implication_operator) { value }
s_implication_operator:
  IMPLIES { name $startpos $endpos "==>" } | IFF { name $startpos $endpos "<==>" }
s_disjunction:
  value=left_binary(s_conjunction, s_disjunction_operator) { value }
s_lead_disjunction:
  value=left_binary_lead(s_lead_conjunction, s_conjunction, s_disjunction_operator) { value }
s_disjunction_operator:
  OR { name $startpos $endpos "||" }
s_conjunction:
  value=left_binary(s_comparison, s_conjunction_operator) { value }
s_lead_conjunction:
  value=left_binary_lead(s_lead_comparison, s_comparison, s_conjunction_operator) { value }
s_conjunction_operator:
  AND { name $startpos $endpos "&&" }
s_comparison:
  value=s_pipe { value }
| left=s_pipe tail=nonempty_list(s_comparison_tail)
    { build_comparison $startpos $endpos left tail }
| value=s_pipe IS pattern=s_is_pattern
    { make "is" $startpos $endpos [("value", value.syntax); ("pattern", pattern.syntax)] [value; pattern] }
s_lead_comparison:
  value=s_lead_pipe { value }
| left=s_lead_pipe tail=nonempty_list(s_comparison_tail)
    { build_comparison $startpos $endpos left tail }
| value=s_lead_pipe IS pattern=s_is_pattern
    { make "is" $startpos $endpos [("value", value.syntax); ("pattern", pattern.syntax)] [value; pattern] }
s_is_pattern:
  pattern=s_pattern { pattern }
| PATTERN_NOT pattern=s_pattern
    { require_closed_patterns $startpos [pattern];
      make "not_pattern" $startpos $endpos [("pattern", pattern.syntax)] [pattern] }
s_comparison_tail:
  op=comparison_operator right=s_pipe { op, right }
s_pipe:
  value=s_range { value }
| left=s_pipe PIPE right=s_range
    { make "pipe" $startpos $endpos [("left", left.syntax); ("right", right.syntax)] [left; right] }
s_lead_pipe:
  value=s_lead_range { value }
| left=s_lead_pipe PIPE right=s_range
    { make "pipe" $startpos $endpos [("left", left.syntax); ("right", right.syntax)] [left; right] }
s_range:
  value=s_bit_or { value }
| left=s_bit_or RANGE right=s_bit_or
    { make "range" $startpos $endpos [("start", left.syntax); ("end", right.syntax)] [left; right] }
s_lead_range:
  value=s_lead_bit_or { value }
| left=s_lead_bit_or RANGE right=s_bit_or
    { make "range" $startpos $endpos [("start", left.syntax); ("end", right.syntax)] [left; right] }
s_bit_or:
  value=left_binary(s_bit_xor, s_bit_or_operator) { value }
s_lead_bit_or:
  value=left_binary_lead(s_lead_bit_xor, s_bit_xor, s_bit_or_operator) { value }
s_bit_or_operator:
  BAR { name $startpos $endpos "|" }
s_bit_xor:
  value=left_binary(s_bit_and, s_bit_xor_operator) { value }
s_lead_bit_xor:
  value=left_binary_lead(s_lead_bit_and, s_bit_and, s_bit_xor_operator) { value }
s_bit_xor_operator:
  CARET { name $startpos $endpos "^" }
s_bit_and:
  value=left_binary(s_sum, s_bit_and_operator) { value }
s_lead_bit_and:
  value=left_binary_lead(s_lead_sum, s_sum, s_bit_and_operator) { value }
s_bit_and_operator:
  AMP { name $startpos $endpos "&" }
/* Keeping the arithmetic aliases as reductions reduces generated code size. */
s_sum:
  value=left_binary(s_product, s_sum_operator) { value }
s_lead_sum:
  value=left_binary_lead(s_lead_product, s_product, s_sum_operator) { value }
s_sum_operator:
  value=plus_operator { value } | MINUS { name $startpos $endpos "-" }
s_product:
  value=left_binary(s_unary, s_product_operator) { value }
s_lead_product:
  value=left_binary_lead(s_lead_unary, s_unary, s_product_operator) { value }
s_product_operator:
  value=star_operator { value } | SLASH { name $startpos $endpos "/" }
| PERCENT { name $startpos $endpos "%" }
s_unary:
  value=s_prefix { value }
| value=s_unary updates=s_with_updates
    { make "with_expression" $startpos $endpos
        [("value", value.syntax); ("updates", array updates)] (value :: updates) }
s_lead_unary:
  value=s_lead_prefix { value }
| value=s_lead_unary updates=s_with_updates
    { make "with_expression" $startpos $endpos
        [("value", value.syntax); ("updates", array updates)] (value :: updates) }
s_with_updates:
  WITH LBRACE updates=comma_nonempty_list(s_field_update) RBRACE { updates }
s_prefix:
  value=s_postfix | value=s_prefix_app { value }
s_lead_prefix:
  value=s_lead_postfix | value=s_prefix_app { value }
s_prefix_app:
  operator=s_expr_unary_operator value=s_prefix
    { make "unary" $startpos $endpos [("operator", operator); ("value", value.syntax)] [value] }
| operator=s_loan_mode value=s_prefix
    { make "unary" $startpos $endpos
        [("operator", name $startpos(operator) $endpos(operator) operator); ("value", value.syntax)] [value] }
| DISPOSE value=s_prefix
    { make "dispose" $startpos $endpos [("value", value.syntax)] [value] }
| RESUME continuation=s_identifier s_parameter_open value=s_expression RPAREN
    { make "resume" $startpos $endpos [("continuation", continuation); ("value", value.syntax)] [value] }
s_next_place:
  value=s_value_identifier { make "name" $startpos $endpos [("name", value)] [] }
| value=s_next_place DOT member=s_identifier
    { make "member" $startpos $endpos [("value", value.syntax); ("name", member)] [value] }
| value=s_next_place LBRACKET index=s_expression RBRACKET
    { make "index" $startpos $endpos [("value", value.syntax); ("index", index.syntax)] [value; index] }
s_field_update:
  field_name=s_path value=s_value_definition
    { make "field_update" $startpos $endpos [("name", field_name); ("value", value.syntax)] [value] }
s_expr_unary_operator:
  MINUS { name $startpos $endpos "-" } | value=negation_operator { value }
| TILDE { name $startpos $endpos "~" } | MOVE { name $startpos $endpos "move" }
| STAR { name $startpos $endpos "*" } | AMP { name $startpos $endpos "&" }
| AWAIT { name $startpos $endpos "await" } | SPAWN { name $startpos $endpos "spawn" }
| COMMIT { name $startpos $endpos "commit" }
s_postfix:
  value=s_atom { value }
| value=s_postfix suffix=s_postfix_suffix { suffix $startpos value }
s_lead_postfix:
  value=s_lead_atom { value }
| value=s_lead_postfix suffix=s_postfix_suffix { suffix $startpos value }
s_postfix_suffix:
  s_parameter_open arguments=comma_list(call_argument(s_argument_value, s_identifier)) RPAREN
    { fun first callee -> make "call" first $endpos [("callee", callee.syntax); ("arguments", array arguments)] (callee :: arguments) }
| DOT member=s_identifier
    { fun first value -> make "member" first $endpos [("value", value.syntax); ("name", member)] [value] }
| LBRACKET index=s_expression RBRACKET
    { fun first value -> make "index" first $endpos [("value", value.syntax); ("index", index.syntax)] [value; index] }
| ANGLE_GENERIC_OPEN arguments=comma_nonempty_list(s_type_argument) GT
    { fun first value -> make "generic_application" first $endpos [("value", value.syntax); ("arguments", array arguments)] (value :: arguments) }
| QUESTION
    { fun first value -> make "propagate" first $endpos [("value", value.syntax)] [value] }
s_argument_value:
  value=s_expression { value }
| OUT VAR binder=s_identifier
    { make "out_variable" $startpos $endpos [("name", binder)] [] }
| OUT LET binder=s_identifier
    { make "out_variable" $startpos $endpos [("name", binder); ("immutable", Boolean true)] [] }
s_atom:
  value=s_nonparen_atom | value=s_paren_atom(s_parameter_open) { value }
s_lead_atom:
  value=s_nonparen_atom | value=s_paren_atom(LPAREN) { value }
s_nonparen_atom:
  value=s_literal { value }
| value=INTERPOLATED_STRING
    { let spelling, holes = value in
      make "interpolated_string" $startpos $endpos [("value", String spelling); ("holes", array holes)] holes }
| value=s_hole { value }
| DOLLAR { make "pipe_placeholder" $startpos $endpos [] [] }
| value=s_value_identifier { make "name" $startpos $endpos [("name", value)] [] }
| parts=s_match_head cases=comma_nonempty_list(s_match_expression_case) RBRACE
    { let value, motive = parts in
      make "match_expression" $startpos $endpos [("value", value.syntax); ("motive", optional motive);
        ("cases", array cases)] (value :: children motive @ cases) }
| kind=s_handle_kind shallow=option(SHALLOW) value=s_paren_expression
  capability=option(s_as_identifier) LBRACE clauses=comma_list(s_handler_clause) RBRACE
    { make kind $startpos $endpos [("shallow", Boolean (shallow <> None));
        ("value", value.syntax); ("capability", optional_json capability);
        ("clauses", array clauses)] (value :: clauses) }
s_paren_atom(opening):
  opening body=s_paren_atom_body { body $startpos }
s_paren_atom_body:
  RPAREN { fun first -> make "unit" first $endpos [] [] }
| op=s_symbolic_operator RPAREN { fun first -> make "operator" first $endpos [("name", op)] [] }
| value=s_expression RPAREN { fun first -> make "group" first $endpos [("value", value.syntax)] [value] }
| first=s_expression COMMA rest=separated_nonempty_list(COMMA, s_expression) RPAREN
    { let values = first :: rest in fun first_pos -> make "tuple" first_pos $endpos [("values", array values)] values }
s_literal:
  payload=s_literal_payload
    { let kind, fields = payload in make kind $startpos $endpos fields [] }
s_literal_payload:
  value=DECIMAL { "nat", [("value", String value); ("suffix", String "")] }
| value=NUMBER { let digits, suffix = value in "nat", [("value", String digits); ("suffix", String suffix)] }
| value=STRING { "string", [("value", String value)] }
| value=CHARACTER { "character", [("value", String value)] }
| TRUE { "bool", [("value", Boolean true)] }
| FALSE { "bool", [("value", Boolean false)] }
s_hole:
  value=HOLE { make "hole" $startpos $endpos [("name", name $startpos $endpos value)] [] }
s_handle_kind:
  HANDLE { "handle" } | REHANDLE { "rehandle" }
s_handler_clause:
  operation_name=s_path parameters=comma_identifier_list WITH
  continuation=s_identifier body=s_arrow_body
    { make "operation_clause" $startpos $endpos [("name", operation_name);
        ("parameters", Array parameters); ("continuation", continuation); ("body", body.syntax)] [body] }
| kind=s_terminal_clause_kind binder=s_identifier body=s_arrow_body
    { make kind $startpos $endpos [("name", binder); ("body", body.syntax)] [body] }
comma_identifier_list:
  LPAREN parameters=comma_list(s_identifier) RPAREN { parameters }
s_terminal_clause_kind:
  RETURN { "return_clause" } | DISPOSE { "disposal_clause" }
s_operator_value:
  LPAREN op=s_symbolic_operator RPAREN
    { make "operator" $startpos $endpos [("name", op)] [] }
s_symbolic_operator:
  value=s_implication_operator | value=s_disjunction_operator | value=s_conjunction_operator
| value=comparison_operator | value=s_bit_or_operator | value=s_bit_xor_operator
| value=s_bit_and_operator | value=s_sum_operator | value=s_product_operator { value }
| value=negation_operator { value } | TILDE { name $startpos $endpos "~" }

/* Nonempty comma-delimited lists may end in one comma. Product productions
   deliberately keep the non-trailing list combinator and their two-item floor. */
comma_list(item):
  { [] }
| values=comma_nonempty_list(item) { values }
comma_nonempty_list(item):
  first=item rest=comma_tail(item) { first :: rest }
comma_tail(item):
  { [] }
| COMMA { [] }
| COMMA first=item rest=comma_tail(item) { first :: rest }
