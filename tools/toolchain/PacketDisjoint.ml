(* SPDX-License-Identifier: Apache-2.0 *)

(* Inspect the [framing call](PacketHeader.ml) target, including the
   short-circuit test and both orders of the two interval endpoints. *)
let observe program =
  observe program;
  let id, f = internal program "holdfast_span_disjoint" in
  let _, validator = internal program "PrepareAndValidatePacket" in
  if f.fn_comp <> validator.fn_comp || f.fn_vars <> [] || f.fn_callconv <> AST.cc_default
  then failwith "unexpected disjointness helper environment";
  let out = open_out_bin "packet-disjoint.txt" in
  let emit fmt = Printf.fprintf out fmt in
  let simple = expression { f with fn_temps = f.fn_params @ f.fn_temps } in
  let declarations values =
    String.concat " " (List.map (fun (id,t) -> simple (Etempvar (id,t))) values) in
  let rec expr e =
    let typed op = op ^ ":" ^ (match typeof e with
      | Tint (IBool, Signed, attr) when attr = noattr -> "bool"
      | t -> ty t) in
    match e with
    | Econst_int (n, _) -> typed (Int32.to_string (Camlcoq.camlint_of_coqint n))
    | Ecast (a, _) -> application (typed "cast") [expr a]
    | Ebinop (op, a, b, _) ->
        let name = match op with
          | Cop.Oeq -> "eq" | Cop.Ole -> "le" | Cop.Osub -> "sub"
          | _ -> failwith "unexpected disjointness operator" in
        application (typed name) [expr a; expr b]
    | _ -> simple e in
  let rec visit = function
    | Ssequence (a, b) -> emit "seq\n"; visit a; visit b
    | Sifthenelse (e, a, b) -> emit "if %s\n" (expr e); visit a; visit b
    | Sskip -> emit "skip\n"
    | Sset (id, e) -> emit "set %s %s\n" (number id) (expr e)
    | Sreturn (Some e) -> emit "return %s\n" (expr e)
    | Sbuiltin (Some dst, AST.EF_builtin (name, sg), types, args) ->
        let result = List.assoc dst f.fn_temps in
        if List.map typeof args <> types || sg <> signature_of_type types result AST.cc_default
        then failwith "unexpected disjointness builtin signature";
        emit "builtin %s %s %s %s\n" (number dst) name
          (application (ty result) (List.map ty types))
          (String.concat " " (List.map expr args))
    | _ -> failwith "unexpected disjointness statement" in
  emit "%s#%s compartment#%s %s default\n" (Camlcoq.extern_atom id) (number id)
    (number (AST.COMP.comp_to_pos f.fn_comp)) (ty f.fn_return);
  emit "parameters %s\ntemporaries %s\n" (declarations f.fn_params) (declarations f.fn_temps);
  visit f.fn_body;
  close_out out
