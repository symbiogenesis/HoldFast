(* SPDX-License-Identifier: Apache-2.0 *)

(* Retain the complete [program projection](PacketClightProgram.v), in
   definition order. Never search for a convenient subtree or skip the
   statements between two separately observed fragments. *)
let observe program =
  observe program;
  let _, validator = internal program "PrepareAndValidatePacket" in
  let out = open_out_bin "packet-program.txt" in
  let emit fmt = Printf.fprintf out fmt in
  let type_name = function
    | Tvoid -> "void"
    | Tint (I32, Unsigned, attr) when attr = noattr -> "u32"
    | Tint (IBool, Signed, attr) when attr = noattr -> "bool"
    | t -> ty t in
  let integer z =
    let n = Camlcoq.Z.to_int z in
    if Camlcoq.Z.of_sint n <> z then failwith "unrepresentable span layout";
    n in
  let declaration (id,t) = "#" ^ number id ^ ":" ^ type_name t in
  let tag = Camlcoq.P.of_int 1 in
  let span = Maps.PTree.get tag program.prog_comp_env in
  begin match span with
  | Some co when co.co_su = Struct && co.co_attr = noattr ->
      if not (List.mem (Composite (tag,Struct,co.co_members,noattr)) program.prog_types)
      then failwith "span layout differs from declaration";
      let field = function
        | Member_plain (id,t) -> declaration (id,t)
        | _ -> failwith "unexpected span member" in
      emit "span 1 %d %d %s\n" (integer co.co_sizeof) (integer co.co_alignof)
        (String.concat " " (List.map field co.co_members))
  | _ -> failwith "missing span layout"
  end;
  let declarations kind values = emit "%s %s\n" kind (String.concat " " (List.map declaration values)) in
  let observe_definition (id, definition) =
    if List.mem (number id) ["50";"52";"55";"56";"57";"60";"63";"77";"81";"94"] then begin
      let f = match definition with
        | AST.Gfun (Internal f) when f.fn_comp = validator.fn_comp && f.fn_callconv = AST.cc_default -> f
        | _ -> failwith "unexpected packet definition" in
      emit "function %s %s %s\n" (number id) (number (AST.COMP.comp_to_pos f.fn_comp)) (type_name f.fn_return);
      declarations "params" f.fn_params;
      declarations "locals" f.fn_vars;
      declarations "temps" f.fn_temps;
      let rec expr e =
        let typed op = op ^ ":" ^ type_name (typeof e) in
        match e with
        | Etempvar (id, t) -> declaration (id,t)
        | Eaddrof (Evar (id, (Tstruct (tag, attr) as t)), pt)
            when number tag = "1" && attr = noattr && pt = Tpointer (t,noattr) ->
            "&" ^ declaration (id,pt)
        | Econst_int (n, (Tint _)) -> typed (Int32.to_string (Camlcoq.camlint_of_coqint n))
        | Econst_long (n, (Tlong _)) -> typed (Int64.to_string (Camlcoq.camlint64_of_coqint n))
        | Ecast (a, _) -> application (typed "cast") [expr a]
        | Eunop (Cop.Onotbool, a, _) -> application (typed "not") [expr a]
        | Ebinop (op, a, b, _) ->
            let name = match op with
              | Cop.Oadd -> "add" | Cop.Omul -> "mul" | Cop.Osub -> "sub" | Cop.Oxor -> "xor"
              | Cop.Oeq -> "eq" | Cop.One -> "ne" | Cop.Ole -> "le" | Cop.Olt -> "lt" | Cop.Ogt -> "gt"
              | _ -> failwith "unexpected packet operator" in
            application (typed name) [expr a; expr b]
        | _ -> failwith "unexpected packet expression" in
      let result = function
        | Some dst -> number dst, List.assoc dst f.fn_temps
        | None -> "-", Tvoid in
      let rec visit = function
        | Ssequence (a,b) -> emit "seq\n"; visit a; visit b
        | Sloop (a,b) -> emit "loop\n"; visit a; visit b
        | Sifthenelse (e,a,b) -> emit "if %s\n" (expr e); visit a; visit b
        | Sbreak -> emit "break\n"
        | Sskip -> emit "skip\n"
        | Sreturn None -> emit "return\n"
        | Sreturn (Some e) -> emit "return %s\n" (expr e)
        | Sset (dst,e) -> emit "set %s %s\n" (declaration (dst, List.assoc dst f.fn_temps)) (expr e)
        | Sbuiltin (dst, AST.EF_builtin (name,sg), types, args) ->
            let dest, ret = result dst in
            if List.map typeof args <> types || sg <> signature_of_type types ret AST.cc_default
            then failwith "unexpected packet operation signature";
            emit "builtin %s %s %s %s\n" dest name (application (type_name ret) (List.map ty types))
              (String.concat " " (List.map expr args))
        | Scall (dst, Evar (target, t), args) ->
            let dest, ret = result dst in
            let types = List.map typeof args in
            if t <> Tfunction (types, ret, AST.cc_default) then failwith "unexpected packet call signature";
            emit "invoke %s #%s %s %s\n" dest (number target) (application (type_name ret) (List.map ty types))
              (String.concat " " (List.map expr args))
        | _ -> failwith "unexpected packet statement" in
      visit f.fn_body
    end in
  List.iter observe_definition program.prog_defs;
  close_out out
