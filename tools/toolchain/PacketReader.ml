(* SPDX-License-Identifier: Apache-2.0 *)

(* Append to the [expression observer](PacketObserver.ml) for the complete
   helper replay. Preserve the binary sequence tree as well as execution order. *)
let observe program =
  observe program;
  let readers = List.filter (fun (id, _) ->
    Camlcoq.extern_atom id = "holdfast_span_read") program.prog_defs in
  let fid, f = match readers with
    | [id, AST.Gfun (Internal f)] -> id, f
    | _ -> failwith "expected one internal packet reader" in
  if f.fn_callconv <> AST.cc_default || f.fn_vars <> []
  then failwith "unexpected packet reader calling convention or locals";
  let render = expression { f with fn_temps = f.fn_params @ f.fn_temps } in
  let declarations values =
    String.concat " " (List.map (fun (id, t) -> render (Etempvar (id, t))) values) in
  let out = open_out_bin "packet-reader.txt" in
  Printf.fprintf out "%s#%s compartment#%s %s default\n"
    (Camlcoq.extern_atom fid) (number fid) (number (AST.COMP.comp_to_pos f.fn_comp)) (ty f.fn_return);
  Printf.fprintf out "parameters %s\ntemporaries %s\n"
    (declarations f.fn_params) (declarations f.fn_temps);
  let rec statement = function
    | Ssequence (a, b) ->
        let left = statement a in
        let right = statement b in
        "(" ^ left ^ "," ^ right ^ ")"
    | Sbuiltin (Some id, AST.EF_builtin (name, sg), types, args) ->
        let result = List.assoc id f.fn_temps in
        if List.map typeof args <> types || sg <> signature_of_type types result AST.cc_default
        then failwith "packet reader builtin signature differs";
        Printf.fprintf out "builtin %s %s %s %s\n" (number id) name
          (application (ty result) (List.map ty types))
          (String.concat " " (List.map render args));
        number id
    | Sreturn (Some e) ->
        Printf.fprintf out "return %s\n" (render e);
        "return"
    | _ -> failwith "unexpected packet reader statement" in
  Printf.fprintf out "body %s\n" (statement f.fn_body);
  close_out out
