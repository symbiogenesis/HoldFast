(* SPDX-License-Identifier: Apache-2.0 *)

(* Append to the [expression observer](PacketObserver.ml) for the complete
   helper replay. Preserve the binary sequence tree as well as execution order. *)
let internal (program : Clight.program) name =
  match List.filter (fun (id, _) -> Camlcoq.extern_atom id = name) program.prog_defs with
    | [id, AST.Gfun (Internal f)] -> id, f
    | _ -> failwith ("expected one internal function " ^ name)

let observe_call out (fid, reader) (cid, caller) =
  let rec first = function Ssequence (a, _) -> first a | s -> s in
  let temp id t =
    if List.filter (fun (i, _) -> i = id) caller.fn_temps <> [id, t]
    then failwith "unexpected checksum result declaration";
    "#" ^ number id ^ ":" ^ ty t in
  let rec visit next = function
    | Ssequence (a, b) -> visit (first b) a; visit next b
    | Sifthenelse (_, a, b) | Sloop (a, b) -> visit Sskip a; visit Sskip b
    | Scall (Some dst, Evar (id, t), args) when id = fid ->
        let types = List.map typeof args in
        if t <> type_of_function reader || types <> List.map snd reader.fn_params
          || List.mem_assoc id caller.fn_vars then failwith "unexpected checksum call";
        Printf.fprintf out "%s#%s compartment#%s call %s %s#%s %s %s\n"
          (Camlcoq.extern_atom cid) (number cid) (number (AST.COMP.comp_to_pos caller.fn_comp))
          (temp dst reader.fn_return) (Camlcoq.extern_atom id) (number id)
          (application (ty reader.fn_return) (List.map ty types))
          (String.concat " " (List.map (expression caller) args));
        begin match next with
        | Sbuiltin (Some result, AST.EF_builtin (name, sg), [arg], [Etempvar (src, t)])
            when src = dst && arg = t && t = reader.fn_return
              && sg = signature_of_type [t] t AST.cc_default ->
            ignore (temp result t);
            Printf.fprintf out "next builtin %s %s %s %s\n"
              (number result) name (application (ty t) [ty t]) (temp src t)
        | _ -> failwith "unexpected checksum result move"
        end
    | Sskip | Sset _ | Sbreak | Scontinue | Sreturn _ | Sbuiltin _ -> ()
    | _ -> failwith "unexpected checksum statement"
  in visit Sskip caller.fn_body

let observe program =
  observe program;
  let fid, f = internal program "holdfast_span_read" in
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
  observe_call out (fid, f) (internal program "ComputePacketChecksum");
  close_out out
