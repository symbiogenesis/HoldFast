(* SPDX-License-Identifier: Apache-2.0 *)

(* Append to the [reader observer](PacketReader.ml). Keep the exact statement
   tree at the start of the selected branch, including the result cast. *)
let observe program =
  observe program;
  let fid, reader = internal program "holdfast_span_read" in
  let cid, caller = internal program "ComputePacketChecksum" in
  if caller.fn_callconv <> AST.cc_default || caller.fn_comp <> reader.fn_comp
     || caller.fn_vars <> [] then failwith "unexpected checksum function";
  let out = open_out_bin "packet-caller.txt" in
  let emit fmt = Printf.fprintf out fmt in
  let count id = List.length (List.filter (fun (i, _) -> i = id) program.prog_defs) in
  emit "%s#%s compartment#%s %s default locals %d\n"
    (Camlcoq.extern_atom cid) (number cid) (number (AST.COMP.comp_to_pos caller.fn_comp))
    (ty caller.fn_return) (List.length caller.fn_vars);
  emit "definitions %s#%s %d %s#%s %d\n"
    (Camlcoq.extern_atom fid) (number fid) (count fid)
    (Camlcoq.extern_atom cid) (number cid) (count cid);
  let render = expression { caller with fn_temps = caller.fn_params @ caller.fn_temps } in
  let declarations values =
    String.concat " " (List.map (fun (id, t) -> render (Etempvar (id, t))) values) in
  emit "parameters %s\ntemporaries %s\n"
    (declarations caller.fn_params) (declarations caller.fn_temps);
  let rec statement = function
    | Ssequence (a, b) ->
        let left = statement a in
        let right = statement b in
        "(" ^ left ^ "," ^ right ^ ")"
    | Sbuiltin (Some id, AST.EF_builtin (name, sg), types, args) ->
        let result = List.assoc id caller.fn_temps in
        if List.map typeof args <> types || sg <> signature_of_type types result AST.cc_default
        then failwith "checksum move signature differs";
        emit "builtin %s %s %s %s\n" (number id) name
          (application (ty result) (List.map ty types))
          (String.concat " " (List.map render args));
        number id
    | Scall (Some dst, Evar (id, _), _) when id = fid ->
        (* The [reader check](packet_clight_reader.py) already binds the
           unique call's signature, arguments and next move. *)
        emit "call %s %s#%s\n" (number dst) (Camlcoq.extern_atom fid) (number fid);
        "call"
    | Sset (id, value) ->
        emit "set %s %s\n" (number id) (render value);
        number id
    | _ -> failwith "unexpected checksum read statement" in
  let rec visit = function
    | Ssequence (a, b) | Sloop (a, b) -> visit a; visit b
    | Sifthenelse (test, Ssequence (prefix, _), Sskip) ->
        emit "guard %s\n" (render test);
        emit "body %s\n" (statement prefix)
    | Sifthenelse (_, a, b) -> visit a; visit b
    | _ -> ()
  in visit caller.fn_body;
  close_out out
