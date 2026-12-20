(* SPDX-License-Identifier: Apache-2.0 *)

(* Find the same widening as the [decision observer](PacketDecision.ml).
   Keep the last four left children on its path through the validator. *)
let observe program =
  observe program;
  let fid, reader = internal program "holdfast_span_read" in
  let vid, f = internal program "PrepareAndValidatePacket" in
  if f.fn_comp <> reader.fn_comp || f.fn_vars <> [] || f.fn_callconv <> AST.cc_default
  then failwith "unexpected validator environment for header reads";
  let out = open_out_bin "packet-header.txt" in
  let emit fmt = Printf.fprintf out fmt in
  let render = expression { f with fn_temps = f.fn_params @ f.fn_temps } in
  let temp id = render (Etempvar (id, List.assoc id f.fn_temps)) in
  let rec statement = function
    | Ssequence (a, b) -> emit "seq\n"; statement a; statement b
    | Sbuiltin (Some id, AST.EF_builtin (name, sg), [t], [arg]) ->
        if typeof arg <> t || t <> List.assoc id f.fn_temps
           || sg <> signature_of_type [t] t AST.cc_default
        then failwith "unexpected header move";
        emit "move %s %s %s\n" (temp id) name (render arg)
    | Scall (Some dst, Evar (id, t), args) when id = fid ->
        let types = List.map typeof args in
        if t <> type_of_function reader || types <> List.map snd reader.fn_params
           || List.assoc dst f.fn_temps <> reader.fn_return
        then failwith "unexpected header read signature";
        emit "call %s %s#%s %s %s\n" (temp dst) (Camlcoq.extern_atom id) (number id)
          (application (ty reader.fn_return) (List.map ty types))
          (String.concat " " (List.map render args))
    | Sset (id, e) -> emit "set %s %s\n" (temp id) (render e)
    | _ -> failwith "unexpected header statement" in
  let rec find prior = function
    | Ssequence (Ssequence (_, Sset (id, _)), _) when Camlcoq.extern_atom id = "payloadLen" ->
        begin match prior with
        | flags :: checksum :: length :: magic :: _ ->
            List.iter (fun s -> emit "seq\n"; statement s) [magic; length; checksum; flags];
            emit "before %s\n" (temp id)
        | _ -> failwith "missing validator header reads"
        end
    | Ssequence (a, b) -> find (a :: prior) b
    | _ -> failwith "missing validator length conversion" in
  emit "%s#%s compartment#%s default locals 0\n"
    (Camlcoq.extern_atom vid) (number vid) (number (AST.COMP.comp_to_pos f.fn_comp));
  find [] f.fn_body;
  close_out out
