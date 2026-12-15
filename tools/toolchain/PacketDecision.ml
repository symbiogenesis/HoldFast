(* SPDX-License-Identifier: Apache-2.0 *)

(* Extend the [loop observer](PacketLoop.ml) with the two adjacent
   statements in the validator. Keep the error block and success suffix
   as continuations. Neither block is evaluated by this proof. *)
let observe program =
  observe program;
  let fid, checksum = internal program "ComputePacketChecksum" in
  let vid, f = internal program "PrepareAndValidatePacket" in
  if f.fn_comp <> checksum.fn_comp || f.fn_vars <> [] || f.fn_callconv <> AST.cc_default
  then failwith "unexpected validator environment";
  let out = open_out_bin "packet-decision.txt" in
  let emit fmt = Printf.fprintf out fmt in
  let render = expression { f with fn_temps = f.fn_params @ f.fn_temps } in
  let temp id = render (Etempvar (id, List.assoc id f.fn_temps)) in
  let rec statement = function
    | Ssequence (a, b) -> emit "seq\n"; statement a; statement b
    | Sbuiltin (Some id, AST.EF_builtin (name, sg), [t], [arg]) ->
        if typeof arg <> t || t <> List.assoc id f.fn_temps
           || sg <> signature_of_type [t] t AST.cc_default
        then failwith "unexpected validator move";
        emit "move %s %s %s\n" (temp id) name (render arg)
    | Scall (Some dst, Evar (id, t), args) when id = fid ->
        let types = List.map typeof args in
        if t <> type_of_function checksum || types <> List.map snd checksum.fn_params
           || List.assoc dst f.fn_temps <> checksum.fn_return
        then failwith "unexpected checksum signature";
        emit "call %s %s#%s %s %s\n" (temp dst) (Camlcoq.extern_atom id) (number id)
          (application (ty checksum.fn_return) (List.map ty types))
          (String.concat " " (List.map render args))
    | Sset (id, e) -> emit "set %s %s\n" (temp id) (render e)
    | _ -> failwith "unexpected validator statement" in
  (* The successful path passes through the header and extent tests.
     Check every possible temporary destination, including the error arms. *)
  let check_destination id =
    match Camlcoq.extern_atom id with
    | "backing" | "pkt" | "rawLen" | "payloadLen" | "expectedChecksum" ->
        failwith "guard can overwrite a checksum operand"
    | _ -> () in
  let rec guard = function
    | Ssequence (a, b) | Sifthenelse (_, a, b) -> guard a; guard b
    | Sset (id, _) | Scall (Some id, _, _) | Sbuiltin (Some id, _, _, _) -> check_destination id
    | Scall (None, _, _) | Sbuiltin (None, _, _, _) | Sreturn _ | Sskip -> ()
    | _ -> failwith "unexpected control flow between widening and checksum" in
  let rec visit count = function
    | Ssequence ((Ssequence (Ssequence (_, Scall (_, Evar (id, _), _)), _) as call),
         Ssequence (Ssequence (args, Sifthenelse (Ebinop (Cop.One, a, b, t),
          Ssequence (_, _), Sskip)), _)) when id = fid ->
        emit "guards %d preserve operands\n" count;
        statement call;
        statement args;
        emit "if ne:%s(%s,%s) reject skip\n" (ty t) (render a) (render b)
    | Ssequence (test, rest) -> guard test; visit (count + 1) rest
    | _ -> failwith "missing validator checksum decision" in
  let rec find = function
    | Ssequence ((Ssequence (_, Sset (id, _)) as widen), rest)
        when Camlcoq.extern_atom id = "payloadLen" ->
        statement widen; visit 0 rest
    | Ssequence (_, rest) -> find rest
    | _ -> failwith "missing validator length conversion" in
  emit "%s#%s compartment#%s default locals 0\n"
    (Camlcoq.extern_atom vid) (number vid) (number (AST.COMP.comp_to_pos f.fn_comp));
  find f.fn_body;
  close_out out
