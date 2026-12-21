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

(* Record the framing prefix and all six guards between widening and
   the checksum. The three rejection blocks remain opaque. *)
let observe program =
  observe program;
  let fid, _ = internal program "ComputePacketChecksum" in
  let _, f = internal program "PrepareAndValidatePacket" in
  let did, disjoint = internal program "holdfast_span_disjoint" in
  let out = open_out_bin "packet-guards.txt" in
  let emit fmt = Printf.fprintf out fmt in
  let type_name = function
    | Tint (I32, Unsigned, attr) when attr = noattr -> "u32"
    | Tint (IBool, Signed, attr) when attr = noattr -> "bool"
    | t -> ty t in
  let simple = expression { f with fn_temps = f.fn_params @ f.fn_temps } in
  let temp id = simple (Etempvar (id, List.assoc id f.fn_temps)) in
  let rec render e =
    let typed op = op ^ ":" ^ type_name (typeof e) in
    match e with
    | Econst_int (n, _) -> typed (Int32.to_string (Camlcoq.camlint_of_coqint n))
    | Ecast (a, _) -> application (typed "cast") [render a]
    | Ebinop (Cop.One, a, b, _) -> application (typed "ne") [render a; render b]
    | Eunop (Cop.Onotbool, a, _) -> application (typed "not") [render a]
    | _ -> simple e in
  let rec visit = function
    | Ssequence (a, b) -> emit "seq\n"; visit a; visit b
    | Sifthenelse ((Etempvar (id, _) as test), Ssequence _, Sskip) ->
        emit "if %s\n" (render test);
        emit "reject %s\nskip\n" (number id)
    | Sifthenelse (test, a, b) -> emit "if %s\n" (render test); visit a; visit b
    | Sskip -> emit "skip\n"
    | Sbuiltin (Some id, AST.EF_builtin (name, sg), ts, args) ->
        let result = List.assoc id f.fn_temps in
        if List.map typeof args <> ts || sg <> signature_of_type ts result AST.cc_default
        then failwith "unexpected guard operation signature";
        emit "builtin %s %s %s\n" (temp id) name (String.concat " " (List.map render args))
    | Scall (Some dst, Evar (id, t), args) when id = did ->
        let ts = List.map typeof args in
        if t <> type_of_function disjoint || ts <> List.map snd disjoint.fn_params
           || List.assoc dst f.fn_temps <> disjoint.fn_return
           || disjoint.fn_callconv <> AST.cc_default || disjoint.fn_comp <> f.fn_comp
        then failwith "unexpected disjointness call";
        emit "call %s %s#%s %s\n" (temp dst) (Camlcoq.extern_atom id) (number id)
          (String.concat " " (List.map render args))
    | Sset (id, value) -> emit "set %s %s\n" (temp id) (render value)
    | _ -> failwith "unexpected validator guard statement" in
  let rec guards = function
    | Ssequence (Ssequence (Ssequence (_, Scall (_, Evar (id, _), _)), _), _) when id = fid ->
        emit "decision\n"
    | Ssequence (test, rest) -> emit "seq\n"; visit test; guards rest
    | _ -> failwith "missing checksum call after guard statements" in
  let rec find = function
    | Ssequence (Ssequence (_, Sset (id, _)), rest) when Camlcoq.extern_atom id = "payloadLen" ->
        guards rest
    | Ssequence (_, rest) -> find rest
    | _ -> failwith "missing validator length conversion" in
  let rec framing = function
    | Ssequence (Ssequence (_, Scall (None, Evar (id, _), _)), _)
        when Camlcoq.extern_atom id = "holdfast_span_fill" -> emit "framed\n"
    | Ssequence (test, rest) -> emit "seq\n"; visit test; framing rest
    | _ -> failwith "missing framing decision" in
  framing f.fn_body;
  find f.fn_body;
  close_out out
