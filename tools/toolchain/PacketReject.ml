(* SPDX-License-Identifier: Apache-2.0 *)

(* Match the rejection arms identified by the [guard observer](PacketHeader.ml)
   and [checksum comparison](PacketDecision.ml), together with the callee
   which fills the invalid result view. *)
let observe program =
  observe program;
  let fid, helper = internal program "holdfast_span_invalidate" in
  let _, validator = internal program "PrepareAndValidatePacket" in
  if helper.fn_comp <> validator.fn_comp || helper.fn_vars <> [] ||
     helper.fn_callconv <> AST.cc_default || helper.fn_return <> Tvoid ||
     validator.fn_return <> Tvoid
  then failwith "unexpected rejection environment";
  let out = open_out_bin "packet-reject.txt" in
  let emit fmt = Printf.fprintf out fmt in
  let type_name = function Tvoid -> "void" | t -> ty t in
  let render f = function
    | Econst_int (n, t) -> Int32.to_string (Camlcoq.camlint_of_coqint n) ^ ":" ^ ty t
    | e -> expression { f with fn_temps = f.fn_params @ f.fn_temps } e in
  let declarations values =
    String.concat " " (List.map (fun (id,t) -> render helper (Etempvar (id,t))) values) in
  let rec visit f = function
    | Ssequence (a, b) -> emit "seq\n"; visit f a; visit f b
    | Sreturn None -> emit "return\n"
    | Sbuiltin (dst, AST.EF_builtin (name, sg), types, args) ->
        let id, result = match dst with
          | Some id -> number id, List.assoc id f.fn_temps
          | None -> "-", Tvoid in
        if List.map typeof args <> types || sg <> signature_of_type types result AST.cc_default
        then failwith "unexpected rejection builtin signature";
        emit "builtin %s %s %s %s\n" id name
          (application (type_name result) (List.map ty types))
          (String.concat " " (List.map (render f) args))
    | Scall (None, Evar (id, t), args) when f == validator && id = fid ->
        let types = List.map typeof args in
        if t <> type_of_function helper || types <> List.map snd helper.fn_params
        then failwith "unexpected invalidation call signature";
        emit "call %s#%s %s %s\n" (Camlcoq.extern_atom id) (number id)
          (application "void" (List.map ty types)) (String.concat " " (List.map (render f) args))
    | _ -> failwith "unexpected rejection statement" in
  emit "%s#%s compartment#%s void default\n" (Camlcoq.extern_atom fid) (number fid)
    (number (AST.COMP.comp_to_pos helper.fn_comp));
  emit "parameters %s\ntemporaries %s\n" (declarations helper.fn_params) (declarations helper.fn_temps);
  visit helper helper.fn_body;
  if List.exists (fun (id,_) -> List.mem_assoc id validator.fn_temps) validator.fn_params
  then failwith "validator temporary shadows a parameter";
  emit "validator %s\n" (String.concat " " (List.map
    (fun (id,t) -> render validator (Etempvar (id,t))) validator.fn_params));
  let rec find = function
    | Ssequence (a,b) -> find a; find b
    | Sifthenelse (Etempvar (id,_), (Ssequence _ as reject), Sskip) ->
        emit "reject %s\n" (number id); visit validator reject
    | Sifthenelse (Ebinop (Cop.One, Etempvar (a,_), Etempvar (b,_), _),
                   (Ssequence _ as reject), Sskip) ->
        emit "reject %s!=%s\n" (number a) (number b); visit validator reject
    | _ -> () in
  find validator.fn_body;
  close_out out
