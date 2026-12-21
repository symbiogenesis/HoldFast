(* SPDX-License-Identifier: Apache-2.0 *)

(* The [guard and header observer](PacketHeader.ml) ends framing at the
   first fill and reads the last four calls before widening. Require this
   same fill to be immediately followed by those four statements. *)
let observe program =
  observe program;
  let fid, helper = internal program "holdfast_span_fill" in
  let _, validator = internal program "PrepareAndValidatePacket" in
  if helper.fn_comp <> validator.fn_comp || helper.fn_vars <> [] ||
     helper.fn_callconv <> AST.cc_default || helper.fn_return <> Tvoid
  then failwith "unexpected fill environment";
  let out = open_out_bin "packet-fill.txt" in
  let emit fmt = Printf.fprintf out fmt in
  let type_name = function
    | Tvoid -> "void"
    | Tint (I32, Unsigned, attr) when attr = noattr -> "u32"
    | t -> ty t in
  let render f =
    let simple = expression { f with fn_temps = f.fn_params @ f.fn_temps } in
    let rec expr e =
      let typed op = op ^ ":" ^ type_name (typeof e) in
      match e with
      | Econst_int (n, _) -> typed (Int32.to_string (Camlcoq.camlint_of_coqint n))
      | Ecast (a, _) -> application (typed "cast") [expr a]
      | Ebinop (Cop.Oadd, a, b, _) -> application (typed "add") [expr a; expr b]
      | _ -> simple e in expr in
  let temp f (id,t) = render f (Etempvar (id,t)) in
  let declarations values = String.concat " " (List.map (temp helper) values) in
  let rec visit f = function
    | Ssequence (a, b) -> emit "seq\n"; visit f a; visit f b
    | Sloop (a, b) -> emit "loop\n"; visit f a; visit f b
    | Sifthenelse (e, a, b) -> emit "if %s\n" (render f e); visit f a; visit f b
    | Sbreak -> emit "break\n"
    | Sskip -> emit "skip\n"
    | Sset (id, e) -> emit "set %s %s\n" (temp f (id, List.assoc id f.fn_temps)) (render f e)
    | Sbuiltin (dst, AST.EF_builtin (name, sg), types, args) ->
        let id, result = match dst with
          | Some id -> number id, List.assoc id f.fn_temps
          | None -> "-", Tvoid in
        if List.map typeof args <> types || sg <> signature_of_type types result AST.cc_default
        then failwith "unexpected fill builtin signature";
        emit "builtin %s %s %s %s\n" id name
          (application (type_name result) (List.map ty types))
          (String.concat " " (List.map (render f) args))
    | Scall (None, Evar (id, t), args) when f == validator && id = fid ->
        let types = List.map typeof args in
        if t <> type_of_function helper || types <> List.map snd helper.fn_params
        then failwith "unexpected fill call signature";
        emit "call %s#%s %s %s\n" (Camlcoq.extern_atom id) (number id)
          (application "void" (List.map ty types)) (String.concat " " (List.map (render f) args))
    | _ -> failwith "unexpected fill statement" in
  emit "%s#%s compartment#%s void default\n" (Camlcoq.extern_atom fid) (number fid)
    (number (AST.COMP.comp_to_pos helper.fn_comp));
  emit "parameters %s\ntemporaries %s\n" (declarations helper.fn_params) (declarations helper.fn_temps);
  visit helper helper.fn_body;
  let rec find = function
    | Ssequence ((Ssequence (_, Scall (None, Evar (id, _), _)) as fill), rest) when id = fid ->
        begin match rest with
        | Ssequence (_, Ssequence (_, Ssequence (_, Ssequence (_,
            Ssequence (Ssequence (_, Sset (dest, _)), _))))) when Camlcoq.extern_atom dest = "payloadLen" ->
            emit "framed\n"; visit validator fill; emit "header\n"
        | _ -> failwith "fill is not adjacent to the header"
        end
    | Ssequence (_, rest) -> find rest
    | _ -> failwith "missing fill" in
  find validator.fn_body;
  close_out out
