(* SPDX-License-Identifier: Apache-2.0 *)

(* Record the entire checksum in preorder. The [reader](PacketReader.ml)
   already checks the unique call and the [caller](PacketCaller.ml) checks
   the parameters and temporaries. *)
let observe program =
  observe program;
  let fid, _ = internal program "holdfast_span_read" in
  let _, f = internal program "ComputePacketChecksum" in
  let out = open_out_bin "packet-loop.txt" in
  let emit fmt = Printf.fprintf out fmt in
  let type_name = function
    | Tint (I32, Unsigned, attr) when attr = noattr -> "u32"
    | t -> ty t in
  let simple = expression { f with fn_temps = f.fn_params @ f.fn_temps } in
  let rec render e =
    let typed op = op ^ ":" ^ type_name (typeof e) in
    match e with
    | Econst_int (n, _) -> typed (Int32.to_string (Camlcoq.camlint_of_coqint n))
    | Ecast (a, _) -> application (typed "cast") [render a]
    | Ebinop (op, a, b, _) ->
        let name = match op with
          | Cop.Oxor -> "xor" | Cop.Olt -> "lt" | Cop.Oadd -> "add"
          | _ -> failwith "unexpected checksum operator" in
        application (typed name) [render a; render b]
    | _ -> simple e in
  let rec visit = function
    | Ssequence (a, b) -> emit "seq\n"; visit a; visit b
    | Sloop (a, b) -> emit "loop\n"; visit a; visit b
    | Sifthenelse (test, a, b) -> emit "if %s\n" (render test); visit a; visit b
    | Sbreak -> emit "break\n"
    | Sskip -> emit "skip\n"
    | Sbuiltin (Some id, AST.EF_builtin (name, sg), [t], [arg]) ->
        let result = List.assoc id f.fn_temps in
        if typeof arg <> t || t <> result || sg <> signature_of_type [t] result AST.cc_default
        then failwith "unexpected checksum move signature";
        emit "move %s %s %s\n" (number id) name (render arg)
    | Scall (Some dst, Evar (id, _), _) when id = fid -> emit "read %s\n" (number dst)
    | Sset (id, value) -> emit "set %s %s\n" (number id) (render value)
    | Sreturn (Some e) -> emit "return %s\n" (render e)
    | _ -> failwith "unexpected checksum statement" in
  visit f.fn_body;
  close_out out
