(* SPDX-License-Identifier: Apache-2.0 *)

(* A read-only projection of the typed program at Q39's Clight print point.
   The [reader](packet_clight_representation.py) supplies only temporary
   identifiers. Derive names, types, operations and constants from the tree. *)
open Clight
open Ctypes

let number id =
  let n = Camlcoq.P.to_int id in
  if n <= 0 || Camlcoq.P.of_int n <> id then failwith "oversized Clight identifier";
  string_of_int n

let rec ty t =
  if attr_of_type t <> noattr then failwith "unexpected Clight type attributes";
  match t with
  | Tint (I8, Unsigned, _) -> "u8"
  | Tint (I32, Signed, _) -> "i32"
  | Tlong (Unsigned, _) -> "u64"
  | Tlong (Signed, _) -> "i64"
  | Tpointer (target, _) -> "*" ^ ty target
  | Tstruct (tag, _) -> "struct#" ^ number tag
  | _ -> failwith "unsupported Clight type"

let application op args = op ^ "(" ^ String.concat "," args ^ ")"

let expression f =
  let rec render e =
    let typed op = op ^ ":" ^ ty (typeof e) in
    match e with
    | Etempvar (id, t) ->
        if List.filter (fun (i, _) -> i = id) f.fn_temps <> [id, t]
        then failwith "Clight temporary declaration differs";
        typed (Camlcoq.extern_atom id ^ "#" ^ number id)
    | Econst_long (n, _) ->
        typed (Int64.to_string (Camlcoq.camlint64_of_coqint n))
    | Ecast (a, _) -> application (typed "cast") [render a]
    | Ebinop (op, a, b, _) ->
        let name = match op with
          | Cop.Oadd -> "add" | Cop.Omul -> "mul" | Cop.Olt -> "lt" | Cop.Ogt -> "gt"
          | _ -> failwith "unsupported Clight operator" in
        application (typed name) [render a; render b]
    | _ -> failwith "unsupported Clight expression"
  in render

let span_tag program =
  let spans = List.filter (fun (Composite (id, _, _, _)) ->
    Camlcoq.extern_atom id = "holdfast_span_byte") program.prog_types in
  match spans with
  | [Composite (id, Struct, fields, attr)] when attr = noattr ->
      let field = function
        | Member_plain (name, t) -> Camlcoq.extern_atom name ^ ":" ^ ty t
        | _ -> failwith "unexpected span bitfield" in
      number id ^ " " ^ String.concat " " (List.map field fields)
  | _ -> failwith "expected a unique span structure"

let observe (program : Clight.program) =
  let input = open_in "packet-operands.txt" in
  let watched = String.split_on_char ' ' (input_line input) in
  close_in input;
  let rec uses = function
    | Etempvar (id, _) -> List.mem (number id) watched
    | Ecast (e, _) | Eunop (_, e, _) | Efield (e, _, _) | Eaddrof (e, _) | Ederef (e, _) -> uses e
    | Ebinop (_, a, b, _) -> uses a || uses b
    | Evar _ | Econst_int _ | Econst_long _ | Econst_float _ | Econst_single _
    | Esizeof _ | Ealignof _ -> false in
  let out = open_out_bin "packet-nodes.txt" in
  Printf.fprintf out "span %s\n" (span_tag program);
  let observe_function fid f =
    let emit context text =
      Printf.fprintf out "%s#%s %s %s\n" (Camlcoq.extern_atom fid) (number fid) context text in
    let render = expression f in
    let signature = function
      | Tfunction (args, result, cc) when cc = AST.cc_default ->
          application (ty result) (List.map ty args)
      | _ -> failwith "unexpected Clight function type" in
    if Camlcoq.extern_atom fid = "holdfast_span_read"
    then emit "signature" (signature (type_of_function f));
    let rec visit = function
      | Ssequence (a, b) | Sloop (a, b) -> visit a; visit b
      | Sifthenelse (test, yes, no) ->
          if uses test then emit "guard" (render test);
          visit yes; visit no
      | Sset (_, e) when uses e -> emit "set" (render e)
      | Scall (Some _, Evar (id, t), args) when List.exists uses args ->
          emit ("call " ^ Camlcoq.extern_atom id ^ "#" ^ number id)
            (signature t ^ " " ^ String.concat " " (List.map render args))
      | Sbuiltin (Some _, AST.EF_builtin (name, _), types, args) when List.exists uses args ->
          if List.map typeof args <> types then failwith "Clight builtin argument types differ";
          emit ("builtin " ^ name) (String.concat " " (List.map render args))
      | Sbuiltin (_, _, _, args) | Scall (_, _, args) when List.exists uses args ->
          failwith "unexpected Clight call"
      | Sreturn (Some e) when uses e -> failwith "unexpected Clight return"
      | Sskip | Sset _ | Sbreak | Scontinue | Sreturn _ | Scall _ | Sbuiltin _ -> ()
      | _ -> failwith "unexpected Clight control flow"
    in visit f.fn_body in
  List.iter (function
    | id, AST.Gfun (Internal f) when List.mem (Camlcoq.extern_atom id)
        ["holdfast_span_read"; "ComputePacketChecksum"; "PrepareAndValidatePacket"] ->
        observe_function id f
    | _ -> ()) program.prog_defs;
  close_out out
