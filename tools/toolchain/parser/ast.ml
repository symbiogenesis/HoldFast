(* SPDX-License-Identifier: Apache-2.0 *)
(* Syntax nodes carry byte spans in the original UTF-8 source. *)

type json =
  | Null
  | String of string
  | Number of int
  | Boolean of bool
  | Array of json list
  | Object of (string * json) list

type node = { syntax : json; depth : int }

exception Refusal of string * int * string

let max_source_bytes = 65_536
let max_literal_digits = 256
let max_delimiter_depth = 256
(* The raw depth budget counts groups and file, function, block and return nodes. *)
let max_syntax_depth = 256
let max_generic_probe_tokens = 200_000

let offsets first last =
  Array [Number first.Lexing.pos_cnum; Number last.Lexing.pos_cnum]

let name first last text =
  Object [("text", String text); ("span", offsets first last)]

let make kind first last fields children =
  let depth = 1 + List.fold_left (fun current child -> max current child.depth) 0 children in
  if depth > max_syntax_depth then
    raise (Refusal ("limit", first.Lexing.pos_cnum,
                    "syntax tree exceeds depth 256"));
  { syntax = Object (("kind", String kind) :: ("span", offsets first last) :: fields);
    depth }

let array nodes = Array (List.map (fun node -> node.syntax) nodes)

let string_json value =
  let out = Buffer.create (String.length value + 2) in
  Buffer.add_char out '"';
  String.iter (function
    | '"' -> Buffer.add_string out "\\\""
    | '\\' -> Buffer.add_string out "\\\\"
    | '\n' -> Buffer.add_string out "\\n"
    | '\r' -> Buffer.add_string out "\\r"
    | '\t' -> Buffer.add_string out "\\t"
    | character when Char.code character < 32 ->
        Buffer.add_string out (Printf.sprintf "\\u%04x" (Char.code character))
    | character -> Buffer.add_char out character) value;
  Buffer.add_char out '"';
  Buffer.contents out

let rec write_json out = function
  | Null -> Buffer.add_string out "null"
  | String value -> Buffer.add_string out (string_json value)
  | Number value -> Buffer.add_string out (string_of_int value)
  | Boolean value -> Buffer.add_string out (if value then "true" else "false")
  | Array values ->
      Buffer.add_char out '[';
      List.iteri (fun index value ->
        if index > 0 then Buffer.add_char out ',';
        write_json out value) values;
      Buffer.add_char out ']'
  | Object fields ->
      Buffer.add_char out '{';
      List.iteri (fun index (key, value) ->
        if index > 0 then Buffer.add_char out ',';
        Buffer.add_string out (string_json key);
        Buffer.add_char out ':';
        write_json out value) fields;
      Buffer.add_char out '}'

let encode value =
  let out = Buffer.create 256 in
  write_json out value;
  Buffer.contents out

let source_limit = "source exceeds 65536 bytes"

let read_source () =
  let bytes = Bytes.create (max_source_bytes + 1) in
  let rec read count =
    if count = Bytes.length bytes then count
    else
      let got = input stdin bytes count (Bytes.length bytes - count) in
      if got = 0 then count else read (count + got)
  in
  let count = read 0 in
  if count > max_source_bytes then
    raise (Refusal ("limit", 0, source_limit));
  Bytes.sub_string bytes 0 count

let position source target =
  let limit = min target (String.length source) in
  let rec scan index line column =
    if index >= limit then (line, column)
    else match source.[index] with
      | '\r' ->
          let width = if index + 1 < limit && source.[index + 1] = '\n' then 2 else 1 in
          scan (index + width) (line + 1) 1
      | '\n' -> scan (index + 1) (line + 1) 1
      | character when Char.code character land 0xc0 = 0x80 ->
          scan (index + 1) line column
      | _ -> scan (index + 1) line (column + 1)
  in
  scan 0 1 1

let diagnostic source kind offset message =
  let line, column = position source offset in
  (1, encode (Object [("kind", String kind); ("line", Number line);
                     ("column", Number column); ("message", String message)]))

let write_batch (code, payload) =
  output_string stdout (string_of_int code ^ " " ^ payload ^ "\n");
  flush stdout

let write_single (code, payload) =
  print_endline payload;
  if code <> 0 then exit code

let run_single parse =
  let source = ref "" in
  try
    source := read_source ();
    write_single (parse !source)
  with
  | Refusal (kind, offset, message) ->
      write_single (diagnostic !source kind offset message)
  | Sys_error message ->
      write_single (diagnostic !source "io" 0 message)
