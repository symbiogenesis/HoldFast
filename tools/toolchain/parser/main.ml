(* SPDX-License-Identifier: Apache-2.0 *)
(* Read one bounded UTF-8 source from stdin and emit a JSON syntax tree or diagnostic. *)

let is_forbidden_codepoint cp =
  (cp < 0x20 && cp <> 0x09 && cp <> 0x0a && cp <> 0x0d)
  || cp = 0x7f
  || (cp >= 0x200b && cp <= 0x200f)
  || (cp >= 0x202a && cp <= 0x202e)
  || cp = 0x2060
  || (cp >= 0x2066 && cp <= 0x2069)
  || cp = 0xfeff
  || cp = 0xfffd

let validate_utf8 source =
  if String.starts_with ~prefix:"\xEF\xBB\xBF" source then
    raise (Ast.Refusal ("encoding", 0, "remove the initial UTF-8 byte-order mark"));
  let length = String.length source in
  let byte index = Char.code source.[index] in
  let continuation index = index < length && byte index >= 0x80 && byte index <= 0xbf in
  let invalid index = raise (Ast.Refusal ("encoding", index, "source is not valid UTF-8")) in
  let rec walk index =
    if index < length then begin
      let lead = byte index in
      let width =
        if lead <= 0x7f then 1
        else if lead >= 0xc2 && lead <= 0xdf then 2
        else if lead >= 0xe0 && lead <= 0xef then 3
        else if lead >= 0xf0 && lead <= 0xf4 then 4
        else invalid index
      in
      if index + width > length then invalid index;
      for offset = 1 to width - 1 do
        if not (continuation (index + offset)) then invalid index
      done;
      if width >= 3 then begin
        let second = byte (index + 1) in
        if (lead = 0xe0 && second < 0xa0) || (lead = 0xed && second >= 0xa0)
           || (lead = 0xf0 && second < 0x90) || (lead = 0xf4 && second >= 0x90)
        then invalid index
      end;
      let cp =
        match width with
        | 1 -> lead
        | 2 -> ((lead land 0x1f) lsl 6) lor (byte (index + 1) land 0x3f)
        | 3 ->
            ((lead land 0x0f) lsl 12)
            lor ((byte (index + 1) land 0x3f) lsl 6)
            lor (byte (index + 2) land 0x3f)
        | _ ->
            ((lead land 0x07) lsl 18)
            lor ((byte (index + 1) land 0x3f) lsl 12)
            lor ((byte (index + 2) land 0x3f) lsl 6)
            lor (byte (index + 3) land 0x3f)
      in
      if is_forbidden_codepoint cp then
        raise (Ast.Refusal ("encoding", index,
          Printf.sprintf "source contains forbidden control or formatting character U+%04X" cp));
      walk (index + width)
    end
  in
  walk 0

let parse_one ~surface ~layout source =
  let current = ref 0 in
  let history = ref [] in
  let state_ref = ref None in
  let lexbuf_ref = ref None in
  let fail = Ast.diagnostic source in
  try
    validate_utf8 source;
    let lexbuf = Lexing.from_string source in
    let state = Lexer.create ~surface () in
    state_ref := Some state;
    lexbuf_ref := Some lexbuf;
    let tokens = ref [] in
    let next lexbuf =
      let token = Lexer.token state lexbuf in
      let start_pos = Lexing.lexeme_start lexbuf in
      current := start_pos;
      if layout && token <> Parser.EOF then
        tokens := Ast.offsets (Lexing.lexeme_start_p lexbuf) (Lexing.lexeme_end_p lexbuf) :: !tokens;
      if not surface then history := (start_pos, token) :: !history;
      token
    in
    let syntax = (if surface then Parser.surface_file else Parser.file) next lexbuf in
    let fields = [("schema", Ast.Number (if surface then 2 else 1)); ("ast", syntax.syntax)] in
    let fields = if layout then ("tokens", Ast.Array (List.rev !tokens)) :: fields else fields in
    (0, Ast.encode (Ast.Object fields))
  with
  | Ast.Refusal (kind, offset, message) -> fail kind offset message
  | Parser.Error ->
      (match surface, !state_ref, !lexbuf_ref with
       | false, Some state, Some lexbuf ->
           let kind, offset, message = Lexer.classify_pure_failure state lexbuf !current !history in
           fail kind offset message
       | _ ->
           fail "syntax" !current "unexpected token or incomplete input")
  | Stack_overflow -> fail "limit" !current "native parser stack limit exceeded"
  | Sys_error message -> fail "io" !current message

let run_batch () =
  try
    while true do
      let header = String.trim (input_line stdin) in
      let mode, count_str =
        match String.index_opt header ' ' with
        | Some idx ->
            (String.sub header 0 idx,
             String.trim (String.sub header (idx + 1) (String.length header - idx - 1)))
        | None -> ("", "")
      in
      let mode_flags =
        match mode with
        | "pure" -> Some (false, false)
        | "surface" -> Some (true, false)
        | "surface-layout" -> Some (true, true)
        | _ -> None
      in
      let count =
        match int_of_string_opt count_str with
        | Some n -> n
        | None -> -1
      in
      match mode_flags with
      | Some (surface, layout) when count >= 0 && count <= Ast.max_source_bytes ->
          let source = really_input_string stdin count in
          Ast.write_batch (parse_one ~surface ~layout source)
      | Some _ ->
          Ast.write_batch (Ast.diagnostic "" "limit" 0 Ast.source_limit);
          raise End_of_file
      | None ->
          Ast.write_batch (Ast.diagnostic "" "syntax" 0 "invalid batch request header");
          raise End_of_file
    done
  with End_of_file -> ()

let () =
  set_binary_mode_in stdin true;
  set_binary_mode_out stdout true;
  match Array.to_list Sys.argv with
  | [_] -> Ast.run_single (parse_one ~surface:false ~layout:false)
  | [_; "--surface"] -> Ast.run_single (parse_one ~surface:true ~layout:false)
  | [_; "--surface-layout"] -> Ast.run_single (parse_one ~surface:true ~layout:true)
  | [_; "--batch"] -> run_batch ()
  | _ ->
      Ast.write_single (Ast.diagnostic "" "syntax" 0 "expected no arguments, --surface or --surface-layout")
