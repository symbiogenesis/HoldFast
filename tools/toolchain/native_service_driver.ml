(* SPDX-License-Identifier: Apache-2.0 *)
(* Drive the [extracted service](native_service_observations.py) in one
   contiguous arena. Only the initial ring and caller buffer preparations
   come from outside the runs. Each call supplies the next ring and stores. *)
open Replay

let source = 263169
let destination = 267267
let width = 4097
let memory = Bytes.make (destination + width + 1) '\000'
let get address = Char.code (Bytes.get memory address)
let set address value = Bytes.set memory address (Char.chr value)
let generation = ref 0
let produced = ref 0
let consumed = ref 0

let reset start =
  Bytes.fill memory 0 (source - 1) '\000';
  Bytes.fill memory (source - 1) (Bytes.length memory - source + 1) '\231';
  generation := (if start = 0 then 0 else 1);
  produced := start;
  consumed := start

let log accesses =
  Printf.printf "[";
  List.iteri (fun index event ->
    let tag, address, value = match event with
      | StageTrace.Read (a, v) ->
        if get a <> v then failwith "read disagrees with preceding stores";
        'R', a, v
      | StageTrace.Write (a, v) ->
        set a v;
        'W', a, v
    in
    if index <> 0 then Printf.printf ",";
    Printf.printf "[\"%c\",%d,%d]" tag address value
  ) (List.rev accesses);
  Printf.printf "]"

let run name gen request op extent count readers hex =
  for i = 0 to String.length hex / 2 - 1 do
    set (source + i) (int_of_string ("0x" ^ String.sub hex (i * 2) 2))
  done;
  if name = "Take" then (
    Bytes.fill memory destination width '\165';
    set ((!consumed mod 64) * 16 + 13) readers
  );
  let tag = match name with
    | "InitGeneration" -> 0 | "Submit" -> 1 | "Take" -> 2
    | _ -> failwith "unknown call"
  in
  match run_call get tag !generation !produced !consumed gen request op extent count with
  | Some (g :: p :: c :: scalars, events) ->
    generation := g;
    produced := p;
    consumed := c;
    Printf.printf "[[%d,%d,%d" g p c;
    List.iter (Printf.printf ",%d") scalars;
    Printf.printf "],";
    log events;
    Printf.printf "]\n"
  | _ -> failwith "Stage 0 service did not return normally"

let () =
  if Sys.int_size < 63 then failwith "64-bit OCaml required";
  In_channel.input_lines stdin |> List.iter (fun line ->
    match String.split_on_char ' ' line with
    | ["reset"; n] -> reset (int_of_string n)
    | [name; gen; req; op; ext; n; readers; hex] ->
      run name (int_of_string gen) (int_of_string req) (int_of_string op)
        (int_of_string ext) (int_of_string n) (int_of_string readers) hex
    | _ -> failwith "bad service record"
  )
