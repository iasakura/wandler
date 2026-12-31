/-
The definitions of `Wandler/Http` as a program, for the Go tests to compare against. Until the
Go parser is proved to compute `parseRequest`, this is what connects the two.

It reads one query per line, with byte strings in hex, and answers each on one line:

* `parse <bytes>`: `more`, `bad`, or
  `done <method> <target> <name>:<value>,... <body> <rest> <wantsClose> <proto>`
* `render <status> <name>:<value>,... <body> <closing> <head>`: `invalid` if a handler may not give
  the response, or its bytes, in answer to a `HEAD` request if `<head>` is `true`
-/
import Wandler.Http.Message

open Wandler

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

def toHex (bs : Bytes) : String :=
  String.ofList (bs.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

def nibble (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

def ofHex : List Char → Bytes
  | a :: b :: cs => BitVec.ofNat 8 (16 * nibble a + nibble b) :: ofHex cs
  | _ => []

def readFields (s : List Char) : List Field :=
  if s.isEmpty then []
  else ((String.ofList s).splitOn ",").map fun f =>
    match f.splitOn ":" with
    | [name, value] => ⟨ofHex name.toList, ofHex value.toList⟩
    | _ => ⟨[], []⟩

def answer (line : String) : String :=
  match (line.splitOn " ").map String.toList with
  | [_, bs] =>
    match parseRequest (ofHex bs) with
    | .more => "more"
    | .bad => "bad"
    | .done r rest =>
      let fields := ",".intercalate (r.fields.map fun f => s!"{toHex f.name}:{toHex f.value}")
      s!"done {toHex r.method} {toHex r.target} {fields} {toHex r.body} {toHex rest} {r.wantsClose} {toHex r.proto}"
  | [_, status, fields, body, closing, head] =>
    let v : Response := ⟨(String.ofList status).toNat?.getD 0, readFields fields, ofHex body⟩
    if v.Valid then toHex (v.render (closing == "true".toList) (head == "true".toList))
    else "invalid"
  | _ => "?"

partial def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then return
    stdout.putStrLn (answer (String.ofList (line.toList.filter (· ≠ '\n'))))
    loop
  loop
