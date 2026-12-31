/-
The definitions of `Wandler/Http` as a program, for the Go tests to compare against. Until the
Go parser is proved to compute `parseRequest`, this is what connects the two.

It reads one query per line, with byte strings in hex, and answers each on one line:

* `parse <bytes>`: `more`, `bad`, or
  `done <method> <target> <name>:<value>,... <body> <rest> <wantsClose>`
* `render <status> <name>:<value>,... <body> <closing>`: `invalid` if a handler may not give the
  response, or its bytes
* `hpack <block> ...`: what the blocks of one connection say, one answer for each block:
  `<name>:<value>,...;<table>;<maximum size>`, or `bad` for the first one that is refused
-/
import Wandler.Http.Message
import Wandler.Http.Hpack.Decode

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

def writeFields (fields : List Field) : String :=
  ",".intercalate (fields.map fun f => s!"{toHex f.name}:{toHex f.value}")

/-- `Hpack.Accepts`, for one block after another. -/
def answerHpack (table : Hpack.Table) : List String → List String
  | [] => []
  | block :: blocks =>
    match Hpack.decode Hpack.maxTable table (ofHex block.toList) with
    | none => ["bad"]
    | some (fields, table) =>
      if Hpack.listSize fields ≤ Hpack.maxList then
        s!"{writeFields fields};{writeFields table.entries};{table.maxSize}" ::
          answerHpack table blocks
      else ["bad"]

def answer (line : String) : String :=
  if line.startsWith "hpack " then
    " ".intercalate (answerHpack ⟨[], Hpack.maxTable⟩ ((line.splitOn " ").drop 1))
  else match (line.splitOn " ").map String.toList with
  | [_, bs] =>
    match parseRequest (ofHex bs) with
    | .more => "more"
    | .bad => "bad"
    | .done r rest =>
      let fields := ",".intercalate (r.fields.map fun f => s!"{toHex f.name}:{toHex f.value}")
      s!"done {toHex r.method} {toHex r.target} {fields} {toHex r.body} {toHex rest} {r.wantsClose}"
  | [_, status, fields, body, closing] =>
    let v : Response := ⟨(String.ofList status).toNat?.getD 0, readFields fields, ofHex body⟩
    if v.Valid then toHex (v.render (closing == "true".toList)) else "invalid"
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
