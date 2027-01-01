/-
The definitions of `Wandler/Http` as a program, for the Go tests to compare against. Until the
Go parser is proved to compute `parseRequest`, this is what connects the two.

It reads one query per line, with byte strings in hex, and answers each on one line:

* `parse <head> <body> <overhead> <bytes>`, with the limits of the server, where 0 is the default:
  `more`, `bad <status>`, or
  `done <method> <target> <name>:<value>,... <body> <rest> <wantsClose> <proto>`
* `render <now> <status> <name>:<value>,... <body> <closing> <head>`: `invalid` if a handler may not
  give the response, or its bytes at the time `<now>`, in answer to a `HEAD` request if `<head>` is
  `true`
* `answer <method> <bytes>`: `none`, or `some <status> <name>:<value>,... <body>`: the response to a
  request with this method, in what came back on a connection (`readAnswer`)
* `ask <address> <method> <target> <name>:<value>,... <body>`: `invalid` if a program may not send this
  request to the server at the address, or its bytes
* `segments <target>`: `none`, or `some <segment>,...`
* `query <target>` and `form <Content-Type> <body>`: `none`, or `some <name>:<value>,...`
* `route <method>:<pattern>,... <method> <target>`: `invalid` if a `Mux` may not have these routes, or
  `found <method>:<pattern> <name>:<value>,...`, or `refused <status> <allowed methods>`
* `hpack <max list> <block> ...`: what the blocks of one connection say, one answer for each block:
  `<name>:<value>,...;<table>;<maximum size>`, with `long` for the fields if they are larger than
  `<max list>`, or `bad` for the first block that says nothing
* `frames <max block> <bytes>`: what an HTTP/2 server does with these bytes after the preface, one
  word for each frame (`showFrame`, `part`, `stream:<id>:<error code>`), and at last `more` or
  `connection:<error code>`
* `h2-request <head> <body> <name>:<value>,... <content>`: `bad <status>`, or
  `done <method> <target> <name>:<value>,... <body> <proto>`: the request that a header section of
  HTTP/2 and content are, for a server with these limits
* `h2-trailer <name>:<value>,...`: whether these fields are a trailer section
* `h2-expects <name>:<value>,...`: whether the client may wait for 100 Continue, in a request with
  these fields
* `h2-response <now> <status> <name>:<value>,... <body>`: the header section of a response at the time
  `<now>`
* `h2-history <head> <body> <event> ...`: the HTTP history of connections that speak HTTP/2
  (`H2.h2Run`), for a server with these limits. An event is `recv:<connection>:<bytes>` or
  `send:<connection>:<bytes>`, as the server sees it. The answer has the events of the history, with
  a `;` between them: `req <connection> <stream> <method> <target> <name>:<value>,... <body> <proto>`,
  `bad <connection> <stream> <status>`, `resp <connection> <stream> <status> <name>:<value>,... <body>`,
  and `junk <connection>` if the server has sent what it may not send
* `kv <step> ...`: whether the steps explain the history of a database that held nothing at first
  (`Replay.run`): `explained <number of calls>`, or `refused <number of steps before the one that the
  model does not have>`. A step is `settle:<position>`, or a call: `get:<start>:<finish>:<binding>`,
  `get-failed:<start>:<finish>:<binding>`, `list` or `list-failed` with a page in place of the binding,
  or `committed`, `failed`, `unknown` or `view` with
  `:<start>:<finish>:<read>,...:<page>,...:<write>,...`. A binding, a read and a write have a table, a key and a
  value with a slash between them. `<finish>` is `-` for a call that did not return, and the value is
  `-` for no value
-/
import Wandler.Http.Answer
import Wandler.Http.Message
import Wandler.Http.H2.DatedSection
import Wandler.Http.H2.Run
import Wandler.Http.H2.Step
import Wandler.Http.Hpack.Decode
import Wandler.Http.RoutesFacts
import Wandler.Kv.Replay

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

def showParams (params : Option (List Param)) : String :=
  match params with
  | none => "none"
  | some params =>
    "some " ++ ",".intercalate (params.map fun p => s!"{toHex p.name}:{toHex p.value}")

def answerUrl (kind : String) (arguments : List Bytes) : String :=
  match kind, arguments with
  | "segments", [target] =>
    match Request.pathSegments { method := [], target, fields := [], body := [] } with
    | none => "none"
    | some segments => "some " ++ ",".intercalate (segments.map toHex)
  | "query", [target] =>
    showParams (Request.query { method := [], target, fields := [], body := [] })
  | "form", [contentType, body] =>
    showParams (Request.form
      { method := [], target := [], fields := [⟨ascii "Content-Type", contentType⟩], body })
  | _, _ => "?"

/-- The routes, each with its own text as the handler. -/
def readRoutes (s : String) : Option (List (Route String)) :=
  (s.splitOn ",").mapM fun text =>
    match text.splitOn ":" with
    | [method, pattern] =>
      (Pattern.parse (ofHex pattern.toList)).map fun pattern => ⟨ofHex method.toList, pattern, text⟩
    | _ => none

def answerRoute (routes method target : String) : String :=
  match readRoutes routes with
  | none => "invalid"
  | some routes =>
    if ¬ (Unambiguous routes ∧ MethodsAreTokens routes) then "invalid" else
      let request : Request :=
        { method := ofHex method.toList, target := ofHex target.toList, fields := [], body := [] }
      match routing routes request with
      | .found text values =>
        s!"found {text} " ++ ",".intercalate (values.map fun p => s!"{toHex p.name}:{toHex p.value}")
      | .refused response =>
        s!"refused {response.status} " ++ ",".intercalate (response.fields.map fun f => toHex f.value)

def writeFields (fields : List Field) : String :=
  ",".intercalate (fields.map fun f => s!"{toHex f.name}:{toHex f.value}")

/-- `Hpack.IsFieldBlock`, for one block after another. -/
def answerHpack (maxList : Nat) (table : Hpack.Table) : List String → List String
  | [] => []
  | block :: blocks =>
    match Hpack.decode Hpack.maxTable table (ofHex block.toList) with
    | none => ["bad"]
    | some (fields, table) =>
      let says := if maxList < Hpack.listSize fields then "long" else writeFields fields
      s!"{says};{writeFields table.entries};{table.maxSize}" :: answerHpack maxList table blocks

/-- A frame without what the Go package `h2` leaves out of its frames. -/
def showFrame : H2.Frame → String
  | .data stream endStream content padding =>
    s!"data:{stream}:{endStream}:{toHex content}:{H2.dataLength content padding}"
  | .headers stream endStream endHeaders _ fragment _ =>
    s!"headers:{stream}:{endStream}:{endHeaders}:{toHex fragment}"
  | .priority stream _ => s!"priority:{stream}"
  | .rstStream stream code => s!"reset:{stream}:{code}"
  | .settings settings =>
    "settings:" ++ ",".intercalate (settings.map fun (id, value) => s!"{id}={value}")
  | .settingsAck => "ack"
  | .pushPromise stream endHeaders _ fragment _ =>
    s!"push:{stream}:{endHeaders}:{toHex fragment}"
  | .ping ack octets => s!"ping:{ack}:{toHex octets}"
  | .goaway last code debug => s!"goaway:{last}:{code}:{toHex debug}"
  | .windowUpdate stream increment => s!"window:{stream}:{increment}"
  | .continuation stream endHeaders fragment =>
    s!"continuation:{stream}:{endHeaders}:{toHex fragment}"
  | .unknown type stream payload => s!"unknown:{type}:{stream}:{toHex payload}"

/-- `H2.nextStep`, again and again. Each step that goes on reads a frame, so the octets are enough
fuel. -/
def answerFrames (maxBlock : Nat) (receiving : Option H2.Unfinished) (octets : Bytes) :
    List String :=
  go (octets.length + 1) receiving octets
where
  go : Nat → Option H2.Unfinished → Bytes → List String
    | 0, _, _ => ["?"]
    | fuel + 1, receiving, octets =>
      match H2.nextStep maxBlock receiving octets with
      | .more => ["more"]
      | .part receiving rest => "part" :: go fuel receiving rest
      | .piece (.block stream endStream block) rest =>
        showFrame (.headers stream endStream true none block none) :: go fuel none rest
      | .piece (.frame frame) rest => showFrame frame :: go fuel none rest
      | .streamError stream code rest => s!"stream:{stream}:{code.toNat}" :: go fuel none rest
      | .connectionError code => [s!"connection:{code.toNat}"]

/-- `H2.readRequest`. -/
def answerH2Request (limits : Limits) (fields : List Field) (content : Bytes) : String :=
  match H2.readRequest limits fields content with
  | .error why => s!"bad {(Response.refusal why).status}"
  | .ok request =>
    s!"done {toHex request.method} {toHex request.target} {writeFields request.fields} " ++
      s!"{toHex request.body} {toHex request.proto}"

/-- The connection with this number, in the first run of the first server. -/
def readConnection (number : String) : Conn := ⟨⟨0, 0⟩, .ofNat 64 (number.toNat?.getD 0)⟩

def readNetEvent (s : String) : Option NetEvent :=
  match s.splitOn ":" with
  | ["recv", connection, octets] => some (.recv (readConnection connection) (ofHex octets.toList))
  | ["send", connection, octets] => some (.send (readConnection connection) (ofHex octets.toList))
  | _ => none

def showEvent : Event → String
  | .req ⟨connection, stream⟩ request =>
    s!"req {connection.number.toNat} {stream} {toHex request.method} {toHex request.target} " ++
      s!"{writeFields request.fields} {toHex request.body} {toHex request.proto}"
  | .bad ⟨connection, stream⟩ why =>
    s!"bad {connection.number.toNat} {stream} {(Response.refusal why).status}"
  | .resp ⟨connection, stream⟩ response =>
    s!"resp {connection.number.toNat} {stream} {response.status} {writeFields response.fields} " ++
      toHex response.body
  | .junk ⟨connection, _⟩ => s!"junk {connection.number.toNat}"

/-- `H2.h2Run`. -/
def answerH2History (limits : Limits) (events : List String) : String :=
  match events.mapM readNetEvent with
  | none => "?"
  | some history => ";".intercalate ((H2.h2Run limits history).map showEvent)

/-- The limits of a `Config` with these fields, as `limitsOf` in `Wandler/Spec/Serve.lean`. -/
def readLimits (head body overhead : List Char) : Limits where
  head := orDefault head Limits.default.head
  body := orDefault body Limits.default.body
  overhead := orDefault overhead Limits.default.overhead
where
  orDefault (digits : List Char) (byDefault : Nat) : Nat :=
    match (String.ofList digits).toNat? with
    | none | some 0 => byDefault
    | some n => n

/-- `readAnswer`. -/
def answerAnswer (method received : Bytes) : String :=
  match readAnswer method received with
  | none => "none"
  | some response =>
    s!"some {response.status} {writeFields response.fields} {toHex response.body}"

/-- `Request.asSent`, as bytes. -/
def answerAsk (address : Bytes) (request : Request) : String :=
  if request.Askable address then toHex (request.asSent address).bytes else "invalid"

def readBinding (s : String) : Option (Replay.Key × Option Bytes) :=
  match s.splitOn "/" with
  | [table, key, value] =>
    some ((ofHex table.toList, ofHex key.toList), if value = "-" then none else some (ofHex value.toList))
  | _ => none

def readBindings (s : String) : Option (List (Replay.Key × Option Bytes)) :=
  if s.isEmpty then some [] else (s.splitOn ",").mapM readBinding

def readPage (s : String) : Option (Replay.Range × List (Bytes × Bytes)) :=
  let rec rows : List String → Option (List (Bytes × Bytes))
    | [] => some []
    | key :: value :: rest => do some ((ofHex key.toList, ofHex value.toList) :: (← rows rest))
    | _ => none
  match s.splitOn "/" with
  | table :: after :: limit :: rest => do
    let range : Replay.Range := ⟨ofHex table.toList, ofHex after.toList, ← limit.toNat?⟩
    some (range, ← rows rest)
  | _ => none

def readPages (s : String) : Option (List (Replay.Range × List (Bytes × Bytes))) :=
  if s.isEmpty then some [] else (s.splitOn ",").mapM readPage

def readKvStep (s : String) : Option Replay.Step := do
  let timed (start finish : String) (call : Replay.Call) : Option Replay.Step := do
    let start ← start.toNat?
    let finish ← if finish = "-" then some none else finish.toNat?.map some
    some (.call { start, finish, call })
  match s.splitOn ":" with
  | ["settle", position] => position.toNat?.map .settle
  | ["get", start, finish, binding] =>
    let (key, seen) ← readBinding binding
    timed start finish (.get key seen)
  | ["get-failed", start, finish, binding] =>
    let (key, _) ← readBinding binding
    timed start finish (.getFailed key)
  | ["list", start, finish, page] =>
    let (range, seen) ← readPage page
    timed start finish (.list range seen)
  | ["list-failed", start, finish, page] =>
    let (range, _) ← readPage page
    timed start finish (.listFailed range)
  | [kind, start, finish, reads, lists, writes] =>
    let txn : Replay.Txn :=
      { reads := ← readBindings reads, lists := ← readPages lists, writes := ← readBindings writes }
    match kind with
    | "committed" => timed start finish (.committed txn)
    | "failed" => timed start finish (.failed txn)
    | "unknown" => timed start finish (.unknown txn)
    | "view" => timed start finish (.view txn)
    | _ => none
  | _ => none

def answerKv (steps : List String) : String :=
  match steps.mapM readKvStep with
  | none => "?"
  | some steps =>
    match Replay.run {} steps with
    | .ok _ => s!"explained {(Replay.callsOf steps).length}"
    | .error left => s!"refused {steps.length - 1 - left}"

def answer (line : String) : String :=
  let words := line.splitOn " "
  if ["segments", "query", "form"].contains (words.headD "") then
    answerUrl (words.headD "") (words.tail.map fun word => ofHex word.toList)
  else if let ["answer", method, received] := words then
    answerAnswer (ofHex method.toList) (ofHex received.toList)
  else if let ["ask", address, method, target, fields, body] := words then
    answerAsk (ofHex address.toList)
      { method := ofHex method.toList, target := ofHex target.toList
        fields := readFields fields.toList, body := ofHex body.toList }
  else if let ["route", routes, method, target] := words then answerRoute routes method target
  else if let "hpack" :: maxList :: blocks := words then
    " ".intercalate (answerHpack (maxList.toNat?.getD 0) ⟨[], Hpack.maxTable⟩ blocks)
  else if let ["frames", maxBlock, octets] := words then
    " ".intercalate (answerFrames (maxBlock.toNat?.getD 0) none (ofHex octets.toList))
  else if let ["h2-request", head, body, fields, content] := words then
    answerH2Request ⟨head.toNat?.getD 0, body.toNat?.getD 0, 0⟩ (readFields fields.toList)
      (ofHex content.toList)
  else if let ["h2-trailer", fields] := words then
    toString (decide (H2.IsTrailerSection (readFields fields.toList)))
  else if let ["h2-expects", fields] := words then
    toString (decide (H2.ExpectsContinue (readFields fields.toList)))
  else if let ["h2-response", now, status, fields, body, sized] := words then
    writeFields (H2.datedSection (now.toNat?.getD 0)
      ⟨status.toNat?.getD 0, readFields fields.toList, ofHex body.toList⟩ (sized == "true"))
  else if let "kv" :: steps := words then answerKv (steps.filter (!·.isEmpty))
  else if let "h2-history" :: head :: body :: events := words then
    answerH2History ⟨head.toNat?.getD 0, body.toNat?.getD 0, 0⟩ events
  else match words.map String.toList with
  | [_, head, body, overhead, bs] =>
    match parseRequest (readLimits head body overhead) (ofHex bs) with
    | .more => "more"
    | .bad why => s!"bad {(Response.refusal why).status}"
    | .done r rest =>
      let fields := ",".intercalate (r.fields.map fun f => s!"{toHex f.name}:{toHex f.value}")
      s!"done {toHex r.method} {toHex r.target} {fields} {toHex r.body} {toHex rest} {r.wantsClose} {toHex r.proto}"
  | [_, now, status, fields, body, closing, head] =>
    let v : Response := ⟨(String.ofList status).toNat?.getD 0, readFields fields, ofHex body⟩
    let now := (String.ofList now).toNat?.getD 0
    if v.Valid then toHex (v.render now (closing == "true".toList) (head == "true".toList))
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
