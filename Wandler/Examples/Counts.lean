/-
The model of an example application that takes files which may be larger than its memory, and says how many
lines and bytes they have.

    PUT /files/NAME    the body is the file: {"lines": 3, "bytes": 20}
    GET /files/NAME    the same numbers, for the file that was last put there
    GET /health        200 or 503: whether a load balancer should send requests here

The state of the model is the files, with all their content. The program keeps the numbers and no file, and
counts while the file arrives. That nobody can tell the difference is what is proved.

The model does not say when a file arrives in which pieces, and what the server answers before it has all. A
request acts when it is complete, as in every model. What the server may answer before follows from it
(`App.AnswersEarly` in `Wandler/App/UploadApp.lean`): here, that the name is not one, or that the file is too
long, and never numbers.

This file is the whole model, and has no proofs. What clients can rely on is stated in
`Wandler/Examples/CountsGuarantees.lean`.
-/
module

public import Wandler.App.UploadRoutes
public import Wandler.Json.Http

@[expose] public section

noncomputable section

namespace Wandler.Counts

/-! ## The state -/

abbrev FileName : Type := Bytes

/-- The state: each file that was put, with its content. The last one is the first in the list, so
`files.lookup name` is the content that was last put under this name. -/
abbrev Files : Type := List (FileName × Bytes)

structure Numbers where
  lines : Nat
  bytes : Nat
deriving DecidableEq

/-- How many line feeds and how many bytes the content of a file has. -/
def numbersOf (content : Bytes) : Numbers := ⟨content.count 0x0a, content.length⟩

/-! ## The actions -/

inductive Action where
  | put (name : FileName) (content : Bytes)
  | get (name : FileName)
  /-- A load balancer asks whether to send requests here. -/
  | health

inductive Result where
  | numbers (counted : Numbers)
  /-- No file was put there. -/
  | missing
  | healthy
  /-- The database has failed, or the server is about to end. -/
  | unavailable

/-- What the actions do. Only `put` changes the state. Every action may be `unavailable` at any time, and then
nothing has happened. -/
inductive Step (files : Files) :
    (action : Action) → (result : Result) → (filesAfter : Files) → Prop
  | put {name : FileName} {content : Bytes} :
      Step files (.put name content) (.numbers (numbersOf content)) ((name, content) :: files)
  | get {name : FileName} {content : Bytes} :
      files.lookup name = some content → Step files (.get name) (.numbers (numbersOf content)) files
  | getMissing {name : FileName} :
      files.lookup name = none → Step files (.get name) .missing files
  | health : Step files .health .healthy files
  | unavailable {action : Action} : Step files action .unavailable files

/-! ## The responses -/

/-- `{"lines": …, "bytes": …}` -/
def Numbers.toJson (numbers : Numbers) : Json :=
  .object [(ascii "lines", .int numbers.lines), (ascii "bytes", .int numbers.bytes)]

/-- `{"error": message}` -/
def errorResponse (status : Nat) (message : Bytes) : Response :=
  .json status (.object [(ascii "error", .string message)])

def Result.response : Result → Response
  | .numbers counted => .json 200 counted.toJson
  | .missing => errorResponse 404 (ascii "no file was put there")
  | .healthy => .json 200 (.object [(ascii "healthy", .bool true)])
  | .unavailable => errorResponse 503 (ascii "try again")

def badName : Response := errorResponse 400 (ascii "a name has 1 to 64 letters, digits, - and _")

def tooLong : Response := errorResponse 413 (ascii "a file has at most 1 TiB")

/-! ## What a request does -/

/-- 1 to 64 letters, digits, `-` and `_`. -/
def IsName (name : Bytes) : Prop :=
  1 ≤ name.length ∧ name.length ≤ 64 ∧
    ∀ byte ∈ name, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"

instance (name : Bytes) : Decidable (IsName name) := by unfold IsName; infer_instance

/-- The length of the longest file: 1 TiB. -/
abbrev maxFile : Nat := 2 ^ 40

/-- The length of the longest body of a request that is not a `PUT` of a file. -/
abbrev maxBody : Nat := 1024

/-- Act once, and answer with the result. -/
abbrev act (action : Action) : Procedure Action Result :=
  .perform action fun result => .respond result.response

/-- The routes of the application, and what each does. -/
def routes : List (Route (RouteProcedure Action Result)) :=
  [ { method := ascii "PUT"
      pattern := [.constant (ascii "files"), .named (ascii "name")]
      handler := fun request values =>
        if ¬ IsName (segmentOf values (ascii "name")) then .respond badName
        else if request.body.length ≤ maxFile then
          act (.put (segmentOf values (ascii "name")) request.body)
        else .respond tooLong },
    { method := ascii "GET"
      pattern := [.constant (ascii "files"), .named (ascii "name")]
      handler := takesUpTo maxBody fun _ values => act (.get (segmentOf values (ascii "name"))) },
    { method := ascii "GET"
      pattern := [.constant (ascii "health")]
      handler := takesUpTo maxBody fun _ _ => act .health } ]

/-- The application. At first there are no files. -/
abbrev app : App where
  State := Files
  Action := Action
  Result := Result
  initial := []
  step := Step
  procedure := routedProcedure routes

end Wandler.Counts
