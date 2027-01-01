/-
HTTP/1.1 messages: from bytes to requests and responses, and back.

`parse` is the one place that decides where a message ends. It is generic in how the head is
read (`readHead`), so requests and responses share it. It reads a *prefix* of a stream, so it
has three answers: `more` (undecided, wait for bytes), `bad`, and `done m rest`. `parse_append`
says that more bytes never change a decision; everything about how TCP cuts the stream into
reads rests on that theorem.

These functions are not the definition of a message. That is `IsRequest` and `IsResponse` in
`Wandler/Http/Rfc9112.lean`, which follow the RFC rule by rule. `Wandler/Http/Agree.lean` proves
that `parseRequest` reads exactly the requests of the RFC that Wandler supports (`Supported`), and
`parseResponse` exactly the responses that the specification understands (`Understood`).
-/
module

public import Wandler.Http.Uri

@[expose] public section

namespace Wandler

/-- The longest head (start line, fields and the blank line) a request may have. -/
def maxHead : Nat := 65536

/-- The longest request body. -/
def maxBody : Nat := 1048576

def crlf : Bytes := [13, 10]
def crlf2 : Bytes := [13, 10, 13, 10]

/-! ## Where a message ends -/

/-- What a prefix of a byte stream starts with. -/
inductive Parse (α : Type) where
  | more
  | bad
  | done (a : α) (rest : Bytes)
deriving Repr, DecidableEq

/-- Split at the first empty line (CRLF CRLF). -/
def splitHead : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if (b :: bs).take 4 = crlf2 then some ([], (b :: bs).drop 4)
    else (splitHead bs).map fun (h, r) => (b :: h, r)

/-- Parse one message. `limit` is the longest head, if there is a limit. `readHead` reads the head:
what it says and the length of the body. -/
def parse {α : Type} (limit : Option Nat) (readHead : Bytes → Option (α × Nat)) (bs : Bytes) :
    Parse (α × Bytes) :=
  match splitHead bs with
  | none => if limit.any (· ≤ bs.length) then .bad else .more
  | some (h, r) =>
    if limit.any (· < h.length + 4) then .bad
    else match readHead h with
      | none => .bad
      | some (a, n) => if n ≤ r.length then .done (a, r.take n) (r.drop n) else .more

/-! ### More bytes never change a decision -/

theorem splitHead_length {bs h r : Bytes} (e : splitHead bs = some (h, r)) :
    h.length + 4 + r.length = bs.length := by
  induction bs generalizing h with
  | nil => simp [splitHead] at e
  | cons b bs ih =>
    rw [splitHead] at e
    split at e
    · next ht =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have := congrArg List.length ht
      simp [crlf2] at this
      simp; omega
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨⟨h', r'⟩, e', rfl, rfl⟩ := e
      have := ih e'
      simp at this ⊢; omega

theorem splitHead_append {bs h r : Bytes} (x : Bytes) (e : splitHead bs = some (h, r)) :
    splitHead (bs ++ x) = some (h, r ++ x) := by
  induction bs generalizing h with
  | nil => simp [splitHead] at e
  | cons b bs ih =>
    have hlen := splitHead_length e
    have h4 : 4 ≤ (b :: bs).length := by omega
    have ht : (b :: bs ++ x).take 4 = (b :: bs).take 4 := by
      rw [List.take_append_of_le_length h4]
    rw [splitHead] at e
    rw [List.cons_append, splitHead, ← List.cons_append, ht]
    split at e
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [ite_eq_left hc, List.drop_append_of_le_length h4]
    · next hc =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨⟨h', r'⟩, e', rfl, rfl⟩ := e
      rw [ite_eq_right hc, ih e']; rfl

/-- An empty line that appears only once `x` arrives ends after `bs`. -/
theorem splitHead_append_none {bs x h r : Bytes} (e : splitHead bs = none)
    (e' : splitHead (bs ++ x) = some (h, r)) : bs.length < h.length + 4 := by
  induction bs generalizing h with
  | nil => simp
  | cons b bs ih =>
    rw [splitHead] at e
    split at e
    · cases e
    · next hc =>
      rw [List.cons_append, splitHead] at e'
      split at e'
      · next hc' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, -⟩ := e'
        rcases Nat.lt_or_ge (b :: bs).length 4 with h4 | h4
        · simpa using h4
        · rw [← List.cons_append, List.take_append_of_le_length h4] at hc'
          exact absurd hc' hc
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e'
        obtain ⟨⟨h', r'⟩, e'', rfl, rfl⟩ := e'
        have := ih (by simpa using e) e''
        simp; omega

theorem parse_append_done {α : Type} {limit : Option Nat} {f : Bytes → Option (α × Nat)}
    {bs rest : Bytes} {a : α × Bytes} (x : Bytes) (e : parse limit f bs = .done a rest) :
    parse limit f (bs ++ x) = .done a (rest ++ x) := by
  unfold parse at e ⊢
  split at e
  · split at e <;> cases e
  · next h r hs =>
    rw [splitHead_append x hs]
    split at e
    · cases e
    · next hm =>
      simp only [ite_eq_right hm]
      split at e
      · cases e
      · next a' n hf =>
        split at e
        · next hn =>
          cases e
          have : n ≤ (r ++ x).length := by simp; omega
          simp only [ite_eq_left this]
          rw [List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
        · cases e

theorem parse_append_bad {α : Type} {limit : Option Nat} {f : Bytes → Option (α × Nat)}
    {bs : Bytes} (x : Bytes) (e : parse limit f bs = .bad) : parse limit f (bs ++ x) = .bad := by
  unfold parse at e ⊢
  split at e
  · next hs =>
    split at e
    · next hm =>
      obtain ⟨m, rfl, hm⟩ := (Option.any_eq_true _ _).1 hm
      have hm := of_decide_eq_true hm
      split
      · rw [ite_eq_left (by simp; omega)]
      · next h r hs' =>
        have := splitHead_append_none hs hs'
        rw [ite_eq_left (by simp; omega)]
    · cases e
  · next h r hs =>
    rw [splitHead_append x hs]
    split at e
    · next hm => simp only [ite_eq_left hm]
    · next hm =>
      simp only [ite_eq_right hm]
      split at e
      · rfl
      · split at e <;> cases e

/-- A message is not empty: parsing one makes progress. -/
theorem parse_rest_lt {α : Type} {limit : Option Nat} {f : Bytes → Option (α × Nat)}
    {bs rest : Bytes} {a : α × Bytes} (e : parse limit f bs = .done a rest) :
    rest.length < bs.length := by
  unfold parse at e
  split at e
  · split at e <;> cases e
  · next h r hs =>
    have := splitHead_length hs
    split at e
    · cases e
    · split at e
      · cases e
      · split at e
        · cases e; simp; omega
        · cases e

/-! ## Heads -/

/-- A header field. Names keep their case; compare them with `Fields.values`. -/
structure Field where
  name : Bytes
  value : Bytes
deriving Repr, DecidableEq

/-- Split a head at CRLF. A CR or LF that is not part of a CRLF is an error: servers that
disagree about such a line disagree about where the request ends. -/
def splitLines : Bytes → Option (List Bytes)
  | [] => some [[]]
  | [b] => if b = 13 ∨ b = 10 then none else some [[b]]
  | b :: b' :: bs =>
    if b = 13 then
      if b' = 10 then (splitLines bs).map ([] :: ·) else none
    else if b = 10 then none
    else match splitLines (b' :: bs) with
      | some (l :: ls) => some ((b :: l) :: ls)
      | _ => none

def readField (line : Bytes) : Option Field :=
  let name := line.takeWhile (· ≠ 58)
  match line.dropWhile (· ≠ 58) with
  | [] => none
  | _ :: value =>
    let value := Bytes.trim value
    if name ≠ [] ∧ name.all Byte.isToken ∧ value.all Byte.isFieldValue then
      some ⟨name, value⟩
    else none

/-- The values of the fields named `name` (given in lower case). -/
def Fields.values (fs : List Field) (name : Bytes) : List Bytes :=
  (fs.filter fun f => Bytes.toLower f.name = name).map Field.value

/-- The length of the body. -/
def Fields.bodyLength (fs : List Field) : Option Nat :=
  if Fields.values fs (ascii "transfer-encoding") ≠ [] then none
  else match Fields.values fs (ascii "content-length") with
    | [] => some 0
    | [v] => Bytes.toNat? v
    | _ => none

/-- The start line and the fields of a head. -/
def readLines (head : Bytes) : Option (Bytes × List Field) :=
  match splitLines head with
  | some (start :: fields) => (fields.mapM readField).map (start, ·)
  | _ => none

/-! ## Requests -/

structure Request where
  method : Bytes
  target : Bytes
  fields : List Field
  body : Bytes
  /-- The version that the client speaks: `HTTP/1.1` or `HTTP/1.0`. A request of HTTP/2 has `HTTP/2.0`
  (`Wandler/Http/H2/Message.lean`). -/
  proto : Bytes := ascii "HTTP/1.1"
deriving Repr, DecidableEq

/-- The connection is closed after the response: the client speaks HTTP/1.0, or asks for it. In
HTTP/1.0 a connection is kept only if both ends agree to with `Connection: keep-alive` (RFC 9112,
9.3), which Wandler does not do. -/
def Request.wantsClose (r : Request) : Bool :=
  r.proto = ascii "HTTP/1.0" ||
    (Fields.values r.fields (ascii "connection")).any (Bytes.toLower · = ascii "close")

/-- The parser's check of `Host`, for a request with the version `version`: one field at most, with
a valid value, and one at least unless the version is HTTP/1.0. -/
def hostOk (version : Bytes) (hosts : List Bytes) : Bool :=
  hosts.length ≤ 1 && isHostPort (hosts.headD []) &&
    (hosts.length = 0 → version = ascii "HTTP/1.0")

/-- A request's head, as a request with no body, and the length of its body. -/
def readRequestHead (head : Bytes) : Option (Request × Nat) :=
  match readLines head with
  | none => none
  | some (start, fields) =>
    match Bytes.splitAt 32 start, Fields.bodyLength fields with
    | [method, target, version], some n =>
      if method ≠ [] ∧ method.all Byte.isToken ∧
          method ≠ ascii "CONNECT" ∧
          isTarget method target ∧
          (version = ascii "HTTP/1.1" ∨ version = ascii "HTTP/1.0") ∧
          hostOk version (Fields.values fields (ascii "host")) ∧ n ≤ maxBody then
        some (⟨method, target, fields, [], version⟩, n)
      else none
    | _, _ => none

def parseRequest (bs : Bytes) : Parse Request :=
  match parse (some maxHead) readRequestHead bs with
  | .more => .more
  | .bad => .bad
  | .done (r, body) rest => .done { r with body } rest

/-! ## Responses -/

/-- The fields that delimit messages or manage the connection, in lower case. -/
def framingNames : List Bytes :=
  [ascii "content-length", ascii "transfer-encoding", ascii "connection"]

def Field.isFraming (f : Field) : Bool := framingNames.contains (Bytes.toLower f.name)

/-- A response. The framework writes the framing fields itself, so they are not in `fields`. -/
structure Response where
  status : Nat
  /-- The header fields that the handler added, in order. -/
  fields : List Field := []
  body : Bytes
deriving Repr, DecidableEq

/-- Fields that are read back as they were written. -/
def Field.WellFormed (f : Field) : Prop :=
  f.name ≠ [] ∧ f.name.all Byte.isToken ∧ f.value.all Byte.isFieldValue ∧
    Bytes.trim f.value = f.value

/-- The fields a handler may add: well-formed, and not the framework's own. -/
def Field.Addable (f : Field) : Prop := f.WellFormed ∧ f.isFraming = false

/-- A response with this status has no body, whatever its fields say (RFC 9112, 6.3, rule 1). The
other statuses of that rule, 1xx, are not final. -/
def Response.noBody (v : Response) : Bool := v.status = 204 || v.status = 304

/-- The responses a handler may give: the status is a final one, there is a body only if the status
allows one, and the names of the fields are in lower case, as `AddHeader` leaves them. The case of a
name has no meaning (RFC 9110, 5.1), and HTTP/2 allows lower case only (RFC 9113, 8.2), so with this
a response is the same value in every version. -/
def Response.Valid (v : Response) : Prop :=
  (200 ≤ v.status ∧ v.status ≤ 599 ∧ (v.noBody = true → v.body = [])) ∧
    ∀ f ∈ v.fields, f.Addable ∧ Bytes.toLower f.name = f.name

instance (f : Field) : Decidable f.WellFormed := by unfold Field.WellFormed; infer_instance
instance (f : Field) : Decidable f.Addable := by unfold Field.Addable; infer_instance
instance (v : Response) : Decidable v.Valid := by unfold Response.Valid; infer_instance

/-- A field line, without its CRLF. -/
def Field.render (f : Field) : Bytes := f.name ++ ascii ": " ++ f.value

/-- What a client gets of the response `v` to a request with the method `method`. For `HEAD` it is
the response without its body: "The HEAD method is identical to GET except that the server MUST NOT
send content in the response" (RFC 9110, 9.3.2). -/
def Response.onWire (method : Bytes) (v : Response) : Response :=
  if method = ascii "HEAD" then { v with body := [] } else v

/-- The bytes of a response. `close` announces that the server closes the connection. A response
that has no body has no `Content-Length` either: "A server MUST NOT send a Content-Length header
field in any response with a status code of 1xx (Informational) or 204 (No Content)" (RFC 9110,
8.6), and in a 304 it would have to be the length of the response to a `GET`.

With `head`, the bytes answer a `HEAD` request: the body is not sent, and `Content-Length` is the
length that it has. -/
def Response.render (close : Bool) (v : Response) (head : Bool := false) : Bytes :=
  ascii "HTTP/1.1 " ++ Bytes.ofNat v.status ++ ascii " " ++
    (if v.noBody then [] else ascii "\r\nContent-Length: " ++ Bytes.ofNat v.body.length) ++
    v.fields.flatMap (crlf ++ ·.render) ++
    (if close then ascii "\r\nConnection: close" else []) ++ crlf2 ++
    (if v.noBody || head then [] else v.body)

/-- The status code of a status line: `HTTP/1.1`, three digits, and a reason that may be empty. -/
def readStatusLine (line : Bytes) : Option Nat :=
  match cutByte 32 line with
  | none => none
  | some (version, rest) =>
    match cutByte 32 rest with
    | none => none
    | some (status, reason) =>
      if version = ascii "HTTP/1.1" ∧ status.length = 3 ∧ status.all Byte.isDigit ∧
          reason.all Byte.isFieldValue then
        Bytes.toNat? status
      else none

/-- A response's head, as a response with no body, and the length of its body. `method` is the
method of the request that it answers. Interim responses (1xx), responses with a
`Transfer-Encoding` and responses that end when the connection is closed are not read. A response
to `HEAD`, or with the status 204 or 304, has no body, whatever its fields say. -/
def readResponseHead (method : Bytes) (head : Bytes) : Option (Response × Nat) :=
  match readLines head with
  | none => none
  | some (start, fields) =>
    match readStatusLine start with
    | none => none
    | some status =>
      if (100 ≤ status ∧ status ≤ 199) ∨ Fields.values fields (ascii "transfer-encoding") ≠ [] then
        none
      else if method = ascii "HEAD" ∨ status = 204 ∨ status = 304 then
        some (⟨status, fields.filter (!·.isFraming), []⟩, 0)
      else match Fields.values fields (ascii "content-length") with
        | [value] => (Bytes.toNat? value).map fun n => (⟨status, fields.filter (!·.isFraming), []⟩, n)
        | _ => none

/-- The response at the start of `bs`, in answer to a request with the method `method`: where a
response ends depends on that method (RFC 9112, 6.3). Clients differ in how long a head they accept,
so none is too long here. -/
def parseResponse (method : Bytes) (bs : Bytes) : Parse Response :=
  match parse none (readResponseHead method) bs with
  | .more => .more
  | .bad => .bad
  | .done (v, body) rest => .done { v with body } rest

/-- What the framework answers to bytes that are not a request. -/
def Response.badRequest : Response := { status := 400, body := ascii "Bad Request\n" }

end Wandler
