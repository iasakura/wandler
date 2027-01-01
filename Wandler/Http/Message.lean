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

public import Wandler.Http.ChunkExt
public import Wandler.Http.Date

@[expose] public section

namespace Wandler

/-- The limits that a server keeps on requests. A request that exceeds one of them is refused. The
program chooses them (`wandler.Config`). The values here are those of a program that does not. -/
structure Limits where
  /-- The longest head, in bytes: the start line, the fields and the empty line after them. HTTP/2
  has other bytes for them, and measures them in another way (`H2.Supported.head`). -/
  head : Nat := 65536
  /-- The longest body, in bytes, without its transfer coding. -/
  body : Nat := 1048576
  /-- The most bytes of a chunked body that are not its data. HTTP/2 has no chunked bodies. -/
  overhead : Nat := 1048576
deriving Repr, DecidableEq

/-- The limits of a program that does not choose any. -/
def Limits.default : Limits := {}

def crlf : Bytes := [13, 10]
def crlf2 : Bytes := [13, 10, 13, 10]

/-! ## Where a message ends -/

/-- Why a server refuses what a client sent in the place of a request. -/
inductive Refusal where
  /-- It is not a request that the server supports, whatever its limits are. -/
  | malformed
  /-- The start line and the fields are longer than `Limits.head`. -/
  | headTooLong
  /-- The body has more data than `Limits.body`, or more bytes that are not its data than
  `Limits.overhead`. -/
  | bodyTooLong
deriving Repr, DecidableEq

/-- What a prefix of a byte stream starts with: a message (`done`), or what is no message whatever
follows it (`bad`), or neither is decided yet (`more`). -/
inductive Parse (α : Type) where
  | more
  | bad (why : Refusal)
  | done (a : α) (rest : Bytes)
deriving Repr, DecidableEq

/-- Split at the first empty line (CRLF CRLF). -/
def splitHead : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if (b :: bs).take 4 = crlf2 then some ([], (b :: bs).drop 4)
    else (splitHead bs).map fun (h, r) => (b :: h, r)

/-- Parse one message. `limit` is the longest head, if there is a limit. `readHead` reads the head:
what it says, and how its body is delimited. `readBody` reads a body that is delimited so, at the
start of the bytes after the head. -/
def parse {α β : Type} (limit : Option Nat) (readHead : Bytes → Option (α × β))
    (readBody : β → Bytes → Parse Bytes) (bs : Bytes) : Parse (α × Bytes) :=
  match splitHead bs with
  | none => if limit.any (· < bs.length) then .bad .headTooLong else .more
  | some (h, r) =>
    if limit.any (· < h.length + 4) then .bad .headTooLong
    else match readHead h with
      | none => .bad .malformed
      | some (a, kind) =>
        match readBody kind r with
        | .more => .more
        | .bad why => .bad why
        | .done body rest => .done (a, body) rest

/-- A body of `n` bytes. -/
def readLength (n : Nat) (bs : Bytes) : Parse Bytes :=
  if n ≤ bs.length then .done (bs.take n) (bs.drop n) else .more

/-- A way to read bodies whose decisions stand when more bytes arrive. -/
structure StableBody {β : Type} (readBody : β → Bytes → Parse Bytes) : Prop where
  le : ∀ {kind bs body rest}, readBody kind bs = .done body rest → rest.length ≤ bs.length
  bad : ∀ {kind bs why} x, readBody kind bs = .bad why → readBody kind (bs ++ x) = .bad why
  done : ∀ {kind bs body rest} x, readBody kind bs = .done body rest →
    readBody kind (bs ++ x) = .done body (rest ++ x)

theorem readLength_stable : StableBody readLength where
  le {n bs body rest} h := by
    unfold readLength at h
    split at h
    · cases h; simp
    · cases h
  bad {n bs why} x h := by
    unfold readLength at h
    split at h <;> cases h
  done {n bs body rest} x h := by
    unfold readLength at h ⊢
    split at h
    · next hn =>
      cases h
      rw [ite_eq_left (by simp; omega), List.take_append_of_le_length hn,
        List.drop_append_of_le_length hn]
    · cases h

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

section stable
variable {α β : Type} {limit : Option Nat} {f : Bytes → Option (α × β)}
  {g : β → Bytes → Parse Bytes} (hg : StableBody g)
include hg

theorem parse_append_done {bs rest : Bytes} {a : α × Bytes} (x : Bytes)
    (e : parse limit f g bs = .done a rest) : parse limit f g (bs ++ x) = .done a (rest ++ x) := by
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
      · next a' kind hf =>
        cases hb : g kind r with
        | more => rw [hb] at e; cases e
        | bad => rw [hb] at e; cases e
        | done body rest' =>
          rw [hb] at e
          cases e
          rw [hg.done x hb]

theorem parse_append_bad {bs : Bytes} {why : Refusal} (x : Bytes)
    (e : parse limit f g bs = .bad why) : parse limit f g (bs ++ x) = .bad why := by
  unfold parse at e ⊢
  split at e
  · next hs =>
    split at e
    · next hm =>
      cases e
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
    · next hm => cases e; simp only [ite_eq_left hm]
    · next hm =>
      simp only [ite_eq_right hm]
      split at e
      · cases e; rfl
      · next a' kind hf =>
        cases hb : g kind r with
        | more => rw [hb] at e; cases e
        | bad why => rw [hb] at e; cases e; rw [hg.bad x hb]
        | done body rest' => rw [hb] at e; cases e

/-- A message is not empty: parsing one makes progress. -/
theorem parse_rest_lt {bs rest : Bytes} {a : α × Bytes} (e : parse limit f g bs = .done a rest) :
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
      · next a' kind hf =>
        cases hb : g kind r with
        | more => rw [hb] at e; cases e
        | bad => rw [hb] at e; cases e
        | done body rest' =>
          rw [hb] at e
          cases e
          have := hg.le hb
          omega

end stable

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

/-- How the body of a request is delimited. -/
inductive BodyKind where
  /-- By its length, in bytes. -/
  | length (n : Nat)
  /-- By the chunked transfer coding. -/
  | chunked
deriving Repr, DecidableEq

/-- How the body of a request with these fields is delimited: by one `Content-Length`, or by the
one transfer coding `chunked`, and then without a `Content-Length`. -/
def Fields.bodyKind (fs : List Field) : Option BodyKind :=
  match Fields.values fs (ascii "transfer-encoding") with
  | [] => (Fields.bodyLength fs).map .length
  | [coding] =>
    if Bytes.toLower coding = ascii "chunked" ∧ Fields.values fs (ascii "content-length") = [] then
      some .chunked
    else none
  | _ => none

/-- A request with this version may have a body of this kind: only HTTP/1.1 has chunked bodies. -/
def BodyKind.ok (version : Bytes) : BodyKind → Bool
  | .length _ => true
  | .chunked => version = ascii "HTTP/1.1"

/-! ## Chunked bodies

The size of a chunk, its extensions, the trailer fields and the CRLFs are not data. A client can
make them as long as it likes, so the parser counts them: `left` is how many more there may be, and
a body that has more is refused. -/

/-- The first line of `bs`, without its CRLF, and what follows it. With the CRLF it has at most
`left` bytes. The answer is `more` if the line may still end within them. -/
def readLine (left : Nat) (bs : Bytes) : Parse Bytes :=
  match cutCrlf bs with
  | some (line, rest) => if line.length + 2 ≤ left then .done line rest else .bad .bodyTooLong
  | none => if left ≤ bs.length then .bad .bodyTooLong else .more

/-- The size that the first line of a chunk gives: hexadecimal digits. Chunk extensions may follow
them, and are ignored. -/
def readChunkSize (line : Bytes) : Option Nat :=
  if line.takeWhile Byte.isHex ≠ [] ∧ isChunkExt (line.dropWhile Byte.isHex) then
    some (hexadecimal (line.takeWhile Byte.isHex))
  else none

/-- `readTrailers` with a bound on the number of lines, to recur on. -/
def readTrailersFuel : Nat → Nat → Bytes → Bytes → Parse Bytes
  | 0, _, _, _ => .more
  | fuel + 1, left, body, bs =>
    match readLine left bs with
    | .more => .more
    | .bad why => .bad why
    | .done line rest =>
      if line = [] then .done body rest
      else if (readField line).isSome then
        readTrailersFuel fuel (left - (line.length + 2)) body rest
      else .bad .malformed

/-- The end of a chunked body after its last chunk: trailer fields, which are dropped, and an empty
line. `body` is the data of the chunks. -/
def readTrailers (left : Nat) (body bs : Bytes) : Parse Bytes :=
  readTrailersFuel (bs.length + 1) left body bs

/-- `readChunks` with a bound on the number of chunks, to recur on. A chunk has two bytes that are
not data after its data, and they are counted with its first line. -/
def readChunksFuel (maxBody : Nat) : Nat → Nat → Bytes → Bytes → Parse Bytes
  | 0, _, _, _ => .more
  | fuel + 1, left, body, bs =>
    match readLine left bs with
    | .more => .more
    | .bad why => .bad why
    | .done line rest =>
      match readChunkSize line with
      | none => .bad .malformed
      | some n =>
        if n = 0 then readTrailers (left - (line.length + 2)) body rest
        else if maxBody < body.length + n then .bad .bodyTooLong
        else if rest.length < n + 2 then .more
        else if (rest.drop n).take 2 = crlf then
          readChunksFuel maxBody fuel (left - (line.length + 4)) (body ++ rest.take n)
            (rest.drop (n + 2))
        else .bad .malformed

/-- The data of the chunks at the start of `bs`, after the data `body` of the chunks before them,
and what follows the chunked body. The data has at most `maxBody` bytes, and the chunked body has at
most `left` bytes that are not data. A chunk has more than one byte, so there are fewer chunks than
bytes. -/
def readChunks (maxBody left : Nat) (body bs : Bytes) : Parse Bytes :=
  readChunksFuel maxBody (bs.length + 1) left body bs

/-! ### More bytes never change what is read of a body -/

theorem cutCrlf_some {bs line rest : Bytes} (h : cutCrlf bs = some (line, rest)) :
    bs = line ++ crlf ++ rest := by
  induction bs generalizing line with
  | nil => cases h
  | cons b bs ih =>
    rw [cutCrlf] at h
    split at h
    · next hb =>
      cases h
      obtain ⟨rfl, hhead⟩ := hb
      cases bs with
      | nil => cases hhead
      | cons c bs => cases hhead; rfl
    · obtain ⟨⟨line', rest'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
      cases e
      rw [ih h']; rfl

theorem cutCrlf_append {bs line rest : Bytes} (x : Bytes) (h : cutCrlf bs = some (line, rest)) :
    cutCrlf (bs ++ x) = some (line, rest ++ x) := by
  induction bs generalizing line with
  | nil => cases h
  | cons b bs ih =>
    rw [cutCrlf] at h
    rw [List.cons_append, cutCrlf]
    split at h
    · next hb =>
      cases h
      cases bs with
      | nil => cases hb.2
      | cons c bs => rw [ite_eq_left (by simpa using hb)]; rfl
    · next hb =>
      obtain ⟨⟨line', rest'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
      cases e
      cases bs with
      | nil => cases h'
      | cons c bs => rw [ite_eq_right (by simpa using hb), ih h']; rfl

/-- If the CRLF is not there yet, it can only come after the bytes that are there, or end them. -/
theorem cutCrlf_late {bs x line rest : Bytes} (h : cutCrlf bs = none)
    (h' : cutCrlf (bs ++ x) = some (line, rest)) : bs.length < line.length + 2 := by
  induction bs generalizing line with
  | nil => simp
  | cons b bs ih =>
    rw [cutCrlf] at h
    rw [List.cons_append, cutCrlf] at h'
    split at h
    · cases h
    · next hb =>
      split at h'
      · next hb' =>
        cases h'
        cases bs with
        | nil => simp
        | cons c bs => exact absurd (by simpa using hb') hb
      · obtain ⟨⟨line', rest'⟩, h'', e⟩ := Option.map_eq_some_iff.1 h'
        cases e
        have := ih (Option.map_eq_none_iff.1 h) h''
        simp only [List.length_cons]; omega

theorem readLine_length {left : Nat} {bs line rest : Bytes}
    (h : readLine left bs = .done line rest) :
    bs.length = line.length + 2 + rest.length ∧ line.length + 2 ≤ left := by
  unfold readLine at h
  split at h
  · next hc =>
    split at h
    · next hlen =>
      cases h
      rw [cutCrlf_some hc]
      simp only [List.length_append, show crlf.length = 2 from rfl]
      exact ⟨trivial, hlen⟩
    · cases h
  · split at h <;> cases h

theorem readLine_done {left : Nat} {bs line rest : Bytes} (x : Bytes)
    (h : readLine left bs = .done line rest) :
    readLine left (bs ++ x) = .done line (rest ++ x) := by
  unfold readLine at h ⊢
  split at h
  · next hc =>
    split at h
    · next hlen => cases h; rw [cutCrlf_append x hc]; exact ite_eq_left hlen
    · cases h
  · split at h <;> cases h

theorem readLine_bad {left : Nat} {bs : Bytes} {why : Refusal} (x : Bytes)
    (h : readLine left bs = .bad why) : readLine left (bs ++ x) = .bad why := by
  unfold readLine at h ⊢
  split at h
  · next hc =>
    split at h
    · cases h
    · next hlen => cases h; rw [cutCrlf_append x hc]; exact ite_eq_right hlen
  · next hc =>
    split at h
    · next hlen =>
      cases h
      cases hc' : cutCrlf (bs ++ x) with
      | none => exact ite_eq_left (by simp; omega)
      | some y =>
        obtain ⟨line, rest⟩ := y
        have := cutCrlf_late hc hc'
        exact ite_eq_right (by omega)
    · cases h

theorem readTrailersFuel_done {fuel left : Nat} {body bs data rest : Bytes} (x : Bytes)
    (h : readTrailersFuel fuel left body bs = .done data rest) {fuel' : Nat} (hf : fuel ≤ fuel') :
    readTrailersFuel fuel' left body (bs ++ x) = .done data (rest ++ x) ∧
      rest.length ≤ bs.length := by
  induction fuel generalizing left bs fuel' with
  | zero => cases h
  | succ fuel ih =>
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    rw [readTrailersFuel] at h ⊢
    cases hl : readLine left bs with
    | more => rw [hl] at h; cases h
    | bad => rw [hl] at h; cases h
    | done line r =>
      have hlen := (readLine_length hl).1
      rw [hl] at h
      rw [readLine_done x hl]
      simp only at h ⊢
      split at h
      · next he => cases h; rw [ite_eq_left he]; exact ⟨rfl, by omega⟩
      · next he =>
        rw [ite_eq_right he]
        split at h
        · next hfield =>
          rw [ite_eq_left hfield]
          obtain ⟨h1, h2⟩ := ih h (fuel' := fuel') (by omega)
          exact ⟨h1, by omega⟩
        · cases h

theorem readTrailersFuel_bad {fuel left : Nat} {body bs : Bytes} {why : Refusal} (x : Bytes)
    (h : readTrailersFuel fuel left body bs = .bad why) {fuel' : Nat} (hf : fuel ≤ fuel') :
    readTrailersFuel fuel' left body (bs ++ x) = .bad why := by
  induction fuel generalizing left bs fuel' with
  | zero => cases h
  | succ fuel ih =>
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    rw [readTrailersFuel] at h ⊢
    cases hl : readLine left bs with
    | more => rw [hl] at h; cases h
    | bad why => rw [hl] at h; cases h; rw [readLine_bad x hl]
    | done line r =>
      rw [hl] at h
      rw [readLine_done x hl]
      simp only at h ⊢
      split at h
      · cases h
      · next he =>
        rw [ite_eq_right he]
        split at h
        · next hfield => rw [ite_eq_left hfield]; exact ih h (by omega)
        · next hfield => cases h; rw [ite_eq_right hfield]

theorem readChunksFuel_done {maxBody fuel left : Nat} {body bs data rest : Bytes} (x : Bytes)
    (h : readChunksFuel maxBody fuel left body bs = .done data rest)
    {fuel' : Nat} (hf : fuel ≤ fuel') :
    readChunksFuel maxBody fuel' left body (bs ++ x) = .done data (rest ++ x) ∧
      rest.length ≤ bs.length := by
  induction fuel generalizing left body bs fuel' with
  | zero => cases h
  | succ fuel ih =>
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    rw [readChunksFuel] at h ⊢
    cases hl : readLine left bs with
    | more => rw [hl] at h; cases h
    | bad => rw [hl] at h; cases h
    | done line r =>
    have hbs := (readLine_length hl).1
    rw [hl] at h
    rw [readLine_done x hl]
    simp only at h ⊢
    cases hs : readChunkSize line with
    | none => rw [hs] at h; cases h
    | some n =>
      rw [hs] at h
      simp only at h ⊢
      split at h
      · next hn =>
        rw [ite_eq_left hn]
        obtain ⟨h1, h2⟩ := readTrailersFuel_done x h
          (fuel' := (r ++ x).length + 1) (by simp only [List.length_append]; omega)
        exact ⟨h1, by omega⟩
      · next hn =>
        rw [ite_eq_right hn]
        split at h
        · cases h
        · next hmax =>
          rw [ite_eq_right hmax]
          split at h
          · cases h
          · next hlen =>
            have hlen : n + 2 ≤ r.length := Nat.le_of_not_lt hlen
            rw [ite_eq_right (by simp; omega)]
            split at h
            · next hc =>
              have e1 : (r ++ x).drop n = r.drop n ++ x :=
                List.drop_append_of_le_length (by omega)
              have e2 : (r.drop n ++ x).take 2 = (r.drop n).take 2 :=
                List.take_append_of_le_length (by simp; omega)
              have e3 : (r ++ x).take n = r.take n := List.take_append_of_le_length (by omega)
              have e4 : (r ++ x).drop (n + 2) = r.drop (n + 2) ++ x :=
                List.drop_append_of_le_length hlen
              rw [e1, e2, ite_eq_left hc, e3, e4]
              obtain ⟨h1, h2⟩ := ih h (fuel' := fuel') (by omega)
              refine ⟨h1, ?_⟩
              simp only [List.length_drop] at h2
              omega
            · cases h

theorem readChunksFuel_bad {maxBody fuel left : Nat} {body bs : Bytes} {why : Refusal} (x : Bytes)
    (h : readChunksFuel maxBody fuel left body bs = .bad why) {fuel' : Nat} (hf : fuel ≤ fuel') :
    readChunksFuel maxBody fuel' left body (bs ++ x) = .bad why := by
  induction fuel generalizing left body bs fuel' with
  | zero => cases h
  | succ fuel ih =>
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    rw [readChunksFuel] at h ⊢
    cases hl : readLine left bs with
    | more => rw [hl] at h; cases h
    | bad why => rw [hl] at h; cases h; rw [readLine_bad x hl]
    | done line r =>
    rw [hl] at h
    rw [readLine_done x hl]
    simp only at h ⊢
    cases hs : readChunkSize line with
    | none => rw [hs] at h; cases h; rfl
    | some n =>
      rw [hs] at h
      simp only at h ⊢
      split at h
      · next hn =>
        rw [ite_eq_left hn]
        exact readTrailersFuel_bad x h (by simp only [List.length_append]; omega)
      · next hn =>
        rw [ite_eq_right hn]
        split at h
        · next hmax => cases h; rw [ite_eq_left hmax]
        · next hmax =>
          rw [ite_eq_right hmax]
          split at h
          · cases h
          · next hlen =>
            have hlen : n + 2 ≤ r.length := Nat.le_of_not_lt hlen
            rw [ite_eq_right (by simp; omega)]
            have e1 : (r ++ x).drop n = r.drop n ++ x :=
              List.drop_append_of_le_length (by omega)
            have e2 : (r.drop n ++ x).take 2 = (r.drop n).take 2 :=
              List.take_append_of_le_length (by simp; omega)
            have e3 : (r ++ x).take n = r.take n := List.take_append_of_le_length (by omega)
            have e4 : (r ++ x).drop (n + 2) = r.drop (n + 2) ++ x :=
              List.drop_append_of_le_length hlen
            rw [e1, e2]
            split at h
            · next hc =>
              rw [ite_eq_left hc, e3, e4]
              exact ih h (by omega)
            · next hc => cases h; rw [ite_eq_right hc]

/-- The body of a request, delimited in one of the two ways. A declared length that exceeds the
limit is refused before the body arrives. -/
def readBody (limits : Limits) : BodyKind → Bytes → Parse Bytes
  | .length n, bs => if limits.body < n then .bad .bodyTooLong else readLength n bs
  | .chunked, bs => readChunks limits.body limits.overhead [] bs

theorem readBody_stable {limits : Limits} : StableBody (readBody limits) where
  le {kind bs body rest} h := by
    cases kind with
    | length n =>
      simp only [readBody] at h
      split at h
      · cases h
      · exact readLength_stable.le h
    | chunked => exact (readChunksFuel_done [] h (Nat.le_refl _)).2
  bad {kind bs why} x h := by
    cases kind with
    | length n =>
      simp only [readBody] at h ⊢
      split at h
      · next hlong => cases h; exact ite_eq_left hlong
      · next hshort => rw [ite_eq_right hshort]; exact readLength_stable.bad x h
    | chunked => exact readChunksFuel_bad x h (by simp)
  done {kind bs body rest} x h := by
    cases kind with
    | length n =>
      simp only [readBody] at h ⊢
      split at h
      · cases h
      · next hshort => rw [ite_eq_right hshort]; exact readLength_stable.done x h
    | chunked => exact (readChunksFuel_done x h (by simp)).1

/-- The start line and the fields of a head. -/
def readLines (head : Bytes) : Option (Bytes × List Field) :=
  match splitLines head with
  | some (start :: fields) => (fields.mapM readField).map (start, ·)
  | _ => none

/-! ## Requests -/

structure Request where
  method : Bytes
  /-- A path with or without a query, or `*`. It is never a URI: the host is in the field `host`. -/
  target : Bytes
  fields : List Field
  body : Bytes
  /-- The version that the client speaks: `HTTP/1.1` or `HTTP/1.0`. A request of HTTP/2 has
  `HTTP/2.0` (`Wandler/Http/H2/Message.lean`). -/
  proto : Bytes := ascii "HTTP/1.1"
deriving Repr, DecidableEq

/-- The connection is closed after the response: the client speaks HTTP/1.0, or asks for it. In
HTTP/1.0 a connection is kept only if both ends agree to with `Connection: keep-alive` (RFC 9112,
9.3), which Wandler does not do. -/
def Request.wantsClose (r : Request) : Bool :=
  r.proto = ascii "HTTP/1.0" ||
    (Fields.values r.fields (ascii "connection")).any (Bytes.toLower · = ascii "close")

/-- The client may wait for `continueResponse` before it sends the body: the request has the field
`Expect: 100-continue`, whose value may be in any case. "A server that receives a 100-continue
expectation in an HTTP/1.0 request MUST ignore that expectation" (RFC 9110, 10.1.1). -/
def Request.expectsContinue (r : Request) : Bool :=
  r.proto = ascii "HTTP/1.1" &&
    (Fields.values r.fields (ascii "expect")).any (Bytes.toLower · = ascii "100-continue")

/-- The parser's check of `Host`, for a request with the version `version`: one field at most, with
a valid value, and one at least unless the version is HTTP/1.0. -/
def hostOk (version : Bytes) (hosts : List Bytes) : Bool :=
  hosts.length ≤ 1 && isHostPort (hosts.headD []) &&
    (hosts.length = 0 → version = ascii "HTTP/1.0")

/-- `fields` with the one field `host` that has the value `authority`, in place of those that are
there. -/
def Fields.withHost (authority : Bytes) (fields : List Field) : List Field :=
  ⟨ascii "host", authority⟩ :: fields.filter fun field => Bytes.toLower field.name ≠ ascii "host"

/-- The target and the fields that a handler gets, for a request with the method `method` that was
sent with the target `target`, which `isTarget` accepts, and the fields `fields`. For a URI they are
its path and query, and its host in the field `host`. The answer is `none` for a URI that is not
served: one with another scheme than `http` and `https`, without a host, or with userinfo. -/
def resolveTarget (method target : Bytes) (fields : List Field) : Option (Bytes × List Field) :=
  if target.head? = some 47 ∨ target = ascii "*" then some (target, fields)
  else match cutUrl target with
    | none => none
    | some (authority, resource) =>
      if hasHost authority = false then none
      else
        let path :=
          if resource = [] ∧ method = ascii "OPTIONS" then ascii "*"
          else if resource.head? = some 47 then resource
          else 47 :: resource
        some (path, Fields.withHost authority fields)

/-- A request's head, as a request with no body, and how its body is delimited. -/
def readRequestHead (head : Bytes) : Option (Request × BodyKind) :=
  match readLines head with
  | none => none
  | some (start, fields) =>
    match Bytes.splitAt 32 start, Fields.bodyKind fields with
    | [method, target, version], some kind =>
      if method ≠ [] ∧ method.all Byte.isToken ∧
          method ≠ ascii "CONNECT" ∧
          isTarget method target ∧
          (version = ascii "HTTP/1.1" ∨ version = ascii "HTTP/1.0") ∧
          hostOk version (Fields.values fields (ascii "host")) ∧ kind.ok version then
        (resolveTarget method target fields).map fun (target, fields) =>
          (⟨method, target, fields, [], version⟩, kind)
      else none
    | _, _ => none

/-- The request at the start of `bs`, for a server with the limits `limits`. -/
def parseRequest (limits : Limits) (bs : Bytes) : Parse Request :=
  match parse (some limits.head) readRequestHead (readBody limits) bs with
  | .more => .more
  | .bad why => .bad why
  | .done (r, body) rest => .done { r with body } rest

/-- `bs` starts with the whole head of a request that a server with the limits `limits` reads, and
the client may wait for `continueResponse` before it sends the body. -/
def expectsContinue (limits : Limits) (bs : Bytes) : Bool :=
  match splitHead bs with
  | none => false
  | some (head, _) =>
    head.length + 4 ≤ limits.head &&
      match readRequestHead head with
      | none => false
      | some (r, _) => r.expectsContinue

/-! ## Responses -/

/-- The fields that the framework writes itself, in lower case: those that delimit messages or manage
the connection, and the date. -/
def reservedNames : List Bytes :=
  [ascii "content-length", ascii "transfer-encoding", ascii "connection", ascii "date"]

def Field.isReserved (f : Field) : Bool := reservedNames.contains (Bytes.toLower f.name)

/-- A response, without the fields that the framework writes itself (`reservedNames`). -/
structure Response where
  status : Nat
  /-- The header fields, in order. Of a response that a handler gave, they are those that it added. A
  client may get one more (`Response.onWire`). -/
  fields : List Field := []
  body : Bytes
deriving Repr, DecidableEq

/-- Fields that are read back as they were written. -/
def Field.WellFormed (f : Field) : Prop :=
  f.name ≠ [] ∧ f.name.all Byte.isToken ∧ f.value.all Byte.isFieldValue ∧
    Bytes.trim f.value = f.value

/-- Names of other fields about one connection (RFC 9110, 7.6.1), in lower case. The framework does
not write them. HTTP/2 forbids them in a response (RFC 9113, 8.2.2), as it does `connection` and
`transfer-encoding`. -/
def connectionNames : List Bytes :=
  [ascii "keep-alive", ascii "proxy-connection", ascii "te", ascii "upgrade"]

def Field.isOfConnection (f : Field) : Bool := connectionNames.contains (Bytes.toLower f.name)

/-- The fields a handler may add: well-formed, not the framework's own, and not about the connection,
so that a response is the same in every version of HTTP. -/
def Field.Addable (f : Field) : Prop :=
  f.WellFormed ∧ (f.isReserved || f.isOfConnection) = false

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

/-- What the framework says of a body whose type the handler has not said. -/
def defaultType : Field := ⟨ascii "content-type", ascii "text/plain; charset=utf-8"⟩

/-- The fields of `v` that a client gets: those that the handler added and, if it has not said the type
of the body, `defaultType`. "A sender that generates a message containing content SHOULD generate a
Content-Type header field in that message unless the intended media type of the enclosed
representation is unknown to the sender" (RFC 9110, 8.3). Without one, a browser guesses, and may take
text for a page with scripts.

A response with the status 204 or 304 has no content, so nothing is added to it. To a 304 nothing may
be: a cache takes its fields for the stored response (RFC 9111, 3.2), whose type may be another. -/
def Response.sentFields (v : Response) : List Field :=
  if v.noBody || Fields.values v.fields (ascii "content-type") ≠ [] then v.fields
  else v.fields ++ [defaultType]

/-- What a client gets of the response `v` to a request with the method `method`. Its fields are
`v.sentFields`. For `HEAD` it has no body: "The HEAD method is identical to GET except that the server
MUST NOT send content in the response" (RFC 9110, 9.3.2). -/
def Response.onWire (method : Bytes) (v : Response) : Response :=
  ⟨v.status, v.sentFields, if method = ascii "HEAD" then [] else v.body⟩

/-- Whether the head of a response says how long the body is. With `head`, it answers a `HEAD` request.
Then "a server MUST NOT send Content-Length in such a response unless its field value equals the
decimal number of octets that would have been sent in the content of a response if the same request
had used the GET method" (RFC 9110, 8.6). A handler that gives no body may have left it out because
it is not sent, so the head says nothing. -/
def Response.hasLength (v : Response) (head : Bool) : Bool :=
  !v.noBody && !(head && v.body.isEmpty)

/-- The bytes of a response that is sent at the time `now` (`httpDate`). `close` announces that the
server closes the connection. A response that has no body has no `Content-Length` either: "A server
MUST NOT send a Content-Length header field in any response with a status code of 1xx (Informational)
or 204 (No Content)" (RFC 9110, 8.6), and in a 304 it would have to be the length of the response to a
`GET`.

"An origin server with a clock (as defined in Section 5.6.7) MUST generate a Date header field in all
2xx (Successful), 3xx (Redirection), and 4xx (Client Error) responses, and MAY generate a Date header
field in 1xx (Informational) and 5xx (Server Error) responses. An origin server without a clock MUST
NOT generate a Date header field" (RFC 9110, 6.6.1). A clock that shows no time that a date can say
counts as none.

With `head`, the bytes answer a `HEAD` request: the body is not sent, and `Content-Length` is the
length that it has, if there is one (`Response.hasLength`). -/
def Response.render (now : Nat) (close : Bool) (v : Response) (head : Bool := false) : Bytes :=
  ascii "HTTP/1.1 " ++ Bytes.ofNat v.status ++ ascii " " ++
    (if v.hasLength head then ascii "\r\nContent-Length: " ++ Bytes.ofNat v.body.length else []) ++
    (if now < endOfDates then ascii "\r\nDate: " ++ httpDate now else []) ++
    v.sentFields.flatMap (crlf ++ ·.render) ++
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

/-- How a response is read depends on this much of the request that it answers: where the response
ends depends on the method (RFC 9112, 6.3), and only a client that speaks HTTP/1.1 reads chunks
(6.1). -/
structure Question where
  method : Bytes
  /-- The version that the client speaks: `HTTP/1.1` or `HTTP/1.0`. -/
  version : Bytes := ascii "HTTP/1.1"
deriving Repr, DecidableEq

/-- A response's head, as a response with no body, and how its body is delimited. It answers a
request with `question`. The body has a `Content-Length`, or it is chunked if the client reads that:
"A server MUST NOT send a response containing Transfer-Encoding unless the corresponding request
indicates HTTP/1.1 (or later minor revisions)" (RFC 9112, 6.1). A response to `HEAD`, or with the
status 204 or 304, has no body, whatever its `Content-Length` says, and is not read with a
`Transfer-Encoding`. Interim responses (1xx) and responses that end when the connection is closed
are not read. -/
def readResponseHead (question : Question) (head : Bytes) : Option (Response × BodyKind) :=
  match readLines head with
  | none => none
  | some (start, fields) =>
    match readStatusLine start with
    | none => none
    | some status =>
      let response : Response := ⟨status, fields.filter (!·.isReserved), []⟩
      let codings := Fields.values fields (ascii "transfer-encoding")
      if 100 ≤ status ∧ status ≤ 199 then none
      else if question.method = ascii "HEAD" ∨ status = 204 ∨ status = 304 then
        if codings = [] then some (response, .length 0) else none
      else match codings, Fields.values fields (ascii "content-length") with
        | [], [value] => (Bytes.toNat? value).map fun n => (response, .length n)
        | [coding], [] =>
          if Bytes.toLower coding = ascii "chunked" ∧ question.version = ascii "HTTP/1.1" then
            some (response, .chunked)
          else none
        | _, _ => none

/-- `readParts` with a bound on the number of chunks, to recur on. -/
def readPartsFuel : Nat → Bytes → Bytes → Bytes × Parse Unit
  | 0, before, _ => (before, .more)
  | fuel + 1, before, bs =>
    match cutCrlf bs with
    | none => (before, .more)
    | some (size, rest) =>
      if size = [] ∨ size.all Byte.isHex = false then (before, .bad .malformed)
      else
        let n := hexadecimal size
        let content := before ++ rest.take n
        if rest.length < n + 2 then (content, .more)
        else if (rest.drop n).take 2 ≠ crlf then (content, .bad .malformed)
        else if n = 0 then (content, .done () (rest.drop 2))
        else readPartsFuel fuel content (rest.drop (n + 2))

/-- The chunked body at the start of `bs`, which a server has sent: its content that has arrived,
also that of a chunk that is not whole yet, and then whether the body is whole. Chunk extensions and
trailer fields are not read, as Wandler sends none. There are no limits: those of `readChunks` are
about what a client may send. A chunk has more than one byte, so there are fewer chunks than
bytes. -/
def readParts (bs : Bytes) : Bytes × Parse Unit :=
  readPartsFuel (bs.length + 1) [] bs

/-- The body of a response. -/
def readResponseBody : BodyKind → Bytes → Parse Bytes
  | .length n, bs => readLength n bs
  | .chunked, bs =>
    match readParts bs with
    | (_, .more) => .more
    | (_, .bad why) => .bad why
    | (content, .done () rest) => .done content rest

/-- What was read before stays. -/
theorem readPartsFuel_before (fuel : Nat) (before bs : Bytes) :
    before <+: (readPartsFuel fuel before bs).1 := by
  induction fuel generalizing before bs with
  | zero => exact List.prefix_refl _
  | succ fuel ih =>
    rw [readPartsFuel]
    split
    · exact List.prefix_refl _
    · next size rest _ =>
      dsimp only
      repeat' split
      · exact List.prefix_refl _
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
      · exact (List.prefix_append _ _).trans (ih _ _)

/-- More bytes only add content, and change nothing once the body is whole or wrong. -/
theorem readPartsFuel_append {fuel fuel' : Nat} (hf : fuel ≤ fuel') (before bs x : Bytes) :
    (readPartsFuel fuel before bs).1 <+: (readPartsFuel fuel' before (bs ++ x)).1 ∧
      (∀ why, (readPartsFuel fuel before bs).2 = .bad why →
        (readPartsFuel fuel' before (bs ++ x)).2 = .bad why) ∧
      ∀ rest, (readPartsFuel fuel before bs).2 = .done () rest →
        readPartsFuel fuel' before (bs ++ x) =
          ((readPartsFuel fuel before bs).1, .done () (rest ++ x)) := by
  induction fuel generalizing fuel' before bs with
  | zero => exact ⟨readPartsFuel_before _ _ _, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩
  | succ fuel ih =>
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    cases hc : cutCrlf bs with
    | none =>
      have h : readPartsFuel (fuel + 1) before bs = (before, .more) := by rw [readPartsFuel, hc]
      rw [h]
      exact ⟨readPartsFuel_before _ _ _, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩
    | some cut =>
      obtain ⟨size, rest⟩ := cut
      rw [readPartsFuel, readPartsFuel, hc, cutCrlf_append x hc]
      dsimp only
      by_cases hsize : size = [] ∨ size.all Byte.isHex = false
      · rw [ite_eq_left hsize, ite_eq_left hsize]
        exact ⟨List.prefix_refl _, fun _ h => h, by rintro _ ⟨⟩⟩
      rw [ite_eq_right hsize, ite_eq_right hsize]
      by_cases short : rest.length < hexadecimal size + 2
      · rw [ite_eq_left short]
        refine ⟨?_, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩
        have here : before ++ rest.take (hexadecimal size) <+:
            before ++ (rest ++ x).take (hexadecimal size) := by
          rw [List.take_append, ← List.append_assoc]; exact List.prefix_append _ _
        repeat' split
        all_goals first
          | exact here
          | exact here.trans (readPartsFuel_before _ _ _)
      have h1 : (rest ++ x).take (hexadecimal size) = rest.take (hexadecimal size) :=
        List.take_append_of_le_length (by omega)
      have h2 : ((rest ++ x).drop (hexadecimal size)).take 2 =
          (rest.drop (hexadecimal size)).take 2 := by
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      have h3 : (rest ++ x).drop (hexadecimal size + 2) =
          rest.drop (hexadecimal size + 2) ++ x := List.drop_append_of_le_length (by omega)
      have long : ¬ (rest ++ x).length < hexadecimal size + 2 := by
        rw [List.length_append]; omega
      rw [ite_eq_right short, ite_eq_right long, h1, h2, h3]
      by_cases ends : (rest.drop (hexadecimal size)).take 2 ≠ crlf
      · rw [ite_eq_left ends, ite_eq_left ends]
        exact ⟨List.prefix_refl _, fun _ h => h, by rintro _ ⟨⟩⟩
      rw [ite_eq_right ends, ite_eq_right ends]
      by_cases last : hexadecimal size = 0
      · rw [ite_eq_left last, ite_eq_left last]
        refine ⟨List.prefix_refl _, by rintro _ ⟨⟩, ?_⟩
        rintro _ ⟨⟩
        rw [List.drop_append_of_le_length (by omega)]
      · rw [ite_eq_right last, ite_eq_right last]
        exact ih (by omega) _ _

theorem readPartsFuel_rest {fuel : Nat} {before bs content rest : Bytes}
    (h : readPartsFuel fuel before bs = (content, .done () rest)) : rest.length ≤ bs.length := by
  induction fuel generalizing before bs with
  | zero => cases h
  | succ fuel ih =>
    rw [readPartsFuel] at h
    cases hc : cutCrlf bs with
    | none => rw [hc] at h; cases h
    | some cut =>
      obtain ⟨size, after⟩ := cut
      rw [hc] at h
      have hlen := congrArg List.length (cutCrlf_some hc)
      simp only [List.length_append] at hlen
      dsimp only at h
      repeat' split at h
      · cases h
      · cases h
      · cases h
      · cases h; rw [List.length_drop]; omega
      · have := ih h; rw [List.length_drop] at this; omega

theorem readParts_append (bs x : Bytes) :
    (readParts bs).1 <+: (readParts (bs ++ x)).1 ∧
      (∀ why, (readParts bs).2 = .bad why → (readParts (bs ++ x)).2 = .bad why) ∧
      ∀ rest, (readParts bs).2 = .done () rest →
        readParts (bs ++ x) = ((readParts bs).1, .done () (rest ++ x)) :=
  readPartsFuel_append (by simp) [] bs x

theorem readResponseBody_stable : StableBody readResponseBody where
  le {kind bs body rest} h := by
    cases kind with
    | length n => exact readLength_stable.le h
    | chunked =>
      rw [readResponseBody] at h
      split at h
      · cases h
      · cases h
      · next content after hp => cases h; exact readPartsFuel_rest hp
  bad {kind bs why} x h := by
    cases kind with
    | length n => exact readLength_stable.bad x h
    | chunked =>
      rw [readResponseBody] at h ⊢
      split at h
      · cases h
      · next hp =>
        cases h
        have := (readParts_append bs x).2.1 why (by rw [hp])
        generalize readParts (bs ++ x) = read at this ⊢
        obtain ⟨content, state⟩ := read
        cases this
        rfl
      · cases h
  done {kind bs body rest} x h := by
    cases kind with
    | length n => exact readLength_stable.done x h
    | chunked =>
      rw [readResponseBody] at h ⊢
      split at h
      · cases h
      · cases h
      · next hp =>
        cases h
        have := (readParts_append bs x).2.2 rest (by rw [hp])
        rw [this, hp]

/-- The response at the start of `bs`, in answer to a request with `question`. Clients differ in how
long a head they accept, so none is too long here. -/
def parseResponse (question : Question) (bs : Bytes) : Parse Response :=
  match parse none (readResponseHead question) readResponseBody bs with
  | .more => .more
  | .bad why => .bad why
  | .done (v, body) rest => .done { v with body } rest

/-- The response that asks a client for the body of its request (RFC 9110, 15.2.1). It is an interim
response: the answer to the request comes after it. -/
def continueResponse : Bytes := ascii "HTTP/1.1 100 Continue\r\n\r\n"

/-- What the framework answers to what it refuses: 400 (Bad Request), 431 (Request Header Fields Too
Large; RFC 6585, 5) or 413 (Content Too Large). It closes the connection after this answer. -/
def Response.refusal : Refusal → Response
  | .malformed => ⟨400, [defaultType], ascii "Bad Request\n"⟩
  | .headTooLong => ⟨431, [defaultType], ascii "Request Header Fields Too Large\n"⟩
  | .bodyTooLong => ⟨413, [defaultType], ascii "Content Too Large\n"⟩

end Wandler
