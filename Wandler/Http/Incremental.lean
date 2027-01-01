/-
How a request can be read while its bytes arrive, without reading them again.

`parseRequest` reads all bytes of a request at once. Here it is taken apart: what is known when a
part of the head has been searched for its end (`Searched`), when the head has been read
(`HeadRead`), when a part of a line of a chunked body has been searched for its end
(`LineSearched`), and when a part of a chunked body has been read (`ChunksRead`). All of them stay
true when more bytes arrive.
-/
module

public import Wandler.Http.Cut

@[expose] public section

namespace Wandler

/-! ## The end of the head -/

/-- An empty line starts at `i`. -/
def EmptyLineAt (bs : Bytes) (i : Nat) : Prop := (bs.drop i).take 4 = crlf2

theorem EmptyLineAt.lt {bs : Bytes} {i : Nat} (h : EmptyLineAt bs i) : i + 4 ≤ bs.length := by
  have := congrArg List.length h
  simp [crlf2] at this
  omega

/-- `splitHead` splits at the first empty line. -/
theorem splitHead_iff {bs head rest : Bytes} :
    splitHead bs = some (head, rest) ↔
      bs = head ++ (crlf2 ++ rest) ∧ ∀ i < head.length, ¬ EmptyLineAt bs i := by
  unfold EmptyLineAt
  induction bs generalizing head with
  | nil =>
    simp only [splitHead, reduceCtorEq, false_iff, not_and]
    intro h; simp [crlf2] at h
  | cons b bs ih =>
    rw [splitHead]
    split
    · next h =>
      constructor
      · rintro ⟨⟩
        refine ⟨?_, by simp⟩
        rw [List.nil_append, ← h, List.take_append_drop]
      · rintro ⟨e, hn⟩
        cases head with
        | cons c head => exact absurd h (by simpa using hn 0 (by simp))
        | nil => rw [e]; simp [crlf2]
    · next h =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨head, rest, e, rfl, rfl⟩
        obtain ⟨rfl, hn⟩ := ih.1 e
        refine ⟨rfl, fun i hi => ?_⟩
        cases i with
        | zero => simpa using h
        | succ i => simpa using hn i (by simpa using hi)
      · rintro ⟨e, hn⟩
        cases head with
        | nil => exact absurd (by rw [e]; simp [crlf2]) h
        | cons c head =>
          rw [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨head, rest, ih.2 ⟨rfl, fun i hi => by simpa using hn (i + 1) (by simpa using hi)⟩,
            rfl, rfl⟩

theorem splitHead_none {bs : Bytes} : splitHead bs = none ↔ ∀ i, ¬ EmptyLineAt bs i := by
  unfold EmptyLineAt
  induction bs with
  | nil => simp [splitHead, crlf2]
  | cons b bs ih =>
    rw [splitHead]
    split
    · next h => simpa using ⟨0, by simpa using h⟩
    · next h =>
      rw [Option.map_eq_none_iff, ih]
      constructor
      · intro hn i
        cases i with
        | zero => simpa using h
        | succ i => simpa using hn i
      · intro hn i; simpa using hn (i + 1)

/-- No empty line starts in the first `n` bytes of `bs`, whatever arrives after `bs`. -/
def Searched (bs : Bytes) (n : Nat) : Prop :=
  (n = 0 ∨ n + 3 ≤ bs.length) ∧ ∀ i < n, ¬ EmptyLineAt bs i

theorem searched_zero (bs : Bytes) : Searched bs 0 := ⟨.inl rfl, by simp⟩

theorem Searched.append {bs : Bytes} {n : Nat} (h : Searched bs n) (d : Bytes) :
    Searched (bs ++ d) n := by
  refine ⟨h.1.imp id fun h => by simp; omega, fun i hi => ?_⟩
  have : i + 4 ≤ bs.length := by have := h.1; omega
  unfold EmptyLineAt
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  exact h.2 i hi

/-- After a search without success, only the last three bytes are searched again. -/
theorem searched_all {bs : Bytes} (h : splitHead bs = none) : Searched bs (bs.length - 3) :=
  ⟨by omega, fun i _ => splitHead_none.1 h i⟩

/-! ## The body -/

/-- The request `r` with the body that was read. -/
def Parse.asBodyOf (r : Request) : Parse Bytes → Parse Request
  | .more => .more
  | .bad why => .bad why
  | .done body rest => .done { r with body := body } rest

/-- `bs` starts with a head, which says that the request is `r`, and how its body is delimited.
`rest` follows the head. -/
def HeadRead (limits : Limits) (bs : Bytes) (r : Request) (kind : BodyKind) (rest : Bytes) : Prop :=
  ∃ head : Bytes, splitHead bs = some (head, rest) ∧ head.length + 4 ≤ limits.head ∧
    readRequestHead head = some (r, kind)

namespace HeadRead
variable {limits : Limits} {bs rest : Bytes} {r : Request} {kind : BodyKind}

theorem append (h : HeadRead limits bs r kind rest) (d : Bytes) :
    HeadRead limits (bs ++ d) r kind (rest ++ d) := by
  obtain ⟨head, hsplit, hlong, hread⟩ := h
  exact ⟨head, splitHead_append d hsplit, hlong, hread⟩

/-- The head does not have to be read again. -/
theorem parse (h : HeadRead limits bs r kind rest) :
    parseRequest limits bs = (readBody limits kind rest).asBodyOf r := by
  obtain ⟨head, hsplit, hlong, hread⟩ := h
  simp only [parseRequest, Wandler.parse, hsplit, hread, Option.any_some, decide_eq_true_eq]
  rw [ite_eq_right (by omega)]
  cases readBody limits kind rest <;> rfl

theorem parse_length {n : Nat} (h : HeadRead limits bs r (.length n) rest)
    (hn : n ≤ limits.body) :
    parseRequest limits bs =
      if n ≤ rest.length then .done { r with body := rest.take n } (rest.drop n) else .more := by
  rw [h.parse, readBody, ite_eq_right (Nat.not_lt.2 hn), readLength]
  split <;> rfl

/-- The head says whether the client may wait before it sends the body. -/
theorem expects (h : HeadRead limits bs r kind rest) :
    expectsContinue limits bs = r.expectsContinue := by
  obtain ⟨head, hsplit, hlong, hread⟩ := h
  simp [expectsContinue, hsplit, hread, hlong]

theorem ne_nil (h : HeadRead limits bs r kind rest) : bs ≠ [] := by
  rintro rfl
  obtain ⟨head, hsplit, -⟩ := h
  cases hsplit

end HeadRead

/-! ## The end of a line of a chunked body -/

/-- No CRLF starts in the first `n` bytes of `bs`, whatever arrives after `bs`. -/
def LineSearched (bs : Bytes) (n : Nat) : Prop :=
  ∀ x line rest : Bytes, cutCrlf (bs ++ x) = some (line, rest) → n ≤ line.length

theorem lineSearched_zero (bs : Bytes) : LineSearched bs 0 := fun _ _ _ _ => Nat.zero_le _

theorem LineSearched.append {bs : Bytes} {n : Nat} (h : LineSearched bs n) (d : Bytes) :
    LineSearched (bs ++ d) n :=
  fun x line rest cut => h (d ++ x) line rest (by rwa [← List.append_assoc])

/-- After a search without success, only the last byte is searched again. -/
theorem lineSearched_all {bs : Bytes} (h : cutCrlf bs = none) : LineSearched bs (bs.length - 1) :=
  fun _ _ _ cut => by have := cutCrlf_late h cut; omega

/-- The first CRLF is not after another one. -/
theorem cutCrlf_le (before after : Bytes) :
    ∃ line rest, cutCrlf (before ++ (crlf ++ after)) = some (line, rest) ∧
      line.length ≤ before.length := by
  induction before with
  | nil => exact ⟨[], after, by simp [cutCrlf, crlf], Nat.le_refl _⟩
  | cons b before ih =>
    obtain ⟨line, rest, cut, short⟩ := ih
    rw [List.cons_append, cutCrlf]
    split
    · exact ⟨[], _, rfl, Nat.zero_le _⟩
    · exact ⟨b :: line, rest, by rw [cut]; rfl, Nat.succ_le_succ short⟩

theorem LineSearched.le {bs : Bytes} {n : Nat} (h : LineSearched bs n) : n ≤ bs.length := by
  obtain ⟨line, rest, cut, short⟩ := cutCrlf_le bs []
  exact Nat.le_trans (h _ _ _ cut) short

/-- The search has found a CRLF: it is the first one. -/
theorem LineSearched.found {before after : Bytes}
    (h : LineSearched (before ++ (crlf ++ after)) before.length) :
    cutCrlf (before ++ (crlf ++ after)) = some (before, after) := by
  obtain ⟨line, rest, cut, short⟩ := cutCrlf_le before after
  have long := h [] line rest (by rwa [List.append_nil])
  have same := cutCrlf_some cut
  rw [List.append_assoc] at same
  obtain ⟨rfl, same⟩ := List.append_inj same (Nat.le_antisymm long short)
  rw [cut, List.append_cancel_left (List.append_cancel_left same)]

/-- The search goes on by one byte. -/
theorem LineSearched.step {before after : Bytes} {b c : Byte}
    (h : LineSearched (before ++ b :: c :: after) before.length) (hbc : ¬ [b, c] = crlf) :
    LineSearched (before ++ b :: c :: after) (before.length + 1) := by
  intro x line rest cut
  refine Nat.lt_of_le_of_ne (h x line rest cut) fun same => hbc ?_
  have whole := cutCrlf_some cut
  rw [List.append_assoc, List.append_assoc] at whole
  have := (List.append_inj whole same).2
  simp only [crlf, List.cons_append, List.nil_append, List.cons.injEq] at this
  rw [this.1, this.2.1]; rfl

/-- The search has come to the end. -/
theorem LineSearched.none {bs : Bytes} {n : Nat} (h : LineSearched bs n) (hn : bs.length < n + 2) :
    cutCrlf bs = none := by
  cases cut : cutCrlf bs with
  | none => rfl
  | some found =>
    obtain ⟨line, rest⟩ := found
    have long := h [] line rest (by rwa [List.append_nil])
    have whole := congrArg List.length (cutCrlf_some cut)
    simp only [List.length_append, show crlf.length = 2 from rfl] at whole
    omega

/-! ## A chunked body, part by part -/

theorem readTrailersFuel_eq {fuel fuel' left : Nat} {body bs : Bytes} (h : bs.length < fuel)
    (h' : bs.length < fuel') :
    readTrailersFuel fuel left body bs = readTrailersFuel fuel' left body bs := by
  induction fuel generalizing fuel' left bs with
  | zero => omega
  | succ fuel ih =>
    rw [readTrailersFuel_step h, readTrailersFuel_step h']
    cases hl : readLine left bs with
    | more => rfl
    | bad _ => rfl
    | done line rest =>
      have := (readLine_length hl).1
      dsimp only
      rw [Nat.add_sub_cancel, ih (by omega) (fuel' := fuel' - 1) (by omega)]

/-- `readTrailers` reads one line, and then the others. -/
theorem readTrailers_eq (left : Nat) (body bs : Bytes) :
    readTrailers left body bs = match readLine left bs with
      | .more => .more
      | .bad why => .bad why
      | .done line rest =>
        if line = [] then .done body rest
        else if (readField line).isSome then readTrailers (left - (line.length + 2)) body rest
        else .bad .malformed := by
  rw [readTrailers, readTrailersFuel_step (Nat.lt_succ_self _)]
  cases hl : readLine left bs with
  | more => rfl
  | bad _ => rfl
  | done line rest =>
    have := (readLine_length hl).1
    dsimp only
    rw [readTrailers, readTrailersFuel_eq (fuel' := rest.length + 1) (by omega) (by omega)]

theorem readChunksFuel_eq {maxBody fuel fuel' left : Nat} {body bs : Bytes} (h : bs.length < fuel)
    (h' : bs.length < fuel') :
    readChunksFuel maxBody fuel left body bs = readChunksFuel maxBody fuel' left body bs := by
  induction fuel generalizing fuel' left body bs with
  | zero => omega
  | succ fuel ih =>
    rw [readChunksFuel_step h, readChunksFuel_step h']
    cases hl : readLine left bs with
    | more => rfl
    | bad _ => rfl
    | done line rest =>
      have := (readLine_length hl).1
      dsimp only
      cases readChunkSize line with
      | none => rfl
      | some n =>
        dsimp only
        rw [Nat.add_sub_cancel, ih (by rw [List.length_drop]; omega)
          (fuel' := fuel' - 1) (by rw [List.length_drop]; omega)]

/-- What `readChunks` does after the first line of a chunk of `size` bytes: it reads the data of the
chunk, and then the other chunks. -/
def readData (maxBody size left : Nat) (body bs : Bytes) : Parse Bytes :=
  if bs.length < size + 2 then .more
  else if (bs.drop size).take 2 = crlf then
    readChunks maxBody (left - 2) (body ++ bs.take size) (bs.drop (size + 2))
  else .bad .malformed

/-- `readChunks` reads one line, and then what follows it. -/
theorem readChunks_eq (maxBody left : Nat) (body bs : Bytes) :
    readChunks maxBody left body bs = match readLine left bs with
      | .more => .more
      | .bad why => .bad why
      | .done line rest =>
        match readChunkSize line with
        | none => .bad .malformed
        | some size =>
          if size = 0 then readTrailers (left - (line.length + 2)) body rest
          else if maxBody < body.length + size then .bad .bodyTooLong
          else readData maxBody size (left - (line.length + 2)) body rest := by
  rw [readChunks, readChunksFuel_step (Nat.lt_succ_self _)]
  cases hl : readLine left bs with
  | more => rfl
  | bad _ => rfl
  | done line rest =>
    have := (readLine_length hl).1
    dsimp only
    cases readChunkSize line with
    | none => rfl
    | some size =>
      dsimp only
      rw [readData, readChunks, Nat.sub_sub, readChunksFuel_eq
        (fuel' := (rest.drop (size + 2)).length + 1) (by rw [List.length_drop]; omega) (by omega)]

/-- How far a chunked body has been read. -/
structure ChunkState where
  /-- The last chunk has been read. What follows is the trailer fields and the empty line. -/
  ended : Bool
  /-- If not 0: the first line of a chunk with so many bytes of data has been read. What follows is
  its data. -/
  size : Nat
  /-- How many more bytes that are not data the body may have. -/
  left : Nat
  /-- The data of the chunks that have been read. -/
  data : Bytes

namespace ChunkState

/-- Nothing has been read. -/
def start (limits : Limits) : ChunkState := ⟨false, 0, limits.overhead, []⟩

/-- The rest of the body. The data of all chunks together has at most `maxBody` bytes. -/
def read (maxBody : Nat) (c : ChunkState) (bs : Bytes) : Parse Bytes :=
  if c.ended then readTrailers c.left c.data bs
  else if c.size = 0 then readChunks maxBody c.left c.data bs
  else readData maxBody c.size c.left c.data bs

/-- After a line of `n` bytes, not counting its CRLF. -/
def afterLine (c : ChunkState) (n : Nat) : ChunkState := { c with left := c.left - (n + 2) }

/-- `bs` has one more part of the body, and `rest` follows it: whatever arrives, the body is read
from the state `c` at `bs` as from the state `next` at `rest`. -/
def Step (maxBody : Nat) (c : ChunkState) (bs : Bytes) (next : ChunkState) (rest : Bytes) : Prop :=
  ∀ x : Bytes, c.read maxBody (bs ++ x) = next.read maxBody (rest ++ x)

/-- The first line of a chunk. -/
theorem step_size {maxBody left size : Nat} {data bs line rest : Bytes}
    (hline : readLine left bs = .done line rest) (hsize : readChunkSize line = some size)
    (hmax : data.length + size ≤ maxBody) :
    Step maxBody ⟨false, 0, left, data⟩ bs
      ⟨decide (size = 0), size, left - (line.length + 2), data⟩ rest := by
  intro x
  simp only [read, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  rw [readChunks_eq, readLine_done x hline]
  simp only [hsize]
  split
  · rfl
  · exact ite_eq_right (by omega)

/-- The data of a chunk. -/
theorem step_data {maxBody left : Nat} {data chunk after : Bytes} (hchunk : chunk.length ≠ 0) :
    Step maxBody ⟨false, chunk.length, left, data⟩ (chunk ++ (crlf ++ after))
      ⟨false, 0, left - 2, data ++ chunk⟩ after := by
  intro x
  simp only [read, Bool.false_eq_true, ↓reduceIte, hchunk]
  rw [readData, ite_eq_right (by simp [crlf])]
  simp [crlf, ← List.drop_drop]

/-- A trailer field. -/
theorem step_trailer {maxBody : Nat} {c : ChunkState} {bs line rest : Bytes}
    (hended : c.ended = true)
    (hline : readLine c.left bs = .done line rest) (hne : line ≠ [])
    (hfield : (readField line).isSome) :
    Step maxBody c bs (c.afterLine line.length) rest := by
  intro x
  simp only [read, afterLine, hended, ↓reduceIte]
  rw [readTrailers_eq, readLine_done x hline]
  simp only [hne, hfield, ↓reduceIte]

end ChunkState

/-- `bs` starts with the head of the request `r`, and then with a part of a chunked body. It has
been read up to the state `c`. `rest` follows, and is read from there, whatever arrives after
`bs`. -/
def ChunksRead (limits : Limits) (bs : Bytes) (r : Request) (c : ChunkState) (rest : Bytes) :
    Prop :=
  (∃ afterHead, HeadRead limits bs r .chunked afterHead) ∧
    ∀ x : Bytes, parseRequest limits (bs ++ x) = (c.read limits.body (rest ++ x)).asBodyOf r

theorem HeadRead.chunksRead {limits : Limits} {bs rest : Bytes} {r : Request}
    (h : HeadRead limits bs r .chunked rest) : ChunksRead limits bs r (.start limits) rest :=
  ⟨⟨rest, h⟩, fun x => (h.append x).parse⟩

namespace ChunksRead
variable {limits : Limits} {bs rest : Bytes} {r : Request} {c : ChunkState}

theorem append (h : ChunksRead limits bs r c rest) (d : Bytes) :
    ChunksRead limits (bs ++ d) r c (rest ++ d) :=
  ⟨h.1.imp' (· ++ d) fun _ h => h.append d,
    fun x => by rw [List.append_assoc, List.append_assoc, h.2]⟩

/-- What has been read does not have to be read again. -/
theorem parse (h : ChunksRead limits bs r c rest) :
    parseRequest limits bs = (c.read limits.body rest).asBodyOf r := by
  simpa using h.2 []

/-- One more part has been read. -/
theorem next (h : ChunksRead limits bs r c rest) {c' : ChunkState} {rest' : Bytes}
    (step : c.Step limits.body rest c' rest') : ChunksRead limits bs r c' rest' :=
  ⟨h.1, fun x => by rw [h.2, step]⟩

end ChunksRead

/-- `parseRequest` before the head is complete. -/
theorem parseRequest_none {limits : Limits} {bs : Bytes} (h : splitHead bs = none) :
    parseRequest limits bs = if limits.head < bs.length then .bad .headTooLong else .more := by
  simp only [parseRequest, parse, h, Option.any_some, decide_eq_true_eq]
  by_cases hlong : limits.head < bs.length <;> simp only [hlong, ↓reduceIte]

/-- `parseRequest` when the head says that the body is longer than the limit. -/
theorem HeadRead.parse_tooLong {limits : Limits} {bs rest : Bytes} {r : Request} {n : Nat}
    (h : HeadRead limits bs r (.length n) rest) (hn : limits.body < n) :
    parseRequest limits bs = .bad .bodyTooLong := by
  rw [h.parse, readBody, ite_eq_left hn]; rfl

/-- `parseRequest` when the head is complete, but too long. -/
theorem parseRequest_headTooLong {limits : Limits} {bs head rest : Bytes}
    (h : splitHead bs = some (head, rest)) (long : limits.head < head.length + 4) :
    parseRequest limits bs = .bad .headTooLong := by
  simp only [parseRequest, parse, h, Option.any_some, decide_eq_true_eq]
  rw [ite_eq_left long]

/-- `parseRequest` when the head is complete, but is not the head of a request. -/
theorem parseRequest_badHead {limits : Limits} {bs head rest : Bytes}
    (h : splitHead bs = some (head, rest)) (short : ¬ limits.head < head.length + 4)
    (bad : readRequestHead head = none) : parseRequest limits bs = .bad .malformed := by
  simp only [parseRequest, parse, h, Option.any_some, decide_eq_true_eq]
  rw [ite_eq_right short, bad]

end Wandler
