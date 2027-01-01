/-
How a request can be read while its bytes arrive, without reading them again.

`parseRequest` reads all bytes of a request at once. Here it is taken apart: what is known when a
part of the head has been searched for its end (`Searched`), when the head has been read
(`HeadRead`), and when chunks of a chunked body have been read (`ChunksRead`). All three stay true
when more bytes arrive.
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
  | .bad => .bad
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

theorem ne_nil (h : HeadRead limits bs r kind rest) : bs ≠ [] := by
  rintro rfl
  obtain ⟨head, hsplit, -⟩ := h
  cases hsplit

end HeadRead

/-! ## The chunks of a body -/

theorem readChunksFuel_eq {fuel fuel' : Nat} {body bs : Bytes} (h : bs.length ≤ fuel)
    (h' : bs.length ≤ fuel') : readChunksFuel fuel body bs = readChunksFuel fuel' body bs := by
  induction fuel generalizing fuel' body bs with
  | zero =>
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    rw [readChunksFuel_step h, readChunksFuel_step h']; rfl
  | succ fuel ih =>
    rw [readChunksFuel_step h, readChunksFuel_step h']
    cases hs : readChunkSize bs with
    | more => rfl
    | bad => rfl
    | done n rest =>
      have := readChunkSize_lt hs
      dsimp only
      rw [Nat.add_sub_cancel, ih (by rw [List.length_drop]; omega)
        (fuel' := fuel' - 1) (by rw [List.length_drop]; omega)]

/-- `readChunks` reads one chunk, and then the others. -/
theorem readChunks_eq (body bs : Bytes) :
    readChunks body bs = match readChunkSize bs with
      | .more => .more
      | .bad => .bad
      | .done n rest =>
        if n = 0 then readEnd body rest
        else if maxBody < body.length + n then .bad
        else if rest.length < n + 2 then .more
        else if (rest.drop n).take 2 = crlf then
          readChunks (body ++ rest.take n) (rest.drop (n + 2))
        else .bad := by
  rw [readChunks, readChunksFuel_step (Nat.le_refl _)]
  cases hs : readChunkSize bs with
  | more => rfl
  | bad => rfl
  | done n rest =>
    have := readChunkSize_lt hs
    dsimp only
    rw [readChunks, readChunksFuel_eq (fuel' := (rest.drop (n + 2)).length)
      (by rw [List.length_drop]; omega) (Nat.le_refl _)]

/-- `bs` starts with the head of the request `r`, and then with chunks that have the data `data`.
`rest` follows them, and is read as the rest of the body, whatever arrives after `bs`. -/
def ChunksRead (limits : Limits) (bs : Bytes) (r : Request) (data rest : Bytes) : Prop :=
  bs ≠ [] ∧ data.length ≤ maxBody ∧
    ∀ x : Bytes, parseRequest limits (bs ++ x) = (readChunks data (rest ++ x)).asBodyOf r

theorem HeadRead.chunksRead {limits : Limits} {bs rest : Bytes} {r : Request}
    (h : HeadRead limits bs r .chunked rest) : ChunksRead limits bs r [] rest :=
  ⟨h.ne_nil, Nat.zero_le _, fun x => (h.append x).parse⟩

namespace ChunksRead
variable {limits : Limits} {bs data rest : Bytes} {r : Request}

theorem append (h : ChunksRead limits bs r data rest) (d : Bytes) :
    ChunksRead limits (bs ++ d) r data (rest ++ d) :=
  ⟨by simp [h.1], h.2.1, fun x => by rw [List.append_assoc, List.append_assoc, h.2.2]⟩

/-- The chunks do not have to be read again. -/
theorem parse (h : ChunksRead limits bs r data rest) :
    parseRequest limits bs = (readChunks data rest).asBodyOf r := by
  simpa using h.2.2 []

/-- One more chunk has been read. -/
theorem next (h : ChunksRead limits bs r data rest) {chunk after : Bytes}
    (hsize : readChunkSize rest = .done chunk.length (chunk ++ (crlf ++ after)))
    (hpos : chunk.length ≠ 0) (hmax : data.length + chunk.length ≤ maxBody) :
    ChunksRead limits bs r (data ++ chunk) after := by
  refine ⟨h.1, by rwa [List.length_append], fun x => ?_⟩
  rw [h.2.2, readChunks_eq, readChunkSize_done x hsize]
  dsimp only
  rw [ite_eq_right hpos, ite_eq_right (by omega), ite_eq_right (by simp [crlf])]
  simp [crlf, ← List.drop_drop]

end ChunksRead

/-- `parseRequest` before the head is complete. -/
theorem parseRequest_none {limits : Limits} {bs : Bytes} (h : splitHead bs = none) :
    parseRequest limits bs = if limits.head < bs.length then .bad else .more := by
  simp only [parseRequest, parse, h, Option.any_some, decide_eq_true_eq]
  by_cases hlong : limits.head < bs.length <;> simp only [hlong, ↓reduceIte]

/-- `parseRequest` when the head says that the body is longer than the limit. -/
theorem HeadRead.parse_tooLong {limits : Limits} {bs rest : Bytes} {r : Request} {n : Nat}
    (h : HeadRead limits bs r (.length n) rest) (hn : limits.body < n) :
    parseRequest limits bs = .bad := by
  rw [h.parse, readBody, ite_eq_left hn]; rfl

/-- `parseRequest` when the head is complete, but too long or not the head of a request. -/
theorem parseRequest_badHead {limits : Limits} {bs head rest : Bytes}
    (h : splitHead bs = some (head, rest))
    (bad : limits.head < head.length + 4 ∨ readRequestHead head = none) :
    parseRequest limits bs = .bad := by
  simp only [parseRequest, parse, h, Option.any_some, decide_eq_true_eq]
  by_cases hlong : limits.head < head.length + 4
  · rw [ite_eq_left hlong]
  · rw [ite_eq_right hlong, bad.resolve_left hlong]

end Wandler
