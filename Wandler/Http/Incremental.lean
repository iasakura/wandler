/-
How a request can be read while its bytes arrive, without reading them again.

`parseRequest` reads all bytes of a request at once. Here it is taken apart: what is known when a
part of the head has been searched for its end (`Searched`), and when the head has been read
(`HeadRead`). Both stay true when more bytes arrive.
-/
module

public import Wandler.Http.Message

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

/-- `bs` starts with a head, which says that the request is `r` with a body of `n` bytes. `rest`
follows the head. -/
def HeadRead (bs : Bytes) (r : Request) (n : Nat) (rest : Bytes) : Prop :=
  ∃ head : Bytes, splitHead bs = some (head, rest) ∧ head.length + 4 ≤ maxHead ∧
    readRequestHead head = some (r, n)

namespace HeadRead
variable {bs rest : Bytes} {r : Request} {n : Nat}

theorem append (h : HeadRead bs r n rest) (d : Bytes) : HeadRead (bs ++ d) r n (rest ++ d) := by
  obtain ⟨head, hsplit, hlong, hread⟩ := h
  exact ⟨head, splitHead_append d hsplit, hlong, hread⟩

/-- The head does not have to be read again. -/
theorem parse (h : HeadRead bs r n rest) :
    parseRequest bs =
      if n ≤ rest.length then .done { r with body := rest.take n } (rest.drop n) else .more := by
  obtain ⟨head, hsplit, hlong, hread⟩ := h
  simp only [parseRequest, Wandler.parse, hsplit, hread, Option.any_some, decide_eq_true_eq]
  rw [ite_eq_right (by omega)]
  by_cases hn : n ≤ rest.length <;> simp only [hn, ↓reduceIte]

theorem ne_nil (h : HeadRead bs r n rest) : bs ≠ [] := by
  rintro rfl
  obtain ⟨head, hsplit, -⟩ := h
  cases hsplit

end HeadRead

/-- `parseRequest` before the head is complete. -/
theorem parseRequest_none {bs : Bytes} (h : splitHead bs = none) :
    parseRequest bs = if maxHead ≤ bs.length then .bad else .more := by
  simp only [parseRequest, parse, h, Option.any_some, decide_eq_true_eq]
  by_cases hlong : maxHead ≤ bs.length <;> simp only [hlong, ↓reduceIte]

/-- `parseRequest` when the head is complete, but too long or not the head of a request. -/
theorem parseRequest_badHead {bs head rest : Bytes} (h : splitHead bs = some (head, rest))
    (bad : maxHead < head.length + 4 ∨ readRequestHead head = none) : parseRequest bs = .bad := by
  simp only [parseRequest, parse, h, Option.any_some, decide_eq_true_eq]
  by_cases hlong : maxHead < head.length + 4
  · rw [ite_eq_left hlong]
  · rw [ite_eq_right hlong, bad.resolve_left hlong]

end Wandler
