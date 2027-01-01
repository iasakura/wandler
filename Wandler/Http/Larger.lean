/-
What a server with other limits reads, where one refuses. `parseRequest_why` in
`Wandler/Http/Agree.lean` says with it that the reason for a refusal is right.
-/
module

public import Wandler.Http.Cut
public import Wandler.Http.History
public import Wandler.Http.Supported

@[expose] public section

namespace Wandler

/-- If a line is refused, it is so with every smaller `left`. -/
theorem readLine_refused {left left' : Nat} {bs : Bytes} {why : Refusal}
    (h : readLine left bs = .bad why) (small : why = .bodyTooLong → left' ≤ left) :
    readLine left' bs = .bad .bodyTooLong := by
  unfold readLine at h ⊢
  split at h <;> split at h <;> cases h <;> have small := small rfl
  · exact ite_eq_right (by omega)
  · exact ite_eq_left (by omega)

/-- If a line is read, it is read or refused with every other `left`. -/
theorem readLine_read {left : Nat} (left' : Nat) {bs line rest : Bytes}
    (h : readLine left bs = .done line rest) :
    readLine left' bs = .done line rest ∨ readLine left' bs = .bad .bodyTooLong := by
  unfold readLine at h ⊢
  split at h
  · split at h
    · cases h
      by_cases hleft : line.length + 2 ≤ left'
      · exact .inl (ite_eq_left hleft)
      · exact .inr (ite_eq_right hleft)
    · cases h
  · split at h <;> cases h

theorem readTrailersFuel_refused {fuel left left' : Nat} {body bs : Bytes} {why : Refusal}
    (h : readTrailersFuel fuel left body bs = .bad why)
    (small : why = .bodyTooLong → left' ≤ left) :
    ∃ why', readTrailersFuel fuel left' body bs = .bad why' := by
  induction fuel generalizing left left' bs with
  | zero => cases h
  | succ fuel ih =>
    rw [readTrailersFuel] at h ⊢
    cases hl : readLine left bs with
    | more => rw [hl] at h; cases h
    | bad why => rw [hl] at h; cases h; rw [readLine_refused hl small]; exact ⟨_, rfl⟩
    | done line rest =>
      rw [hl] at h
      rcases readLine_read left' hl with hl' | hl' <;> rw [hl']
      case inr => exact ⟨_, rfl⟩
      dsimp only at h ⊢
      split at h
      · cases h
      · next hempty =>
        rw [ite_eq_right hempty]
        split at h
        · next hfield =>
          rw [ite_eq_left hfield]
          exact ih h fun e => by have := small e; omega
        · next hfield => rw [ite_eq_right hfield]; exact ⟨_, rfl⟩

theorem readChunksFuel_refused {maxBody maxBody' fuel left left' : Nat} {body bs : Bytes}
    {why : Refusal} (h : readChunksFuel maxBody fuel left body bs = .bad why)
    (small : why = .bodyTooLong → maxBody' ≤ maxBody ∧ left' ≤ left) :
    ∃ why', readChunksFuel maxBody' fuel left' body bs = .bad why' := by
  induction fuel generalizing left left' body bs with
  | zero => cases h
  | succ fuel ih =>
    rw [readChunksFuel] at h ⊢
    cases hl : readLine left bs with
    | more => rw [hl] at h; cases h
    | bad why =>
      rw [hl] at h; cases h
      rw [readLine_refused hl fun e => (small e).2]; exact ⟨_, rfl⟩
    | done line rest =>
      rw [hl] at h
      rcases readLine_read left' hl with hl' | hl' <;> rw [hl']
      case inr => exact ⟨_, rfl⟩
      dsimp only at h ⊢
      cases hs : readChunkSize line with
      | none => exact ⟨_, rfl⟩
      | some n =>
        rw [hs] at h
        dsimp only at h ⊢
        split at h
        · next hzero =>
          rw [ite_eq_left hzero]
          exact readTrailersFuel_refused h fun e => by have := small e; omega
        next hzero =>
        rw [ite_eq_right hzero]
        by_cases hmax' : maxBody' < body.length + n
        · rw [ite_eq_left hmax']; exact ⟨_, rfl⟩
        rw [ite_eq_right hmax']
        split at h
        · next hmax => cases h; have := small rfl; omega
        next hmax =>
        split at h
        · cases h
        next hshort =>
        rw [ite_eq_right hshort]
        split at h
        · next hcrlf =>
          rw [ite_eq_left hcrlf]
          exact ih h fun e => by have := small e; omega
        · next hcrlf => rw [ite_eq_right hcrlf]; exact ⟨_, rfl⟩

theorem readBody_refused {limits other : Limits} {kind : BodyKind} {bs : Bytes} {why : Refusal}
    (h : readBody limits kind bs = .bad why) (notLifted : ¬ why.LiftedBy limits other) :
    ∃ why', readBody other kind bs = .bad why' := by
  have small : why = .bodyTooLong →
      other.body ≤ limits.body ∧ other.overhead ≤ limits.overhead := by
    rintro rfl
    simp only [Refusal.LiftedBy] at notLifted
    omega
  cases kind with
  | length n =>
    simp only [readBody] at h ⊢
    split at h
    · cases h; have := small rfl
      exact ⟨_, ite_eq_left (by omega)⟩
    · unfold readLength at h; split at h <;> cases h
  | chunked => exact readChunksFuel_refused h small

/-- Bytes that are refused with the limits `limits` are refused with the limits `other`, unless the
reason is a limit, and `other` has a larger one. -/
theorem parseRequest_refused {limits other : Limits} {bs : Bytes} {why : Refusal}
    (h : parseRequest limits bs = .bad why) (notLifted : ¬ why.LiftedBy limits other) :
    ∃ why', parseRequest other bs = .bad why' := by
  unfold parseRequest parse at h ⊢
  simp only [Option.any_some, decide_eq_true_eq] at h ⊢
  cases hs : splitHead bs with
  | none =>
    simp only [hs] at h ⊢
    by_cases hlong : limits.head < bs.length
    · simp only [hlong, ↓reduceIte] at h
      cases h
      have : ¬ limits.head < other.head := notLifted
      exact ⟨.headTooLong, by simp only [show other.head < bs.length by omega, ↓reduceIte]⟩
    · simp only [hlong, ↓reduceIte] at h; cases h
  | some x =>
  obtain ⟨head, rest⟩ := x
  simp only [hs] at h ⊢
  by_cases hlong' : other.head < head.length + 4
  · exact ⟨.headTooLong, by simp only [hlong', ↓reduceIte]⟩
  simp only [hlong', ↓reduceIte]
  by_cases hlong : limits.head < head.length + 4
  · simp only [hlong, ↓reduceIte] at h
    cases h
    have : ¬ limits.head < other.head := notLifted
    omega
  simp only [hlong, ↓reduceIte] at h
  cases hr : readRequestHead head with
  | none => exact ⟨_, rfl⟩
  | some y =>
    obtain ⟨r, kind⟩ := y
    simp only [hr] at h ⊢
    cases hb : readBody limits kind rest with
    | more => simp only [hb] at h; cases h
    | done body rest => simp only [hb] at h; cases h
    | bad why' =>
      simp only [hb] at h
      cases h
      obtain ⟨why', hb'⟩ := readBody_refused hb notLifted
      exact ⟨why', by simp only [hb']⟩

end Wandler
