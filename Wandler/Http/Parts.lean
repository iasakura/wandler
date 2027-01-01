/-
What it means that the parts of responses are right.

A client may have a part of a response that never becomes complete, because the connection is lost
or the server crashes. `httpOf` has no event for it, so a theorem about `httpOf` says nothing about
it. `PartsFit Allowed stream` does: whatever a client has of a response in the history with parts
`stream` (`streamOf`, `Wandler/Http/Stream.lean`) is the beginning of a response that could have
been sent whole at that moment, by the standard `Allowed` for histories of whole messages.

`partsFit_send` is the step that a server needs: if the bytes that it sends are those of a response
that is allowed now, the parts that the next piece adds are right, wherever the network cuts the
bytes.
-/
module

public import Wandler.Http.StreamFacts

@[expose] public section

namespace Wandler

/-- The event `part`, after `before`, is right. A head is that of a response that is allowed: with
this response added, the history of whole messages is `Allowed`. And all the content that has left
after `part` is the beginning of the body of a response that is allowed, and has the head that
left. -/
def PartFits (Allowed : List Event → Prop) (before : List StreamEvent) : StreamEvent → Prop
  | .whole _ => True
  | .head requestId head =>
    ∃ response : Response, Allowed (wholeOf before ++ [.resp requestId response]) ∧
      head = response.head
  | .data requestId content =>
    ∃ response : Response, Allowed (wholeOf before ++ [.resp requestId response]) ∧
      headOf before requestId = some response.head ∧
      shownOf before requestId ++ content <+: response.body

/-- Every part in `stream` was right when it happened. -/
def PartsFit (Allowed : List Event → Prop) (stream : List StreamEvent) : Prop :=
  ∀ before part after, stream = before ++ part :: after → PartFits Allowed before part

variable {Allowed Allowed' : List Event → Prop}

theorem PartFits.mono (weaker : ∀ history, Allowed history → Allowed' history)
    {before : List StreamEvent} {part : StreamEvent} (fits : PartFits Allowed before part) :
    PartFits Allowed' before part := by
  cases part with
  | whole _ => trivial
  | head _ _ => obtain ⟨response, allowed, h⟩ := fits; exact ⟨response, weaker _ allowed, h⟩
  | data _ _ => obtain ⟨response, allowed, h⟩ := fits; exact ⟨response, weaker _ allowed, h⟩

theorem PartsFit.mono (weaker : ∀ history, Allowed history → Allowed' history)
    {stream : List StreamEvent} (fits : PartsFit Allowed stream) : PartsFit Allowed' stream :=
  fun before part after h => (fits before part after h).mono weaker

theorem partsFit_nil : PartsFit Allowed [] := by
  intro before part after h
  cases before <;> cases h

/-- What was right stays right. -/
theorem PartsFit.before {stream more : List StreamEvent}
    (fits : PartsFit Allowed (stream ++ more)) : PartsFit Allowed stream :=
  fun before part after h => fits before part (after ++ more) (by rw [h]; simp)

theorem partsFit_snoc (stream : List StreamEvent) (part : StreamEvent) :
    PartsFit Allowed (stream ++ [part]) ↔
      PartsFit Allowed stream ∧ PartFits Allowed stream part := by
  refine ⟨fun fits => ⟨fits.before, fits stream part [] rfl⟩, fun ⟨fits, last⟩ => ?_⟩
  intro before part' after h
  rcases List.eq_nil_or_concat after with rfl | ⟨after, e, rfl⟩
  · obtain ⟨rfl, same⟩ := List.append_inj' h rfl
    cases same
    exact last
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    exact fits before part' after (List.append_inj' h rfl).1

/-- Events of whole messages add no parts. -/
theorem PartsFit.whole {stream : List StreamEvent} (fits : PartsFit Allowed stream)
    (events : List Event) : PartsFit Allowed (stream ++ events.map .whole) := by
  induction events using snocInduction with
  | nil => simpa using fits
  | snoc events event ih =>
    rw [List.map_append, ← List.append_assoc]
    exact (partsFit_snoc _ _).2 ⟨ih, trivial⟩

/-! ## One response -/

/-- The events of the response to `i` are right, as what is read of it grows from `old` to `new`, if
`new` is a beginning of a response that is allowed. -/
theorem PartsFit.partsOf {stream : List StreamEvent} (fits : PartsFit Allowed stream) {i : ReqId}
    {old : Option Seen} {new : Seen} {response : Response}
    (head : headOf stream i = old.map Seen.head)
    (shown : shownOf stream i = (old.map Seen.content).getD [])
    (grows : ∀ seen, old = some seen → new.head = seen.head ∧ seen.content <+: new.content)
    (allowed : Allowed (wholeOf stream ++ [.resp i response]))
    (sameHead : new.head = response.head) (begins : new.content <+: response.body) :
    PartsFit Allowed (stream ++ Wandler.partsOf i old new) := by
  have grown : shownOf stream i ++ new.content.drop ((old.map Seen.content).getD []).length =
      new.content := by
    rw [shown]
    cases old with
    | none => rfl
    | some seen => exact List.prefix_iff_eq_append.1 (grows seen rfl).2
  -- the head, if it is new
  have afterHead : ∃ more, more = (if old.isNone then [StreamEvent.head i new.head] else []) ∧
      PartsFit Allowed (stream ++ more) ∧ headOf (stream ++ more) i = some new.head ∧
      shownOf (stream ++ more) i = shownOf stream i ∧
      wholeOf (stream ++ more) = wholeOf stream := by
    refine ⟨_, rfl, ?_⟩
    cases old with
    | none =>
      refine ⟨(partsFit_snoc _ _).2 ⟨fits, response, allowed, sameHead⟩, ?_, ?_, ?_⟩
      · rw [headOf_append, head]; simp [headOf]
      · simp [shownOf]
      · simp [wholeOf]
    | some seen =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.append_nil, and_true]
      exact ⟨fits, by rw [head, (grows seen rfl).1]; rfl⟩
  obtain ⟨more, hmore, fits, head', shown', whole'⟩ := afterHead
  unfold Wandler.partsOf
  rw [← hmore]
  simp only [← List.append_assoc]
  -- the new content
  have afterData : PartsFit Allowed (stream ++ more ++
      if ((old.map Seen.content).getD []).length < new.content.length then
        [StreamEvent.data i (new.content.drop ((old.map Seen.content).getD []).length)]
      else []) := by
    split
    · refine (partsFit_snoc _ _).2 ⟨fits, response, by rw [whole']; exact allowed, ?_, ?_⟩
      · rw [head', sameHead]
      · rw [shown', grown]; exact begins
    · simpa using fits
  -- the whole response, if it is complete
  generalize stream ++ more ++ _ = shown at afterData ⊢
  split
  · exact (partsFit_snoc _ _).2 ⟨afterData, trivial⟩
  · simpa using afterData

/-! ## One event of the network -/

variable {limits : Limits}

/-- What is not sent adds no parts. -/
theorem partsFit_other {history : List NetEvent} {e : NetEvent} (notSent : ∀ c d, e ≠ .send c d)
    (fits : PartsFit Allowed (streamOf limits history)) :
    PartsFit Allowed (streamOf limits (history ++ [e])) := by
  rw [streamOf_snoc]
  cases e with
  | send c d => exact absurd rfl (notSent c d)
  | accept c => exact fits.whole _
  | recv c d => exact fits.whole _
  | close c => exact fits.whole _

theorem newPartsFrom_same (c : Conn) (position : Nat) (same old new : List Seen) :
    newPartsFrom c position (same ++ old) (same ++ new) =
      newPartsFrom c (position + same.length) old new := by
  induction same generalizing position with
  | nil => rfl
  | cons seen same ih =>
    rw [List.cons_append, List.cons_append, newPartsFrom_cons_same, ih, List.length_cons]
    congr 1; omega

section send
variable {h : List NetEvent} {c : Conn} {buf ss a d : Bytes} {n : Nat} {told : Bool}
  {m : Except Refusal Request} {v : Response}

/-- What is read of the bytes `x` of a response that is not complete, sent after `ss`. -/
theorem seenAll_part {rs : Bytes} (hsent : Sent limits rs buf ss n told)
    (hm : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m) :
    ∃ read : List Response, read.length = n ∧ ∀ x,
      (parseAnswer (questionOf m) (expectsContinue limits buf) (interim told ++ x) = .more →
        seenAll (turns limits rs) (ss ++ x) = read.map .complete ++
          (seenOf (questionOf m) (afterContinue (expectsContinue limits buf)
            (interim told ++ x))).toList) ∧
      ∀ v, parseAnswer (questionOf m) (expectsContinue limits buf) (interim told ++ x) =
          .done v [] →
        seenAll (turns limits rs) (ss ++ x) = read.map .complete ++ [.complete v] := by
  obtain ⟨⟨read, hn, -, parts⟩, -⟩ := hsent
  obtain ⟨l, hl⟩ := turns_head hm
  refine ⟨read, hn, fun x => ?_⟩
  have := parts [] x
  rw [List.append_nil, List.append_nil, hl] at this
  exact ⟨fun ha => by rw [this, seenAll, ha],
    fun v ha => by rw [this, seenAll, ha]; simp [seenAll_nil]⟩

/-- The piece `d` of a response of which `a` was sent and `b` is still to be sent: the parts that
it adds are right, if the response `v` is allowed now. The hypotheses are those of
`httpOf_send_part` and `httpOf_send_last`. -/
theorem partsFit_send {b : Bytes} (hs : sent c h = ss ++ a)
    (hsent : Sent limits (received c h) buf ss n told)
    (hm : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m)
    (hr : Renders (questionOf m) v (a ++ d ++ b)) (hd : d ≠ []) (wf : Wf (httpOf limits h))
    (allowed : Allowed (httpOf limits h ++ [.resp ⟨c, n⟩ v]))
    (fits : PartsFit Allowed (streamOf limits h)) :
    PartsFit Allowed (streamOf limits (h ++ [.send c d])) := by
  have noJunk := not_sentJunk_of_wf c h wf
  obtain ⟨read, hn, parts⟩ := seenAll_part hsent hm
  -- what is read before the piece
  have before := (parts a).1
    (Renders.part (b := d ++ b) (by simpa using hr) (by simp [hd]) hsent.may)
  generalize hold : seenOf (questionOf m) (afterContinue (expectsContinue limits buf)
    (interim told ++ a)) = old at before
  have before : seenOn limits c h = read.map .complete ++ old.toList := by
    unfold seenOn; rw [hs]; exact before
  have readAll := hr.answer hsent.may []
  rw [List.append_nil] at readAll
  -- what is read after it
  have after : ∃ new : Option Seen,
      seenOn limits c (h ++ [.send c d]) = read.map .complete ++ new.toList ∧
      (∀ seen, new = some seen → seen.head = v.head ∧ seen.content <+: v.body) ∧
      (eventsAt limits h (.send c d)).filter Event.isJunk = [] := by
    have here : seenOn limits c (h ++ [.send c d]) =
        seenAll (turns limits (received c h)) (ss ++ (a ++ d)) := by
      rw [seenOn_send, hs, List.append_assoc]
    by_cases hb : b = []
    · subst hb
      rw [List.append_nil] at hr readAll
      refine ⟨some (.complete v), by rw [here, (parts _).2 v readAll]; rfl, ?_, ?_⟩
      · rintro seen ⟨⟩; exact ⟨rfl, List.prefix_refl _⟩
      · have := httpOf_send_last hs hsent hm hr hd wf
        rw [httpOf_snoc] at this
        rw [List.append_cancel_left this]; rfl
    · have more := hr.part hb hsent.may
      refine ⟨_, by rw [here, (parts _).1 more], fun seen found => ?_, ?_⟩
      · exact seenOf_done_answer (more := b) (rest := []) found
          (by rw [List.append_assoc]; exact readAll)
          |>.imp Eq.symm id
      · have := httpOf_send_part hs hsent hm hr hb
        rw [httpOf_snoc] at this
        rw [List.append_right_eq_self.1 this]; rfl
  obtain ⟨new, after, begins, silent⟩ := after
  -- what the history shows of the response before the piece
  have place : (seenOn limits c h)[n]? = old := by
    rw [before, List.getElem?_append_right (by simp [hn])]
    cases old <;> simp [hn]
  obtain ⟨head, shown⟩ := seen_streamOf c h noJunk n
  rw [place] at head shown
  rw [streamOf_snoc]
  simp only [streamAt]
  rw [ite_eq_right noJunk, silent, List.map_nil, List.append_nil, newParts_eq, before, after,
    newPartsFrom_same, Nat.zero_add, List.length_map, hn]
  cases new with
  | none => simpa [newPartsFrom] using fits
  | some seen =>
    have only : newPartsFrom c n old.toList (some seen).toList = partsOf ⟨c, n⟩ old seen := by
      cases old <;> simp [newPartsFrom]
    rw [only]
    obtain ⟨sameHead, content⟩ := begins seen rfl
    refine fits.partsOf head shown (fun earlier found => ?_)
      (by rw [wholeOf_streamOf]; exact allowed) sameHead content
    have h1 : (seenAll (turns limits (received c h)) (sent c h))[n]? = some earlier := by
      rw [← found]; exact place
    have h2 : (seenAll (turns limits (received c h)) (sent c h ++ d))[n]? = some seen := by
      rw [← seenOn_send, after, List.getElem?_append_right (by simp [hn])]
      simp [hn]
    exact seenAll_agree _ _ d n h1 h2

/-- `continueResponse` is no part of a response, nor is a piece of it. -/
theorem streamOf_send_continue {b : Bytes} (hs : sent c h = ss ++ a)
    (hsent : Sent limits (received c h) buf ss n false)
    (expects : expectsContinue limits buf = true) (whole : a ++ d ++ b = continueResponse) :
    streamOf limits (h ++ [.send c d]) = streamOf limits h := by
  have silent := httpOf_send_continue hs hsent expects whole
  obtain ⟨⟨read, hn, -, parts⟩, -⟩ := hsent
  have same (x : Bytes) (hx : x <+: continueResponse) :
      seenAll (turns limits (received c h)) (ss ++ x) = read.map .complete := by
    have := parts [] x
    rw [List.append_nil, List.append_nil] at this
    rw [this, show interim false ++ x = x from rfl, seenAll_wait expects hx, List.append_nil]
  have h1 : seenOn limits c h = read.map .complete := by
    unfold seenOn
    rw [hs]; exact same a ⟨d ++ b, by rw [← List.append_assoc]; exact whole⟩
  have h2 : seenOn limits c (h ++ [.send c d]) = read.map .complete := by
    rw [seenOn_send, hs, List.append_assoc]; exact same _ ⟨b, whole⟩
  rw [httpOf_snoc] at silent
  rw [streamOf_snoc]
  simp only [streamAt]
  split
  · simp
  · rw [List.append_right_eq_self.1 silent, h1, h2, newParts_eq]
    have := newPartsFrom_same c 0 (read.map .complete) [] []
    rw [List.append_nil] at this
    simp [this, newPartsFrom]

end send

end Wandler
