/-
What holds of the history with parts (`Wandler/Http/Stream.lean`), for any bytes:

* `wholeOf_streamOf`: without the parts it is `httpOf`.
* `seen_streamOf`: what it shows of a response is what is read of that response off the bytes.
* `parts_agree`: a complete response is its head and the content that left before it.
* `partsInOrder_streamOf`: the parts are in the order of HTTP/1.1.
-/
module

public import Wandler.Http.Agree
public import Wandler.Http.InOrder
public import Wandler.Http.Stream

@[expose] public section

namespace Wandler

/-! ## Lists of events -/

theorem wholeOf_append (stream more : List StreamEvent) :
    wholeOf (stream ++ more) = wholeOf stream ++ wholeOf more := List.filterMap_append

theorem headOf_append (stream more : List StreamEvent) (i : ReqId) :
    headOf (stream ++ more) i = (headOf stream i).or (headOf more i) := List.findSome?_append

theorem shownOf_append (stream more : List StreamEvent) (i : ReqId) :
    shownOf (stream ++ more) i = shownOf stream i ++ shownOf more i := List.flatMap_append

theorem wholeOf_whole (events : List Event) : wholeOf (events.map .whole) = events := by
  induction events with
  | nil => rfl
  | cons event events ih => simp [wholeOf] at ih ⊢; exact ih

theorem headOf_whole (events : List Event) (i : ReqId) : headOf (events.map .whole) i = none := by
  induction events with
  | nil => rfl
  | cons event events ih => simp [headOf]

theorem shownOf_whole (events : List Event) (i : ReqId) : shownOf (events.map .whole) i = [] := by
  induction events with
  | nil => rfl
  | cons event events ih => simp [shownOf]

theorem streamFrom_append (past history more : List NetEvent) :
    streamFrom past (history ++ more) =
      streamFrom past history ++ streamFrom (past ++ history) more := by
  induction history generalizing past with
  | nil => simp [streamFrom]
  | cons e history ih => simp [streamFrom, ih, List.append_assoc]

theorem streamOf_snoc (history : List NetEvent) (e : NetEvent) :
    streamOf (history ++ [e]) = streamOf history ++ streamAt history e := by
  simp [streamOf, streamFrom_append, streamFrom]

/-! ## The events of one response -/

theorem Seen.response_complete (response : Response) :
    (Seen.complete response).response = response := rfl

theorem wholeOf_partsOf (i : ReqId) (old : Option Seen) (new : Seen) :
    wholeOf (partsOf i old new) =
      if new.ended && !(old.map Seen.ended).getD false then [.resp i new.response] else [] := by
  unfold partsOf
  simp only [wholeOf_append]
  have none1 : wholeOf (if old.isNone then [StreamEvent.head i new.head] else []) = [] := by
    split <;> rfl
  have none2 : wholeOf (if ((old.map Seen.content).getD []).length < new.content.length then
      [StreamEvent.data i (new.content.drop ((old.map Seen.content).getD []).length)] else []) =
      [] := by
    split <;> rfl
  rw [none1, none2]
  split <;> rfl

theorem headOf_partsOf (i : ReqId) (old : Option Seen) (new : Seen) :
    headOf (partsOf i old new) i = if old.isNone then some new.head else none := by
  unfold partsOf
  simp only [headOf_append]
  have none2 : headOf (if ((old.map Seen.content).getD []).length < new.content.length then
      [StreamEvent.data i (new.content.drop ((old.map Seen.content).getD []).length)] else []) i =
      none := by
    split <;> rfl
  have none3 : headOf (if (new.ended && !(old.map Seen.ended).getD false) = true then
      [StreamEvent.whole (.resp i new.response)] else []) i = none := by
    split <;> rfl
  rw [none2, none3]
  split <;> simp [headOf]

theorem shownOf_partsOf (i : ReqId) (old : Option Seen) (new : Seen) :
    shownOf (partsOf i old new) i =
      new.content.drop ((old.map Seen.content).getD []).length := by
  unfold partsOf
  simp only [shownOf_append]
  have none1 : shownOf (if old.isNone then [StreamEvent.head i new.head] else []) i = [] := by
    split <;> rfl
  have none3 : shownOf (if (new.ended && !(old.map Seen.ended).getD false) = true then
      [StreamEvent.whole (.resp i new.response)] else []) i = [] := by
    split <;> rfl
  rw [none1, none3]
  split
  · simp [shownOf]
  · next h => simp [shownOf, List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]

/-- The events of a response say nothing of another. -/
theorem headOf_partsOf_ne {i j : ReqId} (ne : i ≠ j) (old : Option Seen) (new : Seen) :
    headOf (partsOf i old new) j = none := by
  unfold partsOf
  simp only [headOf_append]
  repeat' split
  all_goals simp [headOf, ne]

theorem shownOf_partsOf_ne {i j : ReqId} (ne : i ≠ j) (old : Option Seen) (new : Seen) :
    shownOf (partsOf i old new) j = [] := by
  unfold partsOf
  simp only [shownOf_append]
  repeat' split
  all_goals simp [shownOf, ne]

theorem partsOf_same (i : ReqId) (seen : Seen) : partsOf i (some seen) seen = [] := by
  simp [partsOf]

/-! ## The events of the responses of a connection, one response after the other -/

/-- `newParts`, by recursion: the responses from the `position`-th on. -/
def newPartsFrom (c : Conn) (position : Nat) : List Seen → List Seen → List StreamEvent
  | _, [] => []
  | old, seen :: new =>
    partsOf ⟨c, position⟩ old.head? seen ++ newPartsFrom c (position + 1) old.tail new

theorem newPartsFrom_eq (c : Conn) (position : Nat) (old new : List Seen) :
    (new.mapIdx fun (k : Nat) (seen : Seen) => partsOf ⟨c, position + k⟩ old[k]? seen).flatten =
      newPartsFrom c position old new := by
  induction new generalizing old position with
  | nil => rfl
  | cons seen new ih =>
    rw [List.mapIdx_cons, List.flatten_cons, newPartsFrom, ← ih (position + 1) old.tail]
    congr 2
    · cases old <;> rfl
    · congr 1
      funext k seen'
      rw [show position + 1 + k = position + (k + 1) by omega]
      cases old <;> simp

theorem newParts_eq (c : Conn) (old new : List Seen) :
    newParts c old new = newPartsFrom c 0 old new := by
  rw [← newPartsFrom_eq]
  simp [newParts]

/-- The responses that were read in full before add nothing. -/
theorem newPartsFrom_cons_same (c : Conn) (position : Nat) (seen : Seen) (old new : List Seen) :
    newPartsFrom c position (seen :: old) (seen :: new) = newPartsFrom c (position + 1) old new := by
  simp [newPartsFrom, partsOf_same]

theorem headOf_newPartsFrom_lt (c : Conn) {position k : Nat} (lt : k < position)
    (old new : List Seen) : headOf (newPartsFrom c position old new) ⟨c, k⟩ = none := by
  induction new generalizing old position with
  | nil => rfl
  | cons seen new ih =>
    rw [newPartsFrom, headOf_append, headOf_partsOf_ne (by simp; omega), ih (by omega)]
    rfl

theorem shownOf_newPartsFrom_lt (c : Conn) {position k : Nat} (lt : k < position)
    (old new : List Seen) : shownOf (newPartsFrom c position old new) ⟨c, k⟩ = [] := by
  induction new generalizing old position with
  | nil => rfl
  | cons seen new ih =>
    rw [newPartsFrom, shownOf_append, shownOf_partsOf_ne (by simp; omega), ih (by omega)]
    rfl

theorem headOf_newPartsFrom_conn {c : Conn} {i : ReqId} (ne : i.conn ≠ c) (position : Nat)
    (old new : List Seen) : headOf (newPartsFrom c position old new) i = none := by
  induction new generalizing old position with
  | nil => rfl
  | cons seen new ih =>
    rw [newPartsFrom, headOf_append, headOf_partsOf_ne (by rintro rfl; exact ne rfl), ih]
    rfl

theorem shownOf_newPartsFrom_conn {c : Conn} {i : ReqId} (ne : i.conn ≠ c) (position : Nat)
    (old new : List Seen) : shownOf (newPartsFrom c position old new) i = [] := by
  induction new generalizing old position with
  | nil => rfl
  | cons seen new ih =>
    rw [newPartsFrom, shownOf_append, shownOf_partsOf_ne (by rintro rfl; exact ne rfl), ih]
    rfl

/-- The head that the events give the `k`-th response from `position`: that of what is read of it
now, if nothing was read of it before. -/
theorem headOf_newPartsFrom (c : Conn) (position k : Nat) (old new : List Seen) :
    headOf (newPartsFrom c position old new) ⟨c, position + k⟩ =
      if old[k]?.isNone then new[k]?.map Seen.head else none := by
  induction new generalizing old position k with
  | nil => simp [newPartsFrom, headOf]
  | cons seen new ih =>
    rw [newPartsFrom, headOf_append]
    cases k with
    | zero =>
      rw [Nat.add_zero, headOf_partsOf, headOf_newPartsFrom_lt c (by omega)]
      cases old <;> simp
    | succ k =>
      rw [headOf_partsOf_ne (by simp), show position + (k + 1) = position + 1 + k by omega, ih]
      cases old <;> simp

/-- The content that the events give it: what is read of it now, without what was read before. -/
theorem shownOf_newPartsFrom (c : Conn) (position k : Nat) (old new : List Seen) :
    shownOf (newPartsFrom c position old new) ⟨c, position + k⟩ =
      (new[k]?.map fun seen =>
        seen.content.drop ((old[k]?.map Seen.content).getD []).length).getD [] := by
  induction new generalizing old position k with
  | nil => simp [newPartsFrom, shownOf]
  | cons seen new ih =>
    rw [newPartsFrom, shownOf_append]
    cases k with
    | zero =>
      rw [Nat.add_zero, shownOf_partsOf, shownOf_newPartsFrom_lt c (by omega)]
      cases old <;> simp
    | succ k =>
      rw [shownOf_partsOf_ne (by simp), show position + (k + 1) = position + 1 + k by omega, ih]
      cases old <;> simp

/-! ## What is read of a response grows -/

theorem arrivedBody_append (length : Nat) (bytes more : Bytes) :
    arrivedBody length bytes <+: arrivedBody length (bytes ++ more) := by
  unfold arrivedBody
  rw [List.take_append]
  exact List.prefix_append _ _

theorem seenOf_ended {method bytes : Bytes} {seen : Seen} (h : seenOf method bytes = some seen) :
    seen.ended = false := by
  unfold seenOf at h
  split at h
  · cases h
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

/-- With more bytes, more is read of a response that is being sent: the same head, and content
that starts with the content read before. -/
theorem seenOf_append {method bytes : Bytes} {seen : Seen} (more : Bytes)
    (h : seenOf method bytes = some seen) :
    ∃ grown, seenOf method (bytes ++ more) = some grown ∧ grown.head = seen.head ∧
      seen.content <+: grown.content := by
  unfold seenOf at h ⊢
  cases hs : splitHead bytes with
  | none => rw [hs] at h; cases h
  | some x =>
    obtain ⟨headBytes, rest⟩ := x
    rw [hs] at h
    rw [splitHead_append more hs]
    obtain ⟨y, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [hr, Option.map_some]
    exact ⟨_, rfl, rfl, arrivedBody_append _ _ _⟩

/-- When the response is complete, it has the head that was read, and its body starts with the
content that was read. -/
theorem seenOf_done {method bytes more rest : Bytes} {seen : Seen} {response : Response}
    (h : seenOf method bytes = some seen)
    (done : parseResponse method (bytes ++ more) = .done response rest) :
    response.head = seen.head ∧ seen.content <+: response.body := by
  unfold parseResponse at done
  cases hp : parse none (readResponseHead method) readLength (bytes ++ more) with
  | more => rw [hp] at done; cases done
  | bad => rw [hp] at done; cases done
  | done a rest' =>
    obtain ⟨v, body⟩ := a
    rw [hp] at done
    simp only [Parse.done.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    obtain ⟨head, after, length, hs, -, hf, hg⟩ := parse_done_iff.1 hp
    obtain ⟨split, rfl⟩ := readLength_iff.1 hg
    unfold seenOf at h
    cases hs0 : splitHead bytes with
    | none => rw [hs0] at h; cases h
    | some x =>
      obtain ⟨headBytes, arrived⟩ := x
      rw [hs0] at h
      rw [splitHead_append more hs0] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨y, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [hf] at hr
      cases hr
      refine ⟨rfl, ?_⟩
      have := arrivedBody_append body.length arrived more
      rw [split] at this
      simpa [arrivedBody] using this

theorem seenAll_nil (methods : List Bytes) : seenAll methods [] = [] := by
  cases methods with
  | nil => rfl
  | cons method methods => simp [seenAll, parseResponse_nil, seenOf, splitHead]

/-- With more bytes, what was read of the `k`-th response is still read, and more: unless the bytes
are now no response. -/
theorem seenAll_grows (methods : List Bytes) (bytes more : Bytes) (k : Nat) {seen : Seen}
    (h : (seenAll methods bytes)[k]? = some seen) :
    (∃ grown, (seenAll methods (bytes ++ more))[k]? = some grown ∧ grown.head = seen.head ∧
      seen.content <+: grown.content) ∨
    none ∈ responses methods (bytes ++ more) := by
  induction methods generalizing bytes k with
  | nil => simp [seenAll] at h
  | cons method methods ih =>
    simp only [seenAll, responses] at h ⊢
    cases hp : parseResponse method bytes with
    | done response rest =>
      rw [hp] at h
      rw [(parseResponse_stable method).done more hp]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact .inl ⟨_, rfl, rfl, List.prefix_refl _⟩
      | succ k =>
        rcases ih rest k (by simpa using h) with grows | junk
        · exact .inl (by simpa using grows)
        · exact .inr (List.mem_cons_of_mem _ junk)
    | bad => rw [hp] at h; simp at h
    | more =>
      rw [hp] at h
      have first : k = 0 ∧ seenOf method bytes = some seen := by
        cases hseen : seenOf method bytes with
        | none => rw [hseen] at h; simp at h
        | some s =>
          rw [hseen] at h
          cases k with
          | zero => simpa using h
          | succ k => simp at h
      obtain ⟨rfl, hseen⟩ := first
      cases hp' : parseResponse method (bytes ++ more) with
      | more =>
        obtain ⟨grown, hg, same, starts⟩ := seenOf_append more hseen
        exact .inl ⟨grown, by simp [hg], same, starts⟩
      | bad => exact .inr (by simp)
      | done response rest =>
        obtain ⟨same, starts⟩ := seenOf_done hseen hp'
        exact .inl ⟨.complete response, rfl, same, starts⟩

/-- Requests that arrive later do not change what is read of the bytes sent so far, if all of those
bytes are responses, or the start of one. -/
theorem seenAll_more {methods : List Bytes} (extra : List Bytes) {bytes : Bytes}
    (h : none ∉ responses methods bytes) :
    seenAll (methods ++ extra) bytes = seenAll methods bytes := by
  induction methods generalizing bytes with
  | nil =>
    have empty : bytes = [] := by
      by_cases empty : bytes = []
      · exact empty
      · simp [responses, empty] at h
    subst empty
    rw [List.nil_append, seenAll_nil, seenAll_nil]
  | cons method methods ih =>
    simp only [List.cons_append, seenAll, responses] at h ⊢
    cases hp : parseResponse method bytes with
    | more => rfl
    | bad => rfl
    | done response rest =>
      rw [hp] at h
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      simp only
      rw [ih h]

/-- Bytes that are not a response come last: nothing after them is read. -/
theorem responses_none_last {methods : List Bytes} {bytes : Bytes}
    {before after : List (Option Response)}
    (h : responses methods bytes = before ++ none :: after) : after = [] := by
  induction methods generalizing bytes before with
  | nil =>
    simp only [responses] at h
    split at h
    · cases before <;> cases h
    · cases before with
      | nil => simpa using h.symm
      | cons _ before => cases before <;> simp at h
  | cons method methods ih =>
    simp only [responses] at h
    cases hp : parseResponse method bytes with
    | more => rw [hp] at h; cases before <;> cases h
    | bad =>
      rw [hp] at h
      cases before with
      | nil => simpa using h.symm
      | cons _ before => cases before <;> simp at h
    | done response rest =>
      rw [hp] at h
      cases before with
      | nil => simp at h
      | cons first before =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih h.2

/-! ## Without the parts -/

theorem newPartsFrom_nil_cons (c : Conn) (position : Nat) (seen : Seen) (new : List Seen) :
    newPartsFrom c position [] (seen :: new) =
      partsOf ⟨c, position⟩ none seen ++ newPartsFrom c (position + 1) [] new := rfl

/-- The responses that are read for the first time and are complete. -/
theorem wholeOf_newPartsFrom_fresh (c : Conn) (position : Nat) (methods : List Bytes)
    (bytes : Bytes) :
    wholeOf (newPartsFrom c position [] (seenAll methods bytes)) =
      ((responses methods bytes).filterMap id).mapIdx fun j response =>
        .resp ⟨c, position + j⟩ response := by
  induction methods generalizing bytes position with
  | nil =>
    simp only [seenAll, responses]
    split <;> rfl
  | cons method methods ih =>
    simp only [seenAll, responses]
    cases hp : parseResponse method bytes with
    | done response rest =>
      have := ih (position + 1) rest
      simp only [Nat.add_assoc, Nat.add_comm 1] at this
      simp only [newPartsFrom_nil_cons, wholeOf_append, wholeOf_partsOf, this]
      simp [Seen.complete, Seen.response, Response.head]
    | bad => rfl
    | more =>
      cases hseen : seenOf method bytes with
      | none => rfl
      | some seen =>
        simp only [Option.toList, newPartsFrom_nil_cons, wholeOf_append, wholeOf_partsOf,
          seenOf_ended hseen]
        rfl

/-- Without the parts, the events of what is read of a connection are the responses that the new
bytes complete. -/
theorem wholeOf_newPartsFrom_seenAll (c : Conn) (position : Nat) (methods : List Bytes)
    (bytes more : Bytes) (h : none ∉ responses methods bytes) :
    wholeOf (newPartsFrom c position (seenAll methods bytes) (seenAll methods (bytes ++ more))) =
      (((responses methods (bytes ++ more)).drop (responses methods bytes).length).filterMap
        id).mapIdx fun j response =>
          .resp ⟨c, position + (responses methods bytes).length + j⟩ response := by
  induction methods generalizing bytes position with
  | nil =>
    have empty : bytes = [] := by
      by_cases empty : bytes = []
      · exact empty
      · simp [responses, empty] at h
    subst empty
    simp only [seenAll, responses, List.nil_append, ↓reduceIte, List.length_nil, List.drop_zero]
    split <;> rfl
  | cons method methods ih =>
    simp only [seenAll, responses] at h ⊢
    cases hp : parseResponse method bytes with
    | done response rest =>
      rw [hp] at h
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      have := ih (position + 1) rest h
      simp only [Nat.add_assoc, Nat.add_comm 1] at this
      simp only [(parseResponse_stable method).done more hp, newPartsFrom_cons_same,
        List.length_cons, List.drop_succ_cons, this]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    | bad => rw [hp] at h; simp at h
    | more =>
      simp only [List.length_nil, List.drop_zero, Nat.add_zero]
      have old : ∀ seen ∈ (seenOf method bytes).toList, seen.ended = false := by
        intro seen mem
        exact seenOf_ended (Option.mem_toList.1 mem)
      cases hp' : parseResponse method (bytes ++ more) with
      | more =>
        cases hseen : seenOf method (bytes ++ more) with
        | none => cases (seenOf method bytes).toList <;> rfl
        | some seen =>
          simp only [Option.toList, newPartsFrom, wholeOf_append, wholeOf_partsOf,
            seenOf_ended hseen]
          rfl
      | bad => cases (seenOf method bytes).toList <;> rfl
      | done response rest =>
        have fresh := wholeOf_newPartsFrom_fresh c (position + 1) methods rest
        simp only [Nat.add_assoc, Nat.add_comm 1] at fresh
        have first : ((seenOf method bytes).toList.head?.map Seen.ended).getD false = false := by
          cases hseen : seenOf method bytes with
          | none => rfl
          | some seen => simp [seenOf_ended hseen]
        have tail : (seenOf method bytes).toList.tail = [] := by
          cases seenOf method bytes <;> rfl
        simp only [newPartsFrom, wholeOf_append, wholeOf_partsOf, first, tail, fresh]
        simp [Seen.complete, Seen.response, Response.head]

/-- The events of `httpOf` for what is sent: the responses, and then the `junk`, if there is
one. -/
theorem resps_append_junk (c : Conn) (n : Nat) (l : List (Option Response))
    (last : ∀ before after, l = before ++ none :: after → after = []) :
    ((l.filterMap id).mapIdx fun j response => Event.resp ⟨c, n + j⟩ response) ++
      (l.mapIdx fun j m => outEvent c (n + j) m).filter Event.isJunk =
    l.mapIdx fun j m => outEvent c (n + j) m := by
  induction l generalizing n with
  | nil => rfl
  | cons m l ih =>
    cases m with
    | none =>
      obtain rfl := last [] l rfl
      rfl
    | some response =>
      have := ih (n + 1) fun before after e => last (some response :: before) after (by rw [e]; rfl)
      simp only [Nat.add_assoc, Nat.add_comm 1] at this
      rw [List.filterMap_cons_some (f := id) (a := some response) (b := response) rfl,
        List.mapIdx_cons, List.mapIdx_cons,
        List.filter_cons_of_neg (by simp [outEvent, Event.isJunk]), List.cons_append, this]
      rfl

theorem seenOn_send (c : Conn) (history : List NetEvent) (d : Bytes) :
    seenOn c (history ++ [.send c d]) =
      seenAll ((requestsOn c history).map methodOf) (sent c history ++ d) := by
  unfold seenOn
  rw [show requestsOn c (history ++ [.send c d]) = requestsOn c history by
      simp [requestsOn, received_append, received],
    show sent c (history ++ [.send c d]) = sent c history ++ d by simp [sent_append, sent]]

theorem responsesOn_send_eq (c : Conn) (history : List NetEvent) (d : Bytes) :
    responsesOn c (history ++ [.send c d]) =
      responses ((requestsOn c history).map methodOf) (sent c history ++ d) := by
  unfold responsesOn
  rw [show requestsOn c (history ++ [.send c d]) = requestsOn c history by
      simp [requestsOn, received_append, received],
    show sent c (history ++ [.send c d]) = sent c history ++ d by simp [sent_append, sent]]

/-- Without the parts, the events of a network event are those of `httpOf`. -/
theorem wholeOf_streamAt (history : List NetEvent) (e : NetEvent) :
    wholeOf (streamAt history e) = eventsAt history e := by
  cases e with
  | send c d =>
    simp only [streamAt]
    by_cases hj : SentJunk c history
    · rw [ite_eq_left hj]
      simp [eventsAt, hj, wholeOf]
    · obtain ⟨l, hl⟩ := responsesOn_send c history d
      have hl' := hl
      rw [responsesOn_send_eq] at hl'
      rw [ite_eq_right hj, wholeOf_append, wholeOf_whole, eventsAt_send hl, ite_eq_right hj,
        newParts_eq, seenOn_send, show seenOn c history =
          seenAll ((requestsOn c history).map methodOf) (sent c history) from rfl,
        wholeOf_newPartsFrom_seenAll c 0 _ _ d (SentJunk.all hj), hl']
      simp only [Nat.zero_add]
      rw [show responses ((requestsOn c history).map methodOf) (sent c history) =
        responsesOn c history from rfl, List.drop_left]
      refine resps_append_junk c _ l fun before after e => ?_
      exact responses_none_last (before := responsesOn c history ++ before)
        (by rw [hl', e, List.append_assoc])
  | accept c => simp [streamAt, wholeOf_whole]
  | recv c d => simp [streamAt, wholeOf_whole]
  | close c => simp [streamAt, wholeOf_whole]

/-- Without the parts, the history with parts is the history of whole messages. -/
theorem wholeOf_streamOf (history : List NetEvent) : wholeOf (streamOf history) = httpOf history := by
  induction history using snocInduction with
  | nil => rfl
  | snoc history e ih => rw [streamOf_snoc, httpOf_snoc, wholeOf_append, ih, wholeOf_streamAt]

end Wandler
