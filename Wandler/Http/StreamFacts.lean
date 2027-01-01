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

variable {limits : Limits}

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
    streamFrom limits past (history ++ more) =
      streamFrom limits past history ++ streamFrom limits (past ++ history) more := by
  induction history generalizing past with
  | nil => simp [streamFrom]
  | cons e history ih => simp [streamFrom, ih, List.append_assoc]

theorem streamOf_snoc (history : List NetEvent) (e : NetEvent) :
    streamOf limits (history ++ [e]) = streamOf limits history ++ streamAt limits history e := by
  simp [streamOf, streamFrom_append, streamFrom]

/-! ## The events of one response -/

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
    newPartsFrom c position (seen :: old) (seen :: new) =
      newPartsFrom c (position + 1) old new := by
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

theorem arrivedBody_append (kind : BodyKind) (bytes more : Bytes) :
    arrivedBody kind bytes <+: arrivedBody kind (bytes ++ more) := by
  cases kind with
  | length n =>
    rw [arrivedBody, arrivedBody, List.take_append]
    exact List.prefix_append _ _
  | chunked => exact (readParts_append bytes more).1

/-- All the content of a body has arrived when the body is whole. -/
theorem arrivedBody_done {kind : BodyKind} {bytes content rest : Bytes}
    (h : readResponseBody kind bytes = .done content rest) : arrivedBody kind bytes = content := by
  cases kind with
  | length n =>
    obtain ⟨rfl, rfl⟩ := readLength_iff.1 h
    simp [arrivedBody]
  | chunked =>
    rw [readResponseBody] at h
    split at h
    · cases h
    · cases h
    · next hp => cases h; rw [arrivedBody, hp]

theorem seenOf_ended {question : Question} {bytes : Bytes} {seen : Seen}
    (h : seenOf question bytes = some seen) : seen.ended = false := by
  unfold seenOf at h
  split at h
  · cases h
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

/-- With more bytes, more is read of a response that is being sent: the same head, and content
that starts with the content read before. -/
theorem seenOf_append {question : Question} {bytes : Bytes} {seen : Seen} (more : Bytes)
    (h : seenOf question bytes = some seen) :
    ∃ grown, seenOf question (bytes ++ more) = some grown ∧ grown.head = seen.head ∧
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
theorem seenOf_done {question : Question} {bytes more rest : Bytes} {seen : Seen}
    {response : Response} (h : seenOf question bytes = some seen)
    (done : parseResponse question (bytes ++ more) = .done response rest) :
    response.head = seen.head ∧ seen.content <+: response.body := by
  unfold parseResponse at done
  cases hp : parse none (readResponseHead question) readResponseBody (bytes ++ more) with
  | more => rw [hp] at done; cases done
  | bad _ => rw [hp] at done; cases done
  | done a rest' =>
    obtain ⟨v, body⟩ := a
    rw [hp] at done
    simp only [Parse.done.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    obtain ⟨head, after, kind, hs, -, hf, hg⟩ := parse_done_iff.1 hp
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
      show arrivedBody kind arrived <+: body
      rw [← arrivedBody_done hg]
      exact arrivedBody_append kind arrived more

/-! ### After `100 Continue` -/

theorem parseAnswer_eq (question : Question) (expects : Bool) (bytes : Bytes) :
    parseAnswer question expects bytes = parseResponse question (afterContinue expects bytes) := by
  unfold parseAnswer afterContinue
  split <;> rfl

/-- What is skipped is skipped also when more bytes arrive, once the response has its head. -/
theorem afterContinue_append {question : Question} {bytes : Bytes} {expects : Bool} {seen : Seen}
    (more : Bytes) (h : seenOf question (afterContinue expects bytes) = some seen) :
    afterContinue expects (bytes ++ more) = afterContinue expects bytes ++ more := by
  unfold afterContinue at h ⊢
  by_cases skip : expects ∧ continueResponse <+: bytes
  · rw [ite_eq_left skip, ite_eq_left ⟨skip.1, skip.2.trans (List.prefix_append _ _)⟩,
      List.drop_append_of_le_length skip.2.length_le]
  · rw [ite_eq_right skip, ite_eq_right]
    rintro ⟨e, long⟩
    rw [ite_eq_right skip] at h
    rcases List.prefix_or_prefix_of_prefix long (List.prefix_append bytes more) with h' | h'
    · exact skip ⟨e, h'⟩
    · have part : bytes ≠ continueResponse := by
        rintro rfl; exact skip ⟨e, List.prefix_refl _⟩
      unfold seenOf at h
      rw [splitHead_partContinue h' part] at h
      cases h

/-- `seenOf_append`, for a response that may come after `100 Continue`. -/
theorem seenOf_append_answer {question : Question} {bytes : Bytes} {expects : Bool} {seen : Seen}
    (more : Bytes) (h : seenOf question (afterContinue expects bytes) = some seen) :
    ∃ grown, seenOf question (afterContinue expects (bytes ++ more)) = some grown ∧
      grown.head = seen.head ∧ seen.content <+: grown.content := by
  rw [afterContinue_append more h]
  exact seenOf_append more h

/-- `seenOf_done`, for a response that may come after `100 Continue`. -/
theorem seenOf_done_answer {question : Question} {bytes more rest : Bytes} {expects : Bool}
    {seen : Seen} {response : Response} (h : seenOf question (afterContinue expects bytes) = some seen)
    (done : parseAnswer question expects (bytes ++ more) = .done response rest) :
    response.head = seen.head ∧ seen.content <+: response.body := by
  rw [parseAnswer_eq, afterContinue_append more h] at done
  exact seenOf_done h done

/-! ### All the responses of a connection -/

theorem seenAll_nil (ts : List Turn) : seenAll ts [] = [] := by
  rcases ts with _ | ⟨_ | _, ts⟩ <;>
    simp [seenAll, parseAnswer_nil, afterContinue, seenOf, splitHead]

/-- With more bytes, what was read of the `k`-th response is still read, and more: unless the bytes
are now no response. -/
theorem seenAll_grows (ts : List Turn) (bytes more : Bytes) (k : Nat) {seen : Seen}
    (h : (seenAll ts bytes)[k]? = some seen) :
    (∃ grown, (seenAll ts (bytes ++ more))[k]? = some grown ∧ grown.head = seen.head ∧
      seen.content <+: grown.content) ∨
    none ∈ responses ts (bytes ++ more) := by
  induction ts generalizing bytes k with
  | nil => simp [seenAll] at h
  | cons turn ts ih =>
  cases turn with
  | waits => simp [seenAll] at h
  | answer question expects =>
    simp only [seenAll, responses] at h ⊢
    cases hp : parseAnswer question expects bytes with
    | done response rest =>
      rw [hp] at h
      rw [(parseAnswer_stable question expects).done more hp]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact .inl ⟨_, rfl, rfl, List.prefix_refl _⟩
      | succ k =>
        rcases ih rest k (by simpa using h) with grows | junk
        · exact .inl (by simpa using grows)
        · exact .inr (List.mem_cons_of_mem _ junk)
    | bad _ => rw [hp] at h; simp at h
    | more =>
      rw [hp] at h
      have first : k = 0 ∧ seenOf question (afterContinue expects bytes) = some seen := by
        cases hseen : seenOf question (afterContinue expects bytes) with
        | none => rw [hseen] at h; simp at h
        | some s =>
          rw [hseen] at h
          cases k with
          | zero => simpa using h
          | succ k => simp at h
      obtain ⟨rfl, hseen⟩ := first
      cases hp' : parseAnswer question expects (bytes ++ more) with
      | more =>
        obtain ⟨grown, hg, same, starts⟩ := seenOf_append_answer more hseen
        exact .inl ⟨grown, by simp [hg], same, starts⟩
      | bad _ => exact .inr (by simp)
      | done response rest =>
        obtain ⟨same, starts⟩ := seenOf_done_answer hseen hp'
        exact .inl ⟨.complete response, rfl, same, starts⟩

theorem seenAll_wait {buf bytes : Bytes} (expects : expectsContinue limits buf = true)
    (h : bytes <+: continueResponse) : seenAll (turns limits buf) bytes = [] := by
  have none (question : Question) : seenOf question (afterContinue true bytes) = none := by
    by_cases whole : bytes = continueResponse
    · rw [whole, afterContinue, ite_eq_left ⟨rfl, List.prefix_refl _⟩, List.drop_length]; rfl
    · rw [afterContinue, ite_eq_right fun h' => whole (h.eq_of_length_le h'.2.length_le), seenOf,
        splitHead_partContinue h whole]
  cases hp : parseRequest limits buf with
  | more => rw [turns_more hp, expects]; rfl
  | bad why => rw [turns_bad hp, expects, seenAll, parseAnswer_wait _ h]; simp [none]
  | done r rest => rw [turns_done hp, expects, seenAll, parseAnswer_wait _ h]; simp [none]

/-- Bytes that arrive later do not change what is read of the bytes sent so far, if all of those
bytes are responses, or the start of one. -/
theorem seenAll_recv {rs ss : Bytes} (d : Bytes) (all : none ∉ responses (turns limits rs) ss) :
    seenAll (turns limits (rs ++ d)) ss = seenAll (turns limits rs) ss := by
  generalize hn : rs.length = n
  induction n using Nat.strongRecOn generalizing rs ss with
  | _ n ih =>
    cases hp : parseRequest limits rs with
    | more =>
      rw [turns_more hp] at all ⊢
      cases he : expectsContinue limits rs with
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte, responses] at all ⊢
        have hss : ss = [] := by
          refine Classical.byContradiction fun hss => all ?_
          simp [hss]
        rw [hss, seenAll_nil]; rfl
      | true =>
        simp only [he, ↓reduceIte, responses] at all ⊢
        have hss : ss <+: continueResponse := by
          refine Classical.byContradiction fun hss => all ?_
          simp [hss]
        rw [seenAll_wait (expectsContinue_append d he) hss]; rfl
    | bad why =>
      rw [turns_bad hp, turns_bad (parseRequest_stable.bad d hp),
        expectsContinue_decided d (by rw [hp]; simp)]
    | done r rest =>
      rw [turns_done hp] at all ⊢
      rw [turns_done (parseRequest_stable.done d hp),
        expectsContinue_decided d (by rw [hp]; simp)]
      simp only [responses] at all
      simp only [seenAll]
      cases ha : parseAnswer (questionOf (.ok r)) (expectsContinue limits rs) ss with
      | more => rfl
      | bad _ => rfl
      | done v ss' =>
        rw [ha] at all
        simp only [List.mem_cons, reduceCtorEq, false_or] at all ⊢
        rw [ih _ (hn ▸ parseRequest_stable.lt hp) all rfl]

/-- Bytes that are not a response come last: nothing after them is read. -/
theorem responses_none_last {ts : List Turn} {bytes : Bytes}
    {before after : List (Option Response)}
    (h : responses ts bytes = before ++ none :: after) : after = [] := by
  induction ts generalizing bytes before with
  | nil =>
    simp only [responses] at h
    split at h
    · cases before <;> cases h
    · cases before with
      | nil => simpa using h.symm
      | cons _ before => cases before <;> simp at h
  | cons turn ts ih =>
  cases turn with
  | waits =>
    simp only [responses] at h
    split at h
    · cases before <;> cases h
    · cases before with
      | nil => simpa using h.symm
      | cons _ before => cases before <;> simp at h
  | answer question expects =>
    simp only [responses] at h
    cases hp : parseAnswer question expects bytes with
    | more => rw [hp] at h; cases before <;> cases h
    | bad _ =>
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
theorem wholeOf_newPartsFrom_fresh (c : Conn) (position : Nat) (ts : List Turn)
    (bytes : Bytes) :
    wholeOf (newPartsFrom c position [] (seenAll ts bytes)) =
      ((responses ts bytes).filterMap id).mapIdx fun j response =>
        .resp ⟨c, position + j⟩ response := by
  induction ts generalizing bytes position with
  | nil =>
    simp only [seenAll, responses]
    split <;> rfl
  | cons turn ts ih =>
  cases turn with
  | waits => simp only [seenAll, responses]; split <;> rfl
  | answer question expects =>
    simp only [seenAll, responses]
    cases hp : parseAnswer question expects bytes with
    | done response rest =>
      have := ih (position + 1) rest
      simp only [Nat.add_assoc, Nat.add_comm 1] at this
      simp only [newPartsFrom_nil_cons, wholeOf_append, wholeOf_partsOf, this]
      simp [Seen.complete, Seen.response, Response.head]
    | bad _ => rfl
    | more =>
      cases hseen : seenOf question (afterContinue expects bytes) with
      | none => rfl
      | some seen =>
        simp only [Option.toList, newPartsFrom_nil_cons, wholeOf_append, wholeOf_partsOf,
          seenOf_ended hseen]
        rfl

/-- Without the parts, the events of what is read of a connection are the responses that the new
bytes complete. -/
theorem wholeOf_newPartsFrom_seenAll (c : Conn) (position : Nat) (ts : List Turn)
    (bytes more : Bytes) (h : none ∉ responses ts bytes) :
    wholeOf (newPartsFrom c position (seenAll ts bytes) (seenAll ts (bytes ++ more))) =
      (((responses ts (bytes ++ more)).drop (responses ts bytes).length).filterMap
        id).mapIdx fun j response =>
          .resp ⟨c, position + (responses ts bytes).length + j⟩ response := by
  induction ts generalizing bytes position with
  | nil =>
    have empty : bytes = [] := by
      by_cases empty : bytes = []
      · exact empty
      · simp [responses, empty] at h
    subst empty
    simp only [seenAll, responses, List.nil_append, ↓reduceIte, List.length_nil, List.drop_zero]
    split <;> rfl
  | cons turn ts ih =>
  cases turn with
  | waits =>
    have start : bytes <+: continueResponse := by
      refine Classical.byContradiction fun other => h ?_
      simp [responses, other]
    simp only [seenAll, responses, ite_eq_left start, List.length_nil, List.drop_zero]
    split <;> rfl
  | answer question expects =>
    simp only [seenAll, responses] at h ⊢
    cases hp : parseAnswer question expects bytes with
    | done response rest =>
      rw [hp] at h
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      have := ih (position + 1) rest h
      simp only [Nat.add_assoc, Nat.add_comm 1] at this
      simp only [(parseAnswer_stable question expects).done more hp, newPartsFrom_cons_same,
        List.length_cons, List.drop_succ_cons, this]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    | bad _ => rw [hp] at h; simp at h
    | more =>
      simp only [List.length_nil, List.drop_zero, Nat.add_zero]
      have old : ∀ seen ∈ (seenOf question (afterContinue expects bytes)).toList,
          seen.ended = false := by
        intro seen mem
        exact seenOf_ended (Option.mem_toList.1 mem)
      cases hp' : parseAnswer question expects (bytes ++ more) with
      | more =>
        cases hseen : seenOf question (afterContinue expects (bytes ++ more)) with
        | none => cases (seenOf question (afterContinue expects bytes)).toList <;> rfl
        | some seen =>
          simp only [Option.toList, newPartsFrom, wholeOf_append, wholeOf_partsOf,
            seenOf_ended hseen]
          rfl
      | bad _ => cases (seenOf question (afterContinue expects bytes)).toList <;> rfl
      | done response rest =>
        have fresh := wholeOf_newPartsFrom_fresh c (position + 1) ts rest
        simp only [Nat.add_assoc, Nat.add_comm 1] at fresh
        have first : ((seenOf question (afterContinue expects bytes)).toList.head?.map
            Seen.ended).getD false = false := by
          cases hseen : seenOf question (afterContinue expects bytes) with
          | none => rfl
          | some seen => simp [seenOf_ended hseen]
        have tail : (seenOf question (afterContinue expects bytes)).toList.tail = [] := by
          cases seenOf question (afterContinue expects bytes) <;> rfl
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
    seenOn limits c (history ++ [.send c d]) =
      seenAll (turns limits (received c history)) (sent c history ++ d) := by
  unfold seenOn
  rw [show received c (history ++ [.send c d]) = received c history by
      simp [received_append, received],
    show sent c (history ++ [.send c d]) = sent c history ++ d by simp [sent_append, sent]]

theorem responsesOn_send_eq (c : Conn) (history : List NetEvent) (d : Bytes) :
    responsesOn limits c (history ++ [.send c d]) =
      responses (turns limits (received c history)) (sent c history ++ d) := by
  unfold responsesOn
  rw [show received c (history ++ [.send c d]) = received c history by
      simp [received_append, received],
    show sent c (history ++ [.send c d]) = sent c history ++ d by simp [sent_append, sent]]

/-- Without the parts, the events of a network event are those of `httpOf`. -/
theorem wholeOf_streamAt (history : List NetEvent) (e : NetEvent) :
    wholeOf (streamAt limits history e) = eventsAt limits history e := by
  cases e with
  | send c d =>
    simp only [streamAt]
    by_cases hj : SentJunk limits c history
    · rw [ite_eq_left hj]
      simp [eventsAt, hj, wholeOf]
    · obtain ⟨l, hl⟩ := responsesOn_send limits c history d
      have hl' := hl
      rw [responsesOn_send_eq] at hl'
      rw [ite_eq_right hj, wholeOf_append, wholeOf_whole, eventsAt_send hl, ite_eq_right hj,
        newParts_eq, seenOn_send, show seenOn limits c history =
          seenAll (turns limits (received c history)) (sent c history) from rfl,
        wholeOf_newPartsFrom_seenAll c 0 _ _ d (SentJunk.all hj), hl']
      simp only [Nat.zero_add]
      rw [show responses (turns limits (received c history)) (sent c history) =
        responsesOn limits c history from rfl, List.drop_left]
      refine resps_append_junk c _ l fun before after e => ?_
      exact responses_none_last (before := responsesOn limits c history ++ before)
        (by rw [hl', e, List.append_assoc])
  | accept c => simp [streamAt, wholeOf_whole]
  | recv c d => simp [streamAt, wholeOf_whole]
  | close c => simp [streamAt, wholeOf_whole]

/-- Without the parts, the history with parts is the history of whole messages. -/
theorem wholeOf_streamOf (limits : Limits) (history : List NetEvent) :
    wholeOf (streamOf limits history) = httpOf limits history := by
  induction history using snocInduction with
  | nil => rfl
  | snoc history e ih => rw [streamOf_snoc, httpOf_snoc, wholeOf_append, ih, wholeOf_streamAt]

/-! ## What the history shows of a response -/

theorem seenOn_other {c : Conn} {history : List NetEvent} {e : NetEvent}
    (hr : received c (history ++ [e]) = received c history)
    (hs : sent c (history ++ [e]) = sent c history) :
    seenOn limits c (history ++ [e]) = seenOn limits c history := by
  simp [seenOn, hr, hs]

theorem seenOn_recv {c : Conn} {history : List NetEvent} (c' : Conn) (d : Bytes)
    (all : none ∉ responsesOn limits c history) :
    seenOn limits c (history ++ [.recv c' d]) = seenOn limits c history := by
  by_cases hc : c' = c
  · subst hc
    unfold seenOn
    rw [show sent c' (history ++ [.recv c' d]) = sent c' history by simp [sent_append, sent],
      show received c' (history ++ [.recv c' d]) = received c' history ++ d by
        simp [received_append, received]]
    exact seenAll_recv d all
  · exact seenOn_other (by simp [received_append, received, hc]) (by simp [sent_append, sent])

theorem seenOn_nil (c : Conn) : seenOn limits c [] = [] := by
  unfold seenOn
  exact seenAll_nil _

/-- What the history with parts shows of the `k`-th response of a connection is what is read of that
response off the bytes: its head if the head is whole, and the content that has arrived. This holds
until the server sends what it may not send. -/
theorem seen_streamOf (c : Conn) (history : List NetEvent) (hj : ¬ SentJunk limits c history)
    (k : Nat) :
    headOf (streamOf limits history) ⟨c, k⟩ = (seenOn limits c history)[k]?.map Seen.head ∧
      shownOf (streamOf limits history) ⟨c, k⟩ =
        ((seenOn limits c history)[k]?.map Seen.content).getD [] := by
  induction history using snocInduction with
  | nil => simp [seenOn_nil, streamOf, streamFrom, headOf, shownOf]
  | snoc history e ih =>
    have hjh : ¬ SentJunk limits c history := fun hh => hj ((sentJunk_snoc c history e).2 (.inl hh))
    obtain ⟨ihHead, ihShown⟩ := ih hjh
    rw [streamOf_snoc, headOf_append, shownOf_append, ihHead, ihShown]
    -- an event that reads nothing more of the responses on `c`
    have other : seenOn limits c (history ++ [e]) = seenOn limits c history →
        headOf (streamAt limits history e) ⟨c, k⟩ = none →
        shownOf (streamAt limits history e) ⟨c, k⟩ = [] →
        ((seenOn limits c history)[k]?.map Seen.head).or
              (headOf (streamAt limits history e) ⟨c, k⟩) =
            (seenOn limits c (history ++ [e]))[k]?.map Seen.head ∧
          ((seenOn limits c history)[k]?.map Seen.content).getD [] ++
              shownOf (streamAt limits history e) ⟨c, k⟩ =
            ((seenOn limits c (history ++ [e]))[k]?.map Seen.content).getD [] := by
      intro same noHead noContent
      rw [same, noHead, noContent]
      simp
    cases e with
    | accept c' =>
      exact other (seenOn_other (by simp [received_append, received])
        (by simp [sent_append, sent])) (headOf_whole _ _) (shownOf_whole _ _)
    | close c' =>
      exact other (seenOn_other (by simp [received_append, received])
        (by simp [sent_append, sent])) (headOf_whole _ _) (shownOf_whole _ _)
    | recv c' d =>
      exact other (seenOn_recv c' d (SentJunk.all hjh)) (headOf_whole _ _) (shownOf_whole _ _)
    | send c' d =>
      by_cases hc : c' = c
      · subst hc
        have noJunk : none ∉ responses (turns limits (received c' history))
            (sent c' history ++ d) := by
          rw [← responsesOn_send_eq]
          exact SentJunk.all hj
        simp only [streamAt]
        rw [ite_eq_right hjh, headOf_append, shownOf_append, headOf_whole, shownOf_whole,
          newParts_eq]
        have head := headOf_newPartsFrom c' 0 k (seenOn limits c' history)
          (seenOn limits c' (history ++ [.send c' d]))
        have content := shownOf_newPartsFrom c' 0 k (seenOn limits c' history)
          (seenOn limits c' (history ++ [.send c' d]))
        rw [Nat.zero_add] at head content
        rw [head, content]
        cases hold : (seenOn limits c' history)[k]? with
        | none => simp
        | some seen =>
          have grows := seenAll_grows _ _ d k hold
          rw [← seenOn_send] at grows
          rcases grows with ⟨grown, hg, same, starts⟩ | junk
          · rw [hg]
            simp only [Option.map_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
              Option.or_none, Option.getD_some, List.append_nil, same, true_and]
            exact (List.prefix_iff_eq_append.1 starts)
          · exact absurd junk noJunk
      · refine other (seenOn_other (by simp [received_append, received])
          (by simp [sent_append, sent, hc])) ?_ ?_
        · simp only [streamAt]
          split
          · rfl
          · rw [headOf_append, headOf_whole, newParts_eq,
              headOf_newPartsFrom_conn (i := ⟨c, k⟩) (fun h => hc h.symm)]
            rfl
        · simp only [streamAt]
          split
          · rfl
          · rw [shownOf_append, shownOf_whole, newParts_eq,
              shownOf_newPartsFrom_conn (i := ⟨c, k⟩) (fun h => hc h.symm)]
            rfl

/-! ## A complete response is its parts -/

/-- With more bytes, what is read of the `k`-th response has the same head, and content that starts
with the content read before. -/
theorem seenAll_agree (ts : List Turn) (bytes more : Bytes) (k : Nat) {seen grown : Seen}
    (h : (seenAll ts bytes)[k]? = some seen)
    (h' : (seenAll ts (bytes ++ more))[k]? = some grown) :
    grown.head = seen.head ∧ seen.content <+: grown.content := by
  induction ts generalizing bytes k with
  | nil => simp [seenAll] at h
  | cons turn ts ih =>
  cases turn with
  | waits => simp [seenAll] at h
  | answer question expects =>
    simp only [seenAll] at h h'
    cases hp : parseAnswer question expects bytes with
    | done response rest =>
      rw [hp] at h
      rw [(parseAnswer_stable question expects).done more hp] at h'
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'
        subst h h'
        exact ⟨rfl, List.prefix_refl _⟩
      | succ k => exact ih rest k (by simpa using h) (by simpa using h')
    | bad _ => rw [hp] at h; simp at h
    | more =>
      rw [hp] at h
      have first : k = 0 ∧ seenOf question (afterContinue expects bytes) = some seen := by
        cases hseen : seenOf question (afterContinue expects bytes) with
        | none => rw [hseen] at h; simp at h
        | some s =>
          rw [hseen] at h
          cases k with
          | zero => simpa using h
          | succ k => simp at h
      obtain ⟨rfl, hseen⟩ := first
      cases hp' : parseAnswer question expects (bytes ++ more) with
      | more =>
        rw [hp'] at h'
        obtain ⟨grown', hg, same, starts⟩ := seenOf_append_answer more hseen
        rw [hg] at h'
        simp only [Option.toList, List.getElem?_cons_zero, Option.some.injEq] at h'
        subst h'
        exact ⟨same, starts⟩
      | bad _ => rw [hp'] at h'; simp at h'
      | done response rest =>
        rw [hp'] at h'
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
        subst h'
        exact seenOf_done_answer hseen hp'

/-- The events of one response before it is complete: its head and its content. -/
def partsBefore (i : ReqId) (old : Option Seen) (new : Seen) : List StreamEvent :=
  (if old.isNone then [.head i new.head] else []) ++
    (if ((old.map Seen.content).getD []).length < new.content.length then
      [.data i (new.content.drop ((old.map Seen.content).getD []).length)] else [])

theorem partsOf_eq (i : ReqId) (old : Option Seen) (new : Seen) :
    partsOf i old new = partsBefore i old new ++
      (if new.ended && !(old.map Seen.ended).getD false then [.whole (.resp i new.response)]
        else []) := rfl

theorem partsBefore_not_whole (i : ReqId) (old : Option Seen) (new : Seen) :
    ∀ part ∈ partsBefore i old new, ∀ event, part ≠ .whole event := by
  intro part mem event
  unfold partsBefore at mem
  rcases List.mem_append.1 mem with mem | mem
  · split at mem
    · rw [List.mem_singleton.1 mem]; simp
    · cases mem
  · split at mem
    · rw [List.mem_singleton.1 mem]; simp
    · cases mem

theorem headOf_partsBefore (i : ReqId) (old : Option Seen) (new : Seen) :
    headOf (partsBefore i old new) i = if old.isNone then some new.head else none := by
  have := headOf_partsOf i old new
  rw [partsOf_eq, headOf_append] at this
  rw [← this]
  split <;> simp [headOf]

theorem shownOf_partsBefore (i : ReqId) (old : Option Seen) (new : Seen) :
    shownOf (partsBefore i old new) i =
      new.content.drop ((old.map Seen.content).getD []).length := by
  have := shownOf_partsOf i old new
  rw [partsOf_eq, shownOf_append] at this
  rw [← this]
  split <;> simp [shownOf]

/-- In a list of parts and then one whole event, a whole event is that one. -/
theorem whole_after_parts {parts before after : List StreamEvent} {last event : Event}
    (noWhole : ∀ part ∈ parts, ∀ event, part ≠ .whole event)
    (h : parts ++ [.whole last] = before ++ .whole event :: after) :
    before = parts ∧ last = event := by
  induction parts generalizing before with
  | nil =>
    cases before with
    | nil => simp at h; exact ⟨rfl, h.1⟩
    | cons first before =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      cases before <;> simp at h
  | cons part parts ih =>
    cases before with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (noWhole part (by simp) event)
    | cons first before =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨same, rest⟩ := ih (fun p mem => noWhole p (by simp [mem])) h.2
      exact ⟨by rw [h.1, same], rest⟩

/-- Where a complete response is among the events of one response: last. -/
theorem resp_in_partsOf {j i : ReqId} {old : Option Seen} {new : Seen}
    {before after : List StreamEvent} {response : Response}
    (h : partsOf j old new = before ++ .whole (.resp i response) :: after) :
    i = j ∧ new.response = response ∧ before = partsBefore j old new := by
  rw [partsOf_eq] at h
  split at h
  · obtain ⟨same, last⟩ := whole_after_parts (partsBefore_not_whole j old new) h
    simp only [Event.resp.injEq] at last
    exact ⟨last.1.symm, last.2, same⟩
  · rw [List.append_nil] at h
    exact absurd rfl (partsBefore_not_whole j old new _ (by rw [h]; simp) (.resp i response))

/-- Where a complete response is among the events of a connection: after the head and the content
of the same response that these events add. -/
theorem resp_in_newPartsFrom {c : Conn} {position : Nat} {old new : List Seen}
    {before after : List StreamEvent} {i : ReqId} {response : Response}
    (h : newPartsFrom c position old new = before ++ .whole (.resp i response) :: after) :
    ∃ (k : Nat) (seen : Seen), i = ⟨c, position + k⟩ ∧ new[k]? = some seen ∧
      seen.response = response ∧
      headOf before i = (if old[k]?.isNone then some seen.head else none) ∧
      shownOf before i = seen.content.drop ((old[k]?.map Seen.content).getD []).length := by
  induction new generalizing old position before with
  | nil => cases before <;> cases h
  | cons seen new ih =>
    rw [newPartsFrom] at h
    -- the event is among those of the first response, or after them
    have cases : (∃ rest, partsOf ⟨c, position⟩ old.head? seen =
          before ++ .whole (.resp i response) :: rest) ∨
        ∃ later, before = partsOf ⟨c, position⟩ old.head? seen ++ later ∧
          newPartsFrom c (position + 1) old.tail new =
            later ++ .whole (.resp i response) :: after := by
      rcases List.append_eq_append_iff.1 h with ⟨later, hb, hr⟩ | ⟨tail, hb, hr⟩
      · exact .inr ⟨later, hb, hr⟩
      · cases tail with
        | nil => exact .inr ⟨[], by simpa using hb.symm, by simpa using hr.symm⟩
        | cons first tail =>
          simp only [List.cons_append, List.cons.injEq] at hr
          exact .inl ⟨tail, by rw [hb, hr.1]⟩
    rcases cases with ⟨rest, first⟩ | ⟨later, rfl, rest⟩
    · obtain ⟨rfl, same, rfl⟩ := resp_in_partsOf first
      refine ⟨0, seen, rfl, rfl, same, ?_, ?_⟩
      · rw [headOf_partsBefore]; cases old <;> rfl
      · rw [shownOf_partsBefore]; cases old <;> rfl
    · obtain ⟨k, seen', rfl, found, same, head, content⟩ := ih rest
      refine ⟨k + 1, seen', by simp; omega, by simpa using found, same, ?_, ?_⟩
      · rw [headOf_append, headOf_partsOf_ne (by simp; omega), head]
        cases old <;> simp
      · rw [shownOf_append, shownOf_partsOf_ne (by simp; omega), content]
        cases old <;> simp

theorem resp_mem_whole {events : List Event} {before after : List StreamEvent} {i : ReqId}
    {response : Response}
    (h : events.map StreamEvent.whole = before ++ .whole (.resp i response) :: after) :
    .resp i response ∈ events := by
  have : StreamEvent.whole (.resp i response) ∈ events.map StreamEvent.whole := by rw [h]; simp
  obtain ⟨event, mem, same⟩ := List.mem_map.1 this
  cases same
  exact mem

/-- The complete responses of one network event come after their parts. -/
theorem parts_agree_step (history : List NetEvent) (e : NetEvent) {before after : List StreamEvent}
    {i : ReqId} {response : Response}
    (h : streamAt limits history e = before ++ .whole (.resp i response) :: after) :
    headOf (streamOf limits history ++ before) i = some response.head ∧
      shownOf (streamOf limits history ++ before) i = response.body := by
  cases e with
  | accept c => cases before <;> cases h
  | close c => cases before <;> cases h
  | recv c d =>
    have mem := resp_mem_whole h
    simp only [eventsAt, newEvents, List.mem_mapIdx] at mem
    obtain ⟨k, _, same⟩ := mem
    revert same
    cases ((requestsOn limits c (history ++ [.recv c d])).drop
      (requestsOn limits c history).length)[k] <;> simp [inEvent]
  | send c d =>
    simp only [streamAt] at h
    by_cases hj : SentJunk limits c history
    · rw [ite_eq_left hj] at h
      cases before <;> cases h
    rw [ite_eq_right hj, newParts_eq] at h
    -- the response is not among the `junk`
    have inParts : ∃ rest, newPartsFrom c 0 (seenOn limits c history)
        (seenOn limits c (history ++ [.send c d])) =
          before ++ .whole (.resp i response) :: rest := by
      have notJunk : StreamEvent.whole (.resp i response) ∉
          ((eventsAt limits history (.send c d)).filter Event.isJunk).map StreamEvent.whole := by
        intro mem
        obtain ⟨event, mem, same⟩ := List.mem_map.1 mem
        cases same
        simp [Event.isJunk] at mem
      rcases List.append_eq_append_iff.1 h with ⟨later, hb, hr⟩ | ⟨tail, hb, hr⟩
      · exact absurd (by rw [hr]; simp) notJunk
      · cases tail with
        | nil =>
          rw [List.nil_append] at hr
          exact absurd (by rw [← hr]; simp) notJunk
        | cons first tail =>
          simp only [List.cons_append, List.cons.injEq] at hr
          exact ⟨tail, by rw [hb, hr.1]⟩
    obtain ⟨rest, inParts⟩ := inParts
    obtain ⟨k, seen, rfl, found, rfl, head, content⟩ := resp_in_newPartsFrom inParts
    rw [Nat.zero_add] at head content ⊢
    obtain ⟨shownHead, shownContent⟩ := seen_streamOf c history hj k
    rw [headOf_append, shownOf_append, shownHead, shownContent, head, content]
    cases hold : (seenOn limits c history)[k]? with
    | none => simp [Seen.response, Response.head]
    | some earlier =>
      rw [seenOn_send] at found
      obtain ⟨same, starts⟩ := seenAll_agree _ _ d k hold found
      simp only [Option.map_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        Option.or_none, Option.getD_some, ← same]
      exact ⟨rfl, List.prefix_iff_eq_append.1 starts⟩

/-- A complete response is its head and the content that left before it. -/
theorem parts_agree (history : List NetEvent) {before after : List StreamEvent} {i : ReqId}
    {response : Response}
    (h : streamOf limits history = before ++ .whole (.resp i response) :: after) :
    headOf before i = some response.head ∧ shownOf before i = response.body := by
  induction history using snocInduction generalizing before after with
  | nil => cases before <;> cases h
  | snoc history e ih =>
    rw [streamOf_snoc] at h
    rcases List.append_eq_append_iff.1 h with ⟨later, rfl, hr⟩ | ⟨tail, hb, hr⟩
    · exact parts_agree_step history e hr
    · cases tail with
      | nil =>
        have := parts_agree_step history e (before := []) (by simpa using hr.symm)
        rwa [List.append_nil, hb, List.append_nil] at this
      | cons first tail =>
        simp only [List.cons_append, List.cons.injEq] at hr
        exact ih (by rw [hb, hr.1])

/-! ## The parts are in order -/

theorem partsInOrderFrom_append (past stream more : List StreamEvent) :
    PartsInOrderFrom past (stream ++ more) ↔
      PartsInOrderFrom past stream ∧ PartsInOrderFrom (past ++ stream) more := by
  induction stream generalizing past with
  | nil => simp [PartsInOrderFrom]
  | cons event stream ih => simp [PartsInOrderFrom, ih, and_assoc]

theorem partsInOrderFrom_whole (past : List StreamEvent) (events : List Event) :
    PartsInOrderFrom past (events.map .whole) := by
  induction events generalizing past with
  | nil => trivial
  | cons event events ih => exact ⟨trivial, ih _⟩

/-- The events of one response are in order, if its turn has come, its request has arrived, and the
history has its head exactly if a head was read before. -/
theorem partsInOrderFrom_partsOf {stream : List StreamEvent} {i : ReqId} {old : Option Seen}
    (new : Seen) (turn : InTurn (wholeOf stream) i) (arrived : Arrived (wholeOf stream) i)
    (head : headOf stream i = old.map Seen.head) :
    PartsInOrderFrom stream (partsOf i old new) := by
  rw [partsOf_eq, partsInOrderFrom_append]
  refine ⟨?_, by split <;> first | exact ⟨trivial, trivial⟩ | trivial⟩
  unfold partsBefore
  cases old with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte, Option.map_none, Option.getD_none,
      List.length_nil]
    rw [partsInOrderFrom_append]
    refine ⟨⟨⟨turn, arrived, by simpa using head⟩, trivial⟩, ?_⟩
    split
    · refine ⟨⟨?_, ?_⟩, trivial⟩
      · show InTurn (wholeOf (stream ++ [StreamEvent.head i new.head])) i
        rw [wholeOf_append, show wholeOf [StreamEvent.head i new.head] = [] from rfl,
          List.append_nil]
        exact turn
      · rw [headOf_append]
        simp [headOf]
    · trivial
  | some seen =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      Option.map_some, Option.getD_some]
    split
    · exact ⟨⟨turn, by rw [head]; rfl⟩, trivial⟩
    · trivial

/-- After a response that is complete, the next one of the connection has its turn, and the history
has no head of it or of a later one. -/
theorem after_complete {c : Conn} {stream : List StreamEvent} {position : Nat} {old : Option Seen}
    (response : Response) (turn : answered c (wholeOf stream) = position)
    (notEnded : (old.map Seen.ended).getD false = false)
    (heads : ∀ k, headOf stream ⟨c, position + 1 + k⟩ = none) :
    answered c (wholeOf (stream ++ partsOf ⟨c, position⟩ old (.complete response))) =
        position + 1 ∧
      ∀ k, headOf (stream ++ partsOf ⟨c, position⟩ old (.complete response))
        ⟨c, position + 1 + k⟩ = none := by
  constructor
  · rw [wholeOf_append, wholeOf_partsOf, notEnded, answered_append, turn]
    simp [Seen.complete, answered]
  · intro k
    rw [headOf_append, heads, headOf_partsOf_ne (by simp; omega)]
    rfl

theorem arrived_append_left {stream more : List StreamEvent} {i : ReqId}
    (arrived : Arrived (wholeOf stream) i) : Arrived (wholeOf (stream ++ more)) i := by
  rw [wholeOf_append]
  exact arrived_append.2 (.inl arrived)

/-- The events of responses that are read for the first time are in order. -/
theorem partsInOrderFrom_fresh (c : Conn) (stream : List StreamEvent) (position : Nat)
    (ts : List Turn) (bytes : Bytes)
    (turn : answered c (wholeOf stream) = position)
    (heads : ∀ k, headOf stream ⟨c, position + k⟩ = none)
    (arrived : ∀ (k : Nat) (question : Question) (expects : Bool),
      ts[k]? = some (.answer question expects) → Arrived (wholeOf stream) ⟨c, position + k⟩) :
    PartsInOrderFrom stream (newPartsFrom c position [] (seenAll ts bytes)) := by
  induction ts generalizing stream position bytes with
  | nil => trivial
  | cons next ts ih =>
  cases next with
  | waits => trivial
  | answer question expects =>
    have here : ∀ seen : Seen, PartsInOrderFrom stream (partsOf ⟨c, position⟩ none seen) :=
      fun seen => partsInOrderFrom_partsOf seen turn.symm (arrived 0 question expects rfl)
        (by simpa using heads 0)
    simp only [seenAll]
    cases hp : parseAnswer question expects bytes with
    | done response rest =>
      rw [newPartsFrom_nil_cons, partsInOrderFrom_append]
      refine ⟨here _, ?_⟩
      obtain ⟨turn', heads'⟩ := after_complete (old := none) response turn rfl
        (fun k => by simpa [Nat.add_assoc, Nat.add_comm 1] using heads (k + 1))
      refine ih _ (position + 1) rest turn' heads' fun k m e lt => ?_
      have := arrived (k + 1) m e (by simpa using lt)
      rw [show position + (k + 1) = position + 1 + k by omega] at this
      exact arrived_append_left this
    | bad _ => trivial
    | more =>
      cases seenOf question (afterContinue expects bytes) with
      | none => trivial
      | some seen =>
        rw [Option.toList, newPartsFrom_nil_cons, partsInOrderFrom_append]
        exact ⟨here seen, trivial⟩

/-- The events of what is read of a connection are in order. -/
theorem partsInOrderFrom_seenAll (c : Conn) (stream : List StreamEvent) (position : Nat)
    (ts : List Turn) (bytes more : Bytes) (noJunk : none ∉ responses ts bytes)
    (turn : answered c (wholeOf stream) = position + (responses ts bytes).length)
    (heads : ∀ k, headOf stream ⟨c, position + k⟩ = (seenAll ts bytes)[k]?.map Seen.head)
    (arrived : ∀ (k : Nat) (question : Question) (expects : Bool),
      ts[k]? = some (.answer question expects) → Arrived (wholeOf stream) ⟨c, position + k⟩) :
    PartsInOrderFrom stream
      (newPartsFrom c position (seenAll ts bytes) (seenAll ts (bytes ++ more))) := by
  induction ts generalizing position bytes with
  | nil => trivial
  | cons next ts ih =>
  cases next with
  | waits => trivial
  | answer question expects =>
    simp only [seenAll, responses] at noJunk turn heads ⊢
    cases hp : parseAnswer question expects bytes with
    | done response rest =>
      rw [hp] at noJunk turn heads
      simp only [List.mem_cons, reduceCtorEq, false_or] at noJunk
      rw [(parseAnswer_stable question expects).done more hp, newPartsFrom_cons_same]
      refine ih (position + 1) rest noJunk (by simp at turn; omega) (fun k => ?_) fun k m e lt => ?_
      · have := heads (k + 1)
        rw [show position + (k + 1) = position + 1 + k by omega] at this
        simpa using this
      · have := arrived (k + 1) m e (by simpa using lt)
        rwa [show position + (k + 1) = position + 1 + k by omega] at this
    | bad _ => rw [hp] at noJunk; simp at noJunk
    | more =>
      rw [hp] at turn heads
      simp only [List.length_nil, Nat.add_zero] at turn
      have head0 : headOf stream ⟨c, position⟩ =
          (seenOf question (afterContinue expects bytes)).toList.head?.map Seen.head := by
        have := heads 0
        rw [Nat.add_zero] at this
        rw [this]
        cases seenOf question (afterContinue expects bytes) <;> rfl
      have here : ∀ seen : Seen, PartsInOrderFrom stream
          (partsOf ⟨c, position⟩ (seenOf question (afterContinue expects bytes)).toList.head?
            seen) :=
        fun seen => partsInOrderFrom_partsOf seen turn.symm (arrived 0 question expects rfl) head0
      have tail : (seenOf question (afterContinue expects bytes)).toList.tail = [] := by
        cases seenOf question (afterContinue expects bytes) <;> rfl
      cases hp' : parseAnswer question expects (bytes ++ more) with
      | more =>
        cases seenOf question (afterContinue expects (bytes ++ more)) with
        | none => cases (seenOf question (afterContinue expects bytes)).toList <;> trivial
        | some seen =>
          rw [Option.toList, newPartsFrom, partsInOrderFrom_append]
          exact ⟨here seen, trivial⟩
      | bad _ => cases (seenOf question (afterContinue expects bytes)).toList <;> trivial
      | done response rest =>
        rw [newPartsFrom, tail, partsInOrderFrom_append]
        refine ⟨here _, ?_⟩
        have notEnded : ((seenOf question (afterContinue expects bytes)).toList.head?.map
            Seen.ended).getD false = false := by
          cases hseen : seenOf question (afterContinue expects bytes) with
          | none => rfl
          | some seen => simp [seenOf_ended hseen]
        obtain ⟨turn', heads'⟩ := after_complete response turn notEnded fun k => by
          have := heads (k + 1)
          rw [show position + (k + 1) = position + 1 + k by omega] at this
          rw [this]
          cases seenOf question (afterContinue expects bytes) <;> rfl
        refine partsInOrderFrom_fresh c _ (position + 1) ts rest turn' heads' fun k m e lt => ?_
        have := arrived (k + 1) m e (by simpa using lt)
        rw [show position + (k + 1) = position + 1 + k by omega] at this
        exact arrived_append_left this

/-- A turn to answer is that of a message that has arrived. -/
theorem turns_answer {rs : Bytes} {k : Nat} {question : Question} {expects : Bool}
    (h : (turns limits rs)[k]? = some (.answer question expects)) :
    ∃ m, (messages (parseRequest limits) parseRequest_stable.lt rs)[k]? = some m := by
  generalize hn : rs.length = n
  induction n using Nat.strongRecOn generalizing rs k with
  | _ n ih =>
    cases hp : parseRequest limits rs with
    | more => rw [turns_more hp] at h; split at h <;> cases k <;> simp at h
    | bad why =>
      rw [turns_bad hp] at h
      rw [messages_bad parseRequest_stable hp]
      cases k with
      | zero => exact ⟨_, rfl⟩
      | succ k => simp at h
    | done r rest =>
      rw [turns_done hp] at h
      rw [messages_done parseRequest_stable hp]
      cases k with
      | zero => exact ⟨_, rfl⟩
      | succ k => exact ih _ (hn ▸ parseRequest_stable.lt hp) (by simpa using h) rfl

theorem partsInOrder_append (stream more : List StreamEvent) :
    PartsInOrder (stream ++ more) ↔ PartsInOrder stream ∧ PartsInOrderFrom stream more := by
  simp [PartsInOrder, partsInOrderFrom_append]

/-- The parts that `streamOf` reads are in order, whatever the bytes: a part belongs to the next
response of its connection to be complete, to a request that has arrived, and the head of a
response comes once, before its content. -/
theorem partsInOrder_streamOf (limits : Limits) (history : List NetEvent) :
    PartsInOrder (streamOf limits history) := by
  induction history using snocInduction with
  | nil => trivial
  | snoc history e ih =>
    rw [streamOf_snoc, partsInOrder_append]
    refine ⟨ih, ?_⟩
    cases e with
    | accept c => exact partsInOrderFrom_whole _ _
    | close c => exact partsInOrderFrom_whole _ _
    | recv c d => exact partsInOrderFrom_whole _ _
    | send c d =>
      simp only [streamAt]
      by_cases hj : SentJunk limits c history
      · rw [ite_eq_left hj]; trivial
      rw [ite_eq_right hj, partsInOrderFrom_append, newParts_eq, seenOn_send]
      refine ⟨partsInOrderFrom_seenAll c _ 0 _ _ d (SentJunk.all hj) ?_ (fun k => ?_)
        fun k m e lt => ?_, partsInOrderFrom_whole _ _⟩
      · rw [wholeOf_streamOf, answered_of_not_sentJunk c history hj, Nat.zero_add]
        rfl
      · rw [Nat.zero_add]
        exact (seen_streamOf c history hj k).1
      · rw [Nat.zero_add, wholeOf_streamOf]
        obtain ⟨message, found⟩ := turns_answer lt
        have mem := inEvent_mem limits c history k message found
        cases message with
        | error why => exact .inr ⟨why, mem⟩
        | ok request => exact .inl ⟨request, mem⟩

end Wandler
