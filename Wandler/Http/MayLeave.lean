/-
The parts of one response, in order.

`NextPart` (`Wandler/Http/Parts.lean`) says what may leave next of a response. `MayLeave` says it of
a list of events: each is the next part, and the response is complete only after all its parts. A
step of a server is enough if it adds such a list, in whatever way the bytes say it: HTTP/1.1
(`mayLeave_partsOf`) or HTTP/2 (`H2.mayLeaveAfter_head` and the theorems after it).
-/
module

public import Wandler.Http.VersionsStreamFacts
public import Wandler.Http.Parts
public import Wandler.Http.H2.SerialSend

@[expose] public section

namespace Wandler

/-- The events `new` may leave next, in this order, of the response to `i`, of which `response` is
the beginning that the handler has given so far. `stream` is the history before them. If one of them
says that the response is complete, it is `response`, all its parts have left, and the event is the
last. -/
def MayLeave (stream : List StreamEvent) (i : ReqId) (response : Response) :
    (new : List StreamEvent) → Prop
  | [] => True
  | .whole event :: new => event = .resp i response ∧ AllLeft stream i response ∧ new = []
  | part :: new =>
    NextPart stream i response part ∧ MayLeave (stream ++ [part]) i response new

variable {stream : List StreamEvent} {i : ReqId} {response : Response}

theorem NextPart.congr {stream stream' : List StreamEvent} (same : SameParts stream stream' i)
    {part : StreamEvent} (next : NextPart stream i response part) :
    NextPart stream' i response part := by
  cases next with
  | head none => exact .head (same.1 ▸ none)
  | data content some isHead begins =>
    exact .data content some (same.1 ▸ isHead) (same.2 ▸ begins)

/-- It depends only on the parts of the response that have left. -/
theorem MayLeave.congr {stream stream' : List StreamEvent} (same : SameParts stream stream' i)
    {new : List StreamEvent} (follows : MayLeave stream i response new) :
    MayLeave stream' i response new := by
  induction new generalizing stream stream' with
  | nil => trivial
  | cons part new ih =>
    have next := same.append (more := [part]) (more' := [part]) ⟨rfl, rfl⟩
    cases part with
    | whole event =>
      obtain ⟨isResp, ⟨isHead, isShown⟩, none⟩ := follows
      exact ⟨isResp, ⟨same.1 ▸ isHead, same.2 ▸ isShown⟩, none⟩
    | head j head => exact ⟨follows.1.congr same, ih next follows.2⟩
    | data j content => exact ⟨follows.1.congr same, ih next follows.2⟩

/-- Events one after the other. -/
theorem mayLeave_append {first second : List StreamEvent} :
    MayLeave stream i response (first ++ second) ↔
      MayLeave stream i response first ∧ MayLeave (stream ++ first) i response second ∧
        (.whole (.resp i response) ∈ first → second = []) := by
  induction first generalizing stream with
  | nil => simp [MayLeave]
  | cons part first ih =>
    cases part with
    | whole event =>
      simp only [List.cons_append, MayLeave, List.append_eq_nil_iff]
      constructor
      · rintro ⟨rfl, left, rfl, rfl⟩
        exact ⟨⟨rfl, left, rfl⟩, trivial, fun _ => rfl⟩
      · rintro ⟨⟨rfl, left, rfl⟩, _, last⟩
        exact ⟨rfl, left, rfl, last (by simp)⟩
    | head j head =>
      simp only [List.cons_append, MayLeave, ih, List.append_assoc, List.nil_append,
        List.mem_cons, reduceCtorEq, false_or, and_assoc]
    | data j content =>
      simp only [List.cons_append, MayLeave, ih, List.append_assoc, List.nil_append,
        List.mem_cons, reduceCtorEq, false_or, and_assoc]

/-- They add no message but the response itself. -/
theorem MayLeave.wholeOf {new : List StreamEvent} (follows : MayLeave stream i response new) :
    wholeOf new = if .whole (.resp i response) ∈ new then [.resp i response] else [] := by
  induction new generalizing stream with
  | nil => rfl
  | cons part new ih =>
    cases part with
    | whole event =>
      obtain ⟨rfl, _, rfl⟩ := follows
      simp [Wandler.wholeOf]
    | head j head =>
      have rest := ih follows.2
      simpa [Wandler.wholeOf] using rest
    | data j content =>
      have rest := ih follows.2
      simpa [Wandler.wholeOf] using rest

/-- The history stays well-formed if the whole response could be added to it. -/
theorem MayLeave.wf {new : List StreamEvent} (leave : MayLeave stream i response new)
    (wf : Wf (Wandler.wholeOf stream ++ [.resp i response])) :
    Wf (Wandler.wholeOf (stream ++ new)) := by
  rw [wholeOf_append, leave.wholeOf]
  split
  · exact wf
  · rw [List.append_nil]; exact ((wf_append _ _).1 wf).1

/-! ## HTTP/1.1 -/

/-- The parts that leave as what is read of `response` grows from `old` to `new`. -/
theorem mayLeave_partsOf {old : Option Seen} {new : Seen}
    (head : headOf stream i = old.map Seen.head)
    (shown : shownOf stream i = (old.map Seen.content).getD [])
    (going : ∀ seen, old = some seen → seen.ended = false)
    (sameHead : new.head = response.head) (begins : new.content <+: response.body)
    (grows : ∀ seen, old = some seen → new.head = seen.head ∧ seen.content <+: new.content)
    (whole : new.ended = true → new.content = response.body) :
    MayLeave stream i response (partsOf i old new) ∧
      (.whole (.resp i response) ∈ partsOf i old new ↔ new.ended = true) := by
  have grown : shownOf stream i ++ new.content.drop ((old.map Seen.content).getD []).length =
      new.content := by
    rw [shown]
    cases old with
    | none => rfl
    | some seen => exact List.prefix_iff_eq_append.1 (grows seen rfl).2
  have before : (old.map Seen.ended).getD false = false := by
    cases old with
    | none => rfl
    | some seen => exact going seen rfl
  have same : new.ended = true → new.response = response := fun done => by
    unfold Seen.response
    rw [sameHead, whole done]; rfl
  unfold partsOf
  simp only [before, Bool.not_false, Bool.and_true]
  -- the head, if it is new
  have first : ∀ parts, parts = (if old.isNone then [StreamEvent.head i new.head] else []) →
      MayLeave stream i response parts ∧ headOf (stream ++ parts) i = some response.head ∧
        shownOf (stream ++ parts) i = shownOf stream i ∧
        .whole (.resp i response) ∉ parts := by
    rintro _ rfl
    cases old with
    | none =>
      rw [show (if (none : Option Seen).isNone then [StreamEvent.head i new.head] else []) =
        [StreamEvent.head i response.head] by rw [← sameHead]; rfl]
      refine ⟨⟨.head head, trivial⟩, ?_, by simp [shownOf], by simp⟩
      rw [headOf_append, head]; simp [headOf]
    | some seen =>
      rw [ite_eq_right (by simp), List.append_nil]
      exact ⟨trivial, by rw [head, ← sameHead, (grows seen rfl).1]; rfl, rfl, by simp⟩
  generalize isFirst : (if old.isNone then [StreamEvent.head i new.head] else []) = firstParts
  obtain ⟨followsHead, head', shown', noHead⟩ := first _ isFirst.symm
  -- the new content
  have second : ∀ parts, parts = (if ((old.map Seen.content).getD []).length < new.content.length
        then [StreamEvent.data i (new.content.drop ((old.map Seen.content).getD []).length)]
        else []) →
      ∀ stream', headOf stream' i = some response.head → shownOf stream' i = shownOf stream i →
      MayLeave stream' i response parts ∧ headOf (stream' ++ parts) i = some response.head ∧
        shownOf (stream' ++ parts) i = new.content ∧ .whole (.resp i response) ∉ parts := by
    rintro _ rfl stream' head' shown'
    split
    · next more =>
      refine ⟨⟨.data _ (by simpa using more) head' (by rw [shown', grown]; exact begins), trivial⟩,
        by rw [headOf_append, head']; rfl, ?_, by simp⟩
      rw [shownOf_append, shown']
      simpa [shownOf] using grown
    · refine ⟨trivial, by rw [List.append_nil]; exact head', ?_, by simp⟩
      rw [List.append_nil, shown', ← grown, List.drop_eq_nil_iff.2 (by omega), List.append_nil]
  generalize isSecond : (if ((old.map Seen.content).getD []).length < new.content.length
    then [StreamEvent.data i (new.content.drop ((old.map Seen.content).getD []).length)]
    else []) = secondParts
  obtain ⟨followsData, head'', shown'', noData⟩ := second _ isSecond.symm _ head' shown'
  -- the whole response, if it is complete
  constructor
  · refine mayLeave_append.2 ⟨mayLeave_append.2
      ⟨followsHead, followsData, fun mem => absurd mem noHead⟩, ?_, fun mem => ?_⟩
    · rw [← List.append_assoc]
      split
      · next done =>
        exact ⟨by rw [same done], ⟨head'', by rw [shown'', whole done]⟩, rfl⟩
      · trivial
    · rcases List.mem_append.1 mem with mem | mem
      · exact absurd mem noHead
      · exact absurd mem noData
  · simp only [List.mem_append, noHead, noData, false_or]
    split
    · next done => simp [same done, done]
    · next going => simp [going]

/-! ## HTTP/2 -/

namespace H2

/-- The events of the parts `parts`, which are all of the stream `stream`, may leave next of its
response, if as much of it has left as the state `left` says. -/
def MayLeaveAfter (connection : Conn) (stream : Nat) (left : ResponseState) (response : Response)
    (parts : List (Nat × Part)) : Prop :=
  ∀ events : List StreamEvent, Shows events ⟨connection, stream⟩ left →
    MayLeave events ⟨connection, stream⟩ response (parts.map (partEvent connection))

variable {connection : Conn} {stream : Nat} {response : Response}

/-- The header section, and the end if there is no content. -/
theorem mayLeaveAfter_head (rest : Bytes) (isRest : rest = response.body) :
    MayLeaveAfter connection stream .none response
      ((stream, .head response.status response.fields) :: lastPart stream response rest) := by
  rintro events ⟨noHead, noContent⟩
  have next : NextPart events ⟨connection, stream⟩ response
      (partEvent connection (stream, .head response.status response.fields)) := .head noHead
  unfold lastPart
  split
  · next none =>
    refine ⟨next, rfl, ⟨?_, ?_⟩, rfl⟩
    · rw [headOf_append, noHead]; simp [headOf, partEvent, Response.head]
    · rw [shownOf_append, noContent, ← isRest, none]; simp [shownOf, partEvent]
  · exact ⟨next, trivial⟩

/-- Content, and the end after the last. -/
theorem mayLeaveAfter_data {method content data rest : Bytes} {fields : List Field}
    (isResponse : IsResponse method fields (content ++ data ++ rest) response) :
    MayLeaveAfter connection stream (.started fields content) response
      (dataPart stream data ++ lastPart stream response rest) := by
  rintro events ⟨shown, head, isHead, unique⟩
  have isBody : response.body = content ++ data ++ rest := by cases isResponse; rfl
  have isHead' : headOf events ⟨connection, stream⟩ = some response.head := by
    rw [isHead, unique _ _ _ isResponse]
  rw [List.map_append]
  have first : MayLeave events ⟨connection, stream⟩ response
      ((dataPart stream data).map (partEvent connection)) ∧
      headOf (events ++ (dataPart stream data).map (partEvent connection)) ⟨connection, stream⟩ =
        some response.head ∧
      shownOf (events ++ (dataPart stream data).map (partEvent connection)) ⟨connection, stream⟩ =
        content ++ data ∧
      .whole (.resp ⟨connection, stream⟩ response) ∉
        (dataPart stream data).map (partEvent connection) := by
    unfold dataPart
    split
    · next none =>
      subst none
      simpa [MayLeave] using ⟨isHead', shown⟩
    · next some =>
      refine ⟨⟨.data data some isHead' ?_, trivial⟩, by rw [headOf_append, isHead']; rfl, ?_,
        by simp [partEvent]⟩
      · rw [shown, isBody]; exact List.prefix_append _ _
      · rw [shownOf_append, shown]; simp [shownOf, partEvent]
  refine mayLeave_append.2 ⟨first.1, ?_, fun mem => absurd mem first.2.2.2⟩
  unfold lastPart
  split
  · next none =>
    exact ⟨rfl, ⟨first.2.1, by rw [first.2.2.1, isBody, none, List.append_nil]⟩, rfl⟩
  · trivial

end H2

end Wandler
