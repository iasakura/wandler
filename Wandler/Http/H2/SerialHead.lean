/-
The header section of a response leaves together with the first content.

The server makes the header section, and sends it with as much content as the windows allow. In
between, it is ahead of what it has sent: `Ahead` says by what. `Ahead.append` says that the octets
which are left and those that follow may leave in one write.
-/
module

public import Wandler.Http.H2.Answer
public import Wandler.Http.H2.SerialSend

@[expose] public section

namespace Wandler.H2

variable {hpack : Compression}

/-- The octets `head` are made and have not left: none, or the header section of the response on the
stream of `kept`, of which no content has left. When they have left, the server's side of the
connection is `server`. -/
def Ahead (state : State hpack.Table) (kept : Kept) (head : Bytes)
    (server : ServerSide hpack.Table) : Prop :=
  (head = [] ∧ server = state.server) ∨
    ∃ request response rest, head ≠ [] ∧ kept.progress = .sending request response rest ∧
      state.server.responses kept.stream = .none ∧
      MaySendAll hpack state head server
        [(kept.stream, .head response.status response.fields)] ∧
      ∃ method fields content, server.responses kept.stream = .started fields [] ∧
        IsResponse method fields content response

theorem encodeBlock_some (stream : Nat) (endStream : Bool) (block : Bytes) (size : Nat) :
    encodeBlock stream endStream block size ≠ [] := by
  unfold encodeBlock blockFrames
  split <;> simp [Frame.encode, writeFrame]

/-- Nothing is left. -/
theorem Ahead.none {state : State hpack.Table} {kept : Kept} :
    Ahead state kept [] state.server := .inl ⟨rfl, rfl⟩

/-- The next parts of a response of which the header section has not left. -/
theorem mayLeaveAfter_withHead {connection : Conn} {stream : Nat} {response : Response}
    {method content : Bytes} {fields : List Field} {parts : List (Nat × Part)}
    (isResponse : IsResponse method fields content response)
    (leave : MayLeaveAfter connection stream (.started fields []) response parts) :
    MayLeaveAfter connection stream .none response
      ((stream, .head response.status response.fields) :: parts) := by
  rintro events ⟨noHead, noContent⟩
  refine ⟨.head noHead, leave _ ⟨?_, response.head, ?_, fun _ _ _ other => other.same_head isResponse⟩⟩
  · rw [shownOf_append, noContent]; simp [shownOf, partEvent]
  · rw [headOf_append, noHead]; simp [headOf, partEvent, Response.head]

/-- The octets that are left, and then `octets`, which show the next parts of the response. -/
theorem Ahead.append {state : State hpack.Table} {kept : Kept} {head octets : Bytes}
    {server last : ServerSide hpack.Table} {parts : List (Nat × Part)} {connection : Conn}
    {heard : List (Nat × Except Refusal Request)} {answer : Answer}
    (ahead : Ahead state kept head server) (isStream : answer.stream = kept.stream)
    (isResponse : ∀ request response rest, kept.progress = .sending request response rest →
      answer.response = response)
    (more : MaySendAll hpack { state with server } octets last parts)
    (answers : Answers connection heard server.responses parts (some answer)) :
    ∃ all, MaySendAll hpack state (head ++ octets) last all ∧
      Answers connection heard state.server.responses all (some answer) ∧
      ∀ stream response, (stream, Part.ended response) ∈ all ↔ (stream, .ended response) ∈ parts := by
  obtain ⟨stream, message, response, ended⟩ := answer
  dsimp only at isStream isResponse
  subst isStream
  rcases ahead with ⟨rfl, rfl⟩ | ⟨request, response', rest, -, sending, none, sends, method, fields,
    content, started, isHead⟩
  · exact ⟨parts, more, answers, fun _ _ => .rfl⟩
  · obtain rfl := isResponse _ _ _ sending
    obtain ⟨mem, -, leave, last⟩ := answers
    refine ⟨_, sends.append more, ⟨mem, by rw [none]; exact nofun, ?_, fun ends => last ?_⟩, ?_⟩
    · rw [none]
      dsimp only at leave
      rw [started] at leave
      exact mayLeaveAfter_withHead isHead leave
    · simpa using ends
    · simp

end Wandler.H2
