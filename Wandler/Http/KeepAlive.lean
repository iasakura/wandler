/-
When a connection can be used for another request, after the response to one.

`LeavesOpen method received` is what a program has to know of the bytes `received` on a connection before it
uses the TCP connection again. It is the condition of the rule for `tcp.KeepDialed`
(`tcp.wp_KeepDialed` in `Wandler/Proof/Keep.lean`), so `wandler.Ask` is proved to keep a connection only if
it holds. It is stronger than `IsAnswer` (`Wandler/Http/Answer.lean`): nothing may be left over, and the
response may not end with the connection.
-/
module

public import Wandler.Http.AnswerRead

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rfc9112

/-- The server goes on with the connection after the response with the tree `tree`: "If the "close"
connection option is present (Section 9.6), the connection will not persist after the current response;
else, If the received protocol is HTTP/1.1 (or later), the connection will persist after the current
response" (RFC 9112, 9.3). A connection option is a word in the value of a field `Connection`, in any case.
Here no such value may have the letters `close` in it, as an option of its own or not. -/
def Rfc9112.Response.Persists (tree : Rfc9112.Response) : Prop :=
  tree.line.version = .http11 ∧
    ∀ value ∈ Fields.values tree.fields (ascii "connection"), ¬ ascii "close" <:+: Bytes.toLower value

/-- `received` is a whole answer to a request with the method `method`, and nothing else: interim responses
if there are any, and then the response with the tree `tree`, which says where it ends. -/
inductive IsWholeAnswer (method : Bytes) : (received : Bytes) → (tree : Rfc9112.Response) → Prop
  | interim {message received : Bytes} {first tree : Rfc9112.Response} :
      IsResponse method message first → Readable method first → first.Interim →
      IsWholeAnswer method received tree →
      IsWholeAnswer method (message ++ received) tree
  | final {message : Bytes} {tree : Rfc9112.Response} :
      IsResponse method message tree → Readable method tree → ¬ tree.Interim →
      ¬ tree.EndsWithConnection method →
      IsWholeAnswer method message tree

/-- `received` is all that a program got on a connection on which it had sent one request, with the method
`method`, and the connection can be used for another one. The server has answered this request, with no byte
more than that, and it goes on with the connection. So it now waits for a request, and what it sends next is
the answer to that. -/
def LeavesOpen (method received : Bytes) : Prop :=
  ∃ tree, IsWholeAnswer method received tree ∧ tree.Persists

/-- A whole answer is the answer that a program finds (`IsAnswer`). -/
theorem IsWholeAnswer.isAnswer {method received : Bytes} {tree : Rfc9112.Response}
    (h : IsWholeAnswer method received tree) : IsAnswer method received tree := by
  induction h with
  | interim hm hreadable hinterim _ ih => exact .interim hm hreadable hinterim ih
  | final hm hreadable hfinal hends =>
    have := IsAnswer.final (rest := []) hm hreadable hfinal hends
    rwa [List.append_nil] at this

/-! ## How the Go code finds out -/

/-- What `staysOpen` of `httpanswer.go` demands of a field: it is not `Connection`, or it says
`keep-alive`. -/
def Field.staysOpen (field : Field) : Bool :=
  !decide (Bytes.toLower field.name = ascii "connection") ||
    decide (Bytes.toLower field.value = ascii "keep-alive")

theorem persists_of_fields {fields : List Field} (h : fields.all Field.staysOpen = true) :
    ∀ value ∈ Fields.values fields (ascii "connection"), ¬ ascii "close" <:+: Bytes.toLower value := by
  intro value hvalue
  obtain ⟨field, hfield, rfl⟩ := List.mem_map.1 hvalue
  obtain ⟨hfield, hname⟩ := List.mem_filter.1 hfield
  have := List.all_eq_true.1 h field hfield
  simp only [Field.staysOpen, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at this
  rw [this.resolve_left (fun h => h (by simpa using hname))]
  decide

/-- After the bytes `before`, which are some interim responses, each whole answer continues a whole
answer. -/
def InterimBefore (method before : Bytes) : Prop :=
  ∀ {received : Bytes} {tree : Rfc9112.Response}, IsWholeAnswer method received tree →
    IsWholeAnswer method (before ++ received) tree

theorem InterimBefore.start {method : Bytes} : InterimBefore method [] := fun h => h

/-- One more interim response, of which the program has read the head. -/
theorem InterimBefore.interim {method before head start : Bytes} {fields : List Field}
    {version : Version} {status : Nat} (h : InterimBefore method before)
    (split : ∀ rest, splitHead (head ++ (crlf2 ++ rest)) = some (head, rest))
    (lines : readLines head = some (start, fields))
    (line : readVersionStatus start = some (version, status)) (interim : 100 ≤ status ∧ status ≤ 199) :
    InterimBefore method (before ++ (head ++ crlf2)) := by
  intro received tree hreceived
  obtain ⟨hversion, code, reason, rfl, hresponse⟩ := isResponse_of_head (split received) lines line
  have hN : NoBody method (decimal code) := .inr (.inl interim)
  obtain ⟨message, e, hm⟩ := hresponse .none [] received _ rfl (.noBody hN) .none
  rw [← List.append_assoc] at e
  rw [List.append_assoc, List.append_cancel_right e]
  exact h (.interim hm ⟨hversion, .inl hN⟩ interim hreceived)

/-- The program has read the head of a response, and then `body`, all of its body. -/
theorem InterimBefore.leavesOpen {method before head start bytes : Bytes} {fields : List Field}
    {status : Nat} {framing : Framing} {body : Body} (h : InterimBefore method before)
    (connect : method ≠ ascii "CONNECT")
    (split : ∀ rest, splitHead (head ++ (crlf2 ++ rest)) = some (head, rest))
    (lines : readLines head = some (start, fields))
    (line : readVersionStatus start = some (.http11, status)) (final : ¬ (100 ≤ status ∧ status ≤ 199))
    (delimited : answerFraming method .http11 status fields = some framing) (ends : framing ≠ .close)
    (isBody : IsBody framing bytes body) (open_ : fields.all Field.staysOpen = true) :
    LeavesOpen method (before ++ (head ++ crlf2) ++ bytes) := by
  obtain ⟨hversion, code, reason, rfl, hresponse⟩ := isResponse_of_head (split bytes) lines line
  obtain ⟨hcoded, hframing⟩ := (answerFraming_iff connect hversion).1 delimited
  obtain ⟨message, e, hm⟩ := hresponse framing bytes [] body (List.append_nil _).symm hframing isBody
  rw [List.append_nil, ← List.append_assoc] at e
  rw [List.append_assoc, e]
  exact ⟨_, h (.final hm ⟨hversion, hcoded⟩ final fun h => ends (hframing.unique h)), rfl,
    persists_of_fields open_⟩

end Wandler
