/-
What a server knows of a connection of HTTP/1.1 on which it reads bodies while they arrive.
-/
module

public import Wandler.Http.UploadsSteps

@[expose] public section

namespace Wandler

variable {limits : Limits}

/-- On a connection, `rs` was received and `ss` sent. `n` requests were complete and answered, and
`buf` follows them. `told` says that `continueResponse` was sent after the last response. -/
structure Spoken (limits : Limits) (rs buf ss : Bytes) (n : Nat) (told : Bool) : Prop where
  left : Left limits rs buf n
  sent : Sent limits rs buf ss n told
  early : SentForUploads limits rs buf ss n told
  after : ∀ x : Bytes, afterMessages limits (rs ++ x) = afterMessages limits (buf ++ x)

namespace Spoken
variable {rs buf ss : Bytes} {n : Nat} {told : Bool}

theorem nil : Spoken limits [] [] [] 0 false :=
  ⟨left_nil, ⟨⟨[], rfl, fun _ _ => rfl, fun _ _ => rfl⟩, by simp⟩, sentForUploads_nil, fun _ => rfl⟩

theorem recv (h : Spoken limits rs buf ss n told) (d : Bytes) :
    Spoken limits (rs ++ d) (buf ++ d) ss n told :=
  ⟨h.left.recv d, h.sent.recv d, h.early.recv d, fun x => by
    rw [List.append_assoc, List.append_assoc]; exact h.after _⟩

theorem tell (h : Spoken limits rs buf ss n false) (expects : expectsContinue limits buf = true) :
    Spoken limits rs buf (ss ++ continueResponse) n true :=
  ⟨h.left, h.sent.tell expects, h.early.tell expects, h.after⟩

/-- `rs` has arrived on a connection on which nothing was sent. -/
theorem start (rs : Bytes) : Spoken limits rs rs [] 0 false :=
  nil.recv rs

theorem next (h : Spoken limits rs buf ss n told) {r : Request} {rest : Bytes}
    (hbuf : parseRequest limits buf = .done r rest) {v : Response} {bytes : Bytes}
    (hr : Renders (questionOf (.ok r)) v bytes) :
    Spoken limits rs rest (ss ++ bytes) (n + 1) false :=
  ⟨h.left.done hbuf, h.sent.next hbuf hr, h.early.next hbuf hr, fun x => by
    rw [h.after, afterMessages_done (parseRequest_stable.done x hbuf)]⟩

/-- The next request is complete. -/
theorem message (h : Spoken limits rs buf ss n told) {r : Request} {rest : Bytes}
    (hbuf : parseRequest limits buf = .done r rest) :
    (requests limits buf)[0]? = some (.ok r) ∧ (requests limits rs)[n]? = some (.ok r) := by
  have first : (requests limits buf)[0]? = some (.ok r) := by
    rw [requests, messages_done parseRequest_stable hbuf]; rfl
  exact ⟨first, h.left.next?.trans first⟩

theorem refused (h : Spoken limits rs buf ss n told) {why : Refusal}
    (hbuf : parseRequest limits buf = .bad why) :
    (requests limits buf)[0]? = some (.error why) ∧
      (requests limits rs)[n]? = some (.error why) := by
  have first : (requests limits buf)[0]? = some (.error why) := by
    rw [requests, messages_bad parseRequest_stable hbuf]; rfl
  exact ⟨first, h.left.next?.trans first⟩

/-- The next request is not complete. -/
theorem waiting (h : Spoken limits rs buf ss n told) (more : parseRequest limits buf = .more) :
    afterMessages limits rs = buf ∧ (requests limits rs).length = n := by
  have := h.after []
  rw [List.append_nil, List.append_nil, afterMessages_more more] at this
  exact ⟨this, (h.left.newRequests more []).1⟩

end Spoken

end Wandler
