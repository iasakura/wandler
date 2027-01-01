/-
What the loop of `serveConn` has in its reader: the bytes received after the messages that it
has dealt with.
-/
module

public import Wandler.Http.Progress

@[expose] public section

namespace Wandler

/-- The requests at the start of a stream. -/
abbrev requests (limits : Limits) (bs : Bytes) : List (Except Refusal Request) :=
  messages (parseRequest limits) parseRequest_stable.lt bs

/-- `buf` is what follows the first `n` messages of `rs`, whatever arrives later. -/
def Left (limits : Limits) (rs buf : Bytes) (n : Nat) : Prop :=
  ∃ read : List (Except Refusal Request), read.length = n ∧
    ∀ x, requests limits (rs ++ x) = read ++ requests limits (buf ++ x)

theorem left_nil {limits : Limits} : Left limits [] [] 0 := ⟨[], rfl, fun _ => rfl⟩

namespace Left
variable {limits : Limits} {rs buf : Bytes} {n : Nat}

theorem requests (h : Left limits rs buf n) :
    (Wandler.requests limits rs).drop n = Wandler.requests limits buf := by
  obtain ⟨read, hn, h⟩ := h
  have h := h []
  rw [List.append_nil, List.append_nil] at h
  rw [h, ← hn, List.drop_left]

/-- The next message is the first one in the buffer. -/
theorem next? (h : Left limits rs buf n) :
    (Wandler.requests limits rs)[n]? = (Wandler.requests limits buf)[0]? := by
  rw [← h.requests, List.getElem?_drop, Nat.add_zero]

/-- More bytes arrive. -/
theorem recv (h : Left limits rs buf n) (d : Bytes) : Left limits (rs ++ d) (buf ++ d) n := by
  obtain ⟨read, hn, h⟩ := h
  exact ⟨read, hn, fun x => by rw [List.append_assoc, List.append_assoc, h]⟩

/-- If the buffer has no message yet, then `n` messages were received, and what arrives next
completes the messages that the buffer has with it. -/
theorem newRequests (h : Left limits rs buf n) (hbuf : parseRequest limits buf = .more)
    (d : Bytes) :
    (Wandler.requests limits rs).length = n ∧
      Wandler.newRequests limits rs d = Wandler.requests limits (buf ++ d) := by
  obtain ⟨read, hn, h⟩ := h
  have h0 : Wandler.requests limits rs = read := by
    have := h []
    rwa [List.append_nil, List.append_nil, show Wandler.requests limits buf = [] from
      messages_more parseRequest_stable hbuf, List.append_nil] at this
  refine ⟨by rw [h0, hn], ?_⟩
  rw [Wandler.newRequests, ← Wandler.requests, ← Wandler.requests, h, h0, List.drop_left]

/-- The request in the buffer is dealt with. -/
theorem done (h : Left limits rs buf n) {r : Request} {rest : Bytes}
    (hbuf : parseRequest limits buf = .done r rest) : Left limits rs rest (n + 1) := by
  obtain ⟨read, hn, h⟩ := h
  refine ⟨read ++ [.ok r], by simp [hn], fun x => ?_⟩
  rw [h, Wandler.requests, messages_done parseRequest_stable (parseRequest_stable.done x hbuf)]
  simp

end Left

end Wandler
