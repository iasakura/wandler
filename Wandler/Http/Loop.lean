/-
What the loop of `serveConn` keeps in its buffer: the bytes received after the messages that it
has dealt with.
-/
module

public import Wandler.Http.Progress

@[expose] public section

namespace Wandler

/-- The requests at the start of a stream. -/
abbrev requests (bs : Bytes) : List (Option Request) :=
  messages parseRequest parseRequest_stable.lt bs

/-- `buf` is what follows the first `n` messages of `rs`, whatever arrives later. -/
def Left (rs buf : Bytes) (n : Nat) : Prop :=
  ∃ read : List (Option Request), read.length = n ∧
    ∀ x, requests (rs ++ x) = read ++ requests (buf ++ x)

theorem left_nil : Left [] [] 0 := ⟨[], rfl, fun _ => rfl⟩

namespace Left
variable {rs buf : Bytes} {n : Nat}

theorem requests (h : Left rs buf n) : (Wandler.requests rs).drop n = Wandler.requests buf := by
  obtain ⟨read, hn, h⟩ := h
  have h := h []
  rw [List.append_nil, List.append_nil] at h
  rw [h, ← hn, List.drop_left]

/-- The next message is the first one in the buffer. -/
theorem next? (h : Left rs buf n) : (Wandler.requests rs)[n]? = (Wandler.requests buf)[0]? := by
  rw [← h.requests, List.getElem?_drop, Nat.add_zero]

/-- More bytes arrive. -/
theorem recv (h : Left rs buf n) (d : Bytes) : Left (rs ++ d) (buf ++ d) n := by
  obtain ⟨read, hn, h⟩ := h
  exact ⟨read, hn, fun x => by rw [List.append_assoc, List.append_assoc, h]⟩

/-- If the buffer has no message yet, then `n` messages were received, and what arrives next
completes the messages that the buffer has with it. -/
theorem newRequests (h : Left rs buf n) (hbuf : parseRequest buf = .more) (d : Bytes) :
    (Wandler.requests rs).length = n ∧
      Wandler.newRequests rs d = Wandler.requests (buf ++ d) := by
  obtain ⟨read, hn, h⟩ := h
  have h0 : Wandler.requests rs = read := by
    have := h []
    rwa [List.append_nil, List.append_nil, show Wandler.requests buf = [] from
      messages_more parseRequest_stable hbuf, List.append_nil] at this
  refine ⟨by rw [h0, hn], ?_⟩
  rw [Wandler.newRequests, ← Wandler.requests, ← Wandler.requests, h, h0, List.drop_left]

/-- The request in the buffer is dealt with. -/
theorem done (h : Left rs buf n) {r : Request} {rest : Bytes}
    (hbuf : parseRequest buf = .done r rest) : Left rs rest (n + 1) := by
  obtain ⟨read, hn, h⟩ := h
  refine ⟨read ++ [some r], by simp [hn], fun x => ?_⟩
  rw [h, Wandler.requests, messages_done parseRequest_stable (parseRequest_stable.done x hbuf)]
  simp

end Left

end Wandler
