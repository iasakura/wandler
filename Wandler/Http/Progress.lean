/-
What one step of the network does to the HTTP history: the facts that the framework's proof
rests on.

* `httpOf_recv`: receiving bytes adds the requests they complete, numbered.
* `httpOf_send_part`, `httpOf_send_last`: sending a rendered response in pieces adds nothing
  until the last piece, which adds the response.
-/
module

public import Wandler.Http.History
public import Wandler.Http.Render

@[expose] public section

namespace Wandler

/-! ## Counting responses -/

theorem responsesOn_append (c : Conn) (h h' : List NetEvent) :
    ∃ l, responsesOn c (h ++ h') = responsesOn c h ++ l := by
  unfold responsesOn
  rw [sent_append]
  obtain ⟨l, hl, -⟩ := messages_append parseResponse_stable (sent c h) (sent c h')
  exact ⟨l, hl⟩

def isAnswer (c : Conn) : Event → Bool
  | .resp i _ | .junk i => i.conn = c
  | _ => false

theorem answered_eq (c : Conn) (H : List Event) : answered c H = H.countP (isAnswer c) := by
  unfold answered; congr 1

theorem countP_answers (c : Conn) (n : Nat) (l : List (Option Response)) :
    (l.mapIdx fun k m => outEvent c (n + k) m).countP (isAnswer c) = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons m l ih =>
    have := ih (n + 1)
    simp only [Nat.add_assoc, Nat.add_comm 1] at this
    rw [List.mapIdx_cons, List.countP_cons, this]
    cases m <;> simp [outEvent, isAnswer]

theorem countP_newEvents_zero {α : Type} {f : Nat → Option α → Event} {q : Event → Bool}
    (old new : List (Option α)) (hf : ∀ k m, q (f k m) = false) :
    (newEvents f old new).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  simp only [newEvents, List.mem_mapIdx] at he
  obtain ⟨k, _, rfl⟩ := he
  simp [hf]

/-- The responses in the HTTP history are the messages sent. -/
theorem answered_httpOf (c : Conn) (h : List NetEvent) :
    answered c (httpOf h) = (responsesOn c h).length := by
  rw [answered_eq]
  induction h using snocInduction with
  | nil =>
    have : responsesOn c [] = [] := by
      unfold responsesOn; exact messages_more parseResponse_stable (bs := []) (by decide)
    simp [this, httpOf, httpFrom]
  | snoc h e ih =>
    rw [httpOf_snoc, List.countP_append, ih]
    obtain ⟨l, hl⟩ := responsesOn_append c h [e]
    have other : sent c (h ++ [e]) = sent c h → (eventsAt h e).countP (isAnswer c) = 0 →
        (responsesOn c h).length + (eventsAt h e).countP (isAnswer c) =
          (responsesOn c (h ++ [e])).length := by
      intro hr h1; rw [h1]; simp [responsesOn, hr]
    cases e with
    | accept c' => exact other (by simp [sent_append, sent]) (by simp [eventsAt])
    | close c' => exact other (by simp [sent_append, sent]) (by simp [eventsAt])
    | recv c' d =>
      refine other (by simp [sent_append, sent]) (countP_newEvents_zero _ _ ?_)
      intro k m; cases m <;> rfl
    | send c' d =>
      by_cases hc : c' = c
      · subst hc
        simp only [eventsAt, newEvents, hl, List.drop_left, countP_answers]
        simp
      · refine other (by simp [sent_append, sent, hc]) (countP_newEvents_zero _ _ ?_)
        intro k m; cases m <;> simp [outEvent, isAnswer, hc]

/-! ## Finding a request in the history -/

theorem inEvent_mem (c : Conn) (h : List NetEvent) (k : Nat) (m : Option Request)
    (hk : (requestsOn c h)[k]? = some m) : inEvent c k m ∈ httpOf h := by
  induction h using snocInduction with
  | nil =>
    have : requestsOn c [] = [] := by
      unfold requestsOn; exact messages_more parseRequest_stable (bs := []) (by decide)
    simp [this] at hk
  | snoc h e ih =>
    rw [httpOf_snoc, List.mem_append]
    obtain ⟨l, hl, -⟩ := requestsOn_append c h [e]
    rcases Nat.lt_or_ge k (requestsOn c h).length with hlt | hge
    · left; apply ih
      rwa [hl, List.getElem?_append_left hlt] at hk
    · right
      rw [hl, List.getElem?_append_right hge] at hk
      have hne : l ≠ [] := by rintro rfl; simp at hk
      have hsame : received c (h ++ [e]) ≠ received c h := by
        intro hr
        have : requestsOn c (h ++ [e]) = requestsOn c h := by simp [requestsOn, hr]
        rw [this] at hl
        exact hne (by simpa using hl)
      cases e with
      | accept c' => exact absurd (by simp [received_append, received]) hsame
      | close c' => exact absurd (by simp [received_append, received]) hsame
      | send c' d => exact absurd (by simp [received_append, received]) hsame
      | recv c' d =>
        by_cases hc : c' = c
        · subst hc
          simp only [eventsAt, newEvents, hl, List.drop_left, List.mem_mapIdx]
          obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hk
          exact ⟨k - (requestsOn c' h).length, hlt, by rw [hget]; congr 1; omega⟩
        · exact absurd (by simp [received_append, received, hc]) hsame

/-! ## Receiving -/

/-- The requests that `d` completes on `c`, after the bytes `rs`. -/
def newRequests (rs d : Bytes) : List (Option Request) :=
  (messages parseRequest parseRequest_stable.lt (rs ++ d)).drop
    (messages parseRequest parseRequest_stable.lt rs).length

theorem httpOf_recv (h : List NetEvent) (c : Conn) (d : Bytes) :
    httpOf (h ++ [.recv c d]) = httpOf h ++
      (newRequests (received c h) d).mapIdx fun k m =>
        inEvent c ((messages parseRequest parseRequest_stable.lt (received c h)).length + k) m := by
  rw [httpOf_snoc]
  simp [eventsAt, newEvents, newRequests, requestsOn, received_append, received]

/-! ## Sending -/

/-- `ss` ends where a message ends: what follows is read afresh. -/
def Settled (ss : Bytes) : Prop :=
  ∀ x, messages parseResponse parseResponse_stable.lt (ss ++ x) =
    messages parseResponse parseResponse_stable.lt ss ++
      messages parseResponse parseResponse_stable.lt x

theorem settled_nil : Settled [] := fun x => by
  rw [List.nil_append, messages_more parseResponse_stable (bs := []) (by decide)]; rfl

section send
variable {v : Response} (hv : v.Valid) (hb : v.body.length < 2 ^ 64) (closing : Bool)
include hv hb

theorem messages_render (x : Bytes) :
    messages parseResponse parseResponse_stable.lt (v.render closing ++ x) =
      some v :: messages parseResponse parseResponse_stable.lt x :=
  messages_done parseResponse_stable (parseResponse_render closing hv hb x)

/-- A proper prefix of a response is not a message yet. -/
theorem messages_render_part {a b : Bytes} (hab : v.render closing = a ++ b) (hne : b ≠ []) :
    messages parseResponse parseResponse_stable.lt a = [] := by
  have hr := parseResponse_render closing hv hb []
  rw [List.append_nil, hab] at hr
  cases ha : parseResponse a with
  | more => exact messages_more parseResponse_stable ha
  | bad => rw [parseResponse_stable.bad b ha] at hr; cases hr
  | done m rest =>
    rw [parseResponse_stable.done b ha] at hr
    simp only [Parse.done.injEq, List.append_eq_nil_iff] at hr
    exact absurd hr.2.2 hne

/-- A piece of a response that is not the last adds nothing to the HTTP history. -/
theorem httpOf_send_part {h : List NetEvent} {c : Conn} {ss a d b : Bytes}
    (hs : sent c h = ss ++ a) (hss : Settled ss) (hr : v.render closing = a ++ d ++ b)
    (hne : b ≠ []) : httpOf (h ++ [.send c d]) = httpOf h := by
  have h1 := messages_render_part hv hb closing (a := a) (b := d ++ b) (by simpa using hr)
    (by simp [hne])
  have h2 := messages_render_part hv hb closing hr hne
  rw [httpOf_snoc]
  simp only [eventsAt, newEvents, responsesOn, sent_append, sent, ite_true, hs, List.append_nil,
    List.append_assoc]
  rw [hss, hss, h1, h2]
  simp

/-- The last piece adds the response. -/
theorem httpOf_send_last {h : List NetEvent} {c : Conn} {ss a d : Bytes}
    (hs : sent c h = ss ++ a) (hss : Settled ss) (hr : v.render closing = a ++ d) (hd : d ≠ []) :
    httpOf (h ++ [.send c d]) = httpOf h ++
      [.resp ⟨c, (messages parseResponse parseResponse_stable.lt ss).length⟩ v] := by
  have h1 := messages_render_part hv hb closing hr hd
  have h2 := messages_render hv hb closing []
  rw [List.append_nil, hr, messages_more parseResponse_stable (bs := []) (by decide)] at h2
  rw [httpOf_snoc]
  simp only [eventsAt, newEvents, responsesOn, sent_append, sent, ite_true, hs, List.append_nil,
    List.append_assoc]
  rw [hss, hss, h1, h2]
  simp [outEvent]

theorem Settled.render {ss : Bytes} (hss : Settled ss) : Settled (ss ++ v.render closing) := by
  intro x
  have h2 := messages_render hv hb closing []
  rw [List.append_nil, messages_more parseResponse_stable (bs := []) (by decide)] at h2
  rw [List.append_assoc, hss, hss, messages_render hv hb closing x, h2]
  simp

end send

/-- When the server may answer: `c` has more requests than responses. -/
theorem wf_resp {h : List NetEvent} {c : Conn} {v : Response} (wf : Wf (httpOf h))
    (hlt : (responsesOn c h).length < (requestsOn c h).length) :
    Wf (httpOf h ++ [.resp ⟨c, (responsesOn c h).length⟩ v]) := by
  rw [wf_snoc]
  exact ⟨wf, (answered_httpOf c h).symm, by simpa [(asked_httpOf c h).1] using hlt⟩

end Wandler
