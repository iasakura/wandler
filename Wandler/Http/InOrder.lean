/-
The order of HTTP/1.1, and what it gives with `Wf`.

* `inOrder_httpOf`: what `httpOf` reads is in order, whatever the bytes. The order is how HTTP/1.1
  names its messages, so neither the clients nor the server can break it.
* `wf_recv`, `wf_resp`: clients cannot make a history ill-formed, and the server keeps it
  well-formed when it answers a request that has arrived.
* `inTurn_iff`: what a turn means.
* `wf_inOrder_iff`: together, `Wf` and `InOrder` say that a response goes to the oldest unanswered
  request of its connection.
-/
module

public import Wandler.Http.Progress

@[expose] public section

namespace Wandler

variable {limits : Limits}

/-! ## Names and numbers -/

/-- The requests of a connection are numbered without gaps. -/
theorem arrived_iff {H : List Event} (order : InOrder H) (i : ReqId) :
    Arrived H i ↔ i.seq < asked i.conn H := by
  induction H using snocInduction with
  | nil => simp [Arrived, asked]
  | snoc H e ih =>
    obtain ⟨order, place⟩ := (inOrder_snoc _ _).1 order
    have ih := ih order
    rw [arrived_append, asked_append, ih]
    have other : ¬ Arrived [e] i → asked i.conn [e] = 0 →
        (i.seq < asked i.conn H ∨ Arrived [e] i ↔ i.seq < asked i.conn H + asked i.conn [e]) := by
      intro h1 h2
      rw [h2, Nat.add_zero]
      exact ⟨fun h => h.resolve_right h1, .inl⟩
    have ask : ∀ j : ReqId, j.seq = asked j.conn H → (Arrived [e] i ↔ j = i) →
        asked i.conn [e] = (if j.conn = i.conn then 1 else 0) →
        (i.seq < asked i.conn H ∨ Arrived [e] i ↔ i.seq < asked i.conn H + asked i.conn [e]) := by
      intro j hj h1 h2
      rw [h1, h2]
      by_cases hc : j.conn = i.conn
      · rw [ite_eq_left hc]
        rw [hc] at hj
        constructor
        · rintro (h | rfl) <;> omega
        · intro h
          by_cases hs : i.seq = j.seq
          · exact .inr (by cases i; cases j; simp_all)
          · exact .inl (by omega)
      · rw [ite_eq_right hc, Nat.add_zero]
        exact ⟨fun h => h.resolve_right fun h => hc (by rw [h]), .inl⟩
    cases e with
    | req j r => exact ask j place.1 (by simp [Arrived, eq_comm]) (by simp [asked])
    | bad j _ => exact ask j place.1 (by simp [Arrived, eq_comm]) (by simp [asked])
    | resp j v => exact other (by simp [Arrived]) (by simp [asked])
    | junk j => exact other (by simp [Arrived]) (by simp [asked])

/-- A response is counted. -/
theorem responded_lt {H : List Event} (order : InOrder H) {i : ReqId} (sent : Responded H i) :
    i.seq < answered i.conn H := by
  induction H using snocInduction with
  | nil => obtain ⟨_, h⟩ := sent; cases h
  | snoc H e ih =>
    obtain ⟨order, place⟩ := (inOrder_snoc _ _).1 order
    obtain ⟨v, sent⟩ := sent
    rw [answered_append]
    rcases List.mem_append.1 sent with sent | sent
    · have := ih order ⟨v, sent⟩; omega
    · cases List.mem_singleton.1 sent
      have h1 : i.seq = answered i.conn H := place
      have h2 : answered i.conn [.resp i v] = 1 := by simp [answered]
      omega

/-- The responses of a connection are numbered without gaps. -/
theorem answered_iff {H : List Event} (wf : Wf H) (order : InOrder H) (i : ReqId) :
    i.seq < answered i.conn H ↔ ∃ v, .resp i v ∈ H := by
  refine ⟨?_, responded_lt order⟩
  induction H using snocInduction with
  | nil => simp [answered]
  | snoc H e ih =>
    obtain ⟨wf, allowed⟩ := (wf_snoc _ _).1 wf
    obtain ⟨order, place⟩ := (inOrder_snoc _ _).1 order
    have ih := ih wf order
    rw [answered_append]
    intro h
    have other : answered i.conn [e] = 0 → ∃ v, .resp i v ∈ H ++ [e] := fun h0 =>
      let ⟨v, hv⟩ := ih (by omega); ⟨v, List.mem_append_left _ hv⟩
    cases e with
    | req j r => exact other (by simp [answered])
    | bad j _ => exact other (by simp [answered])
    | junk j => exact allowed.elim
    | resp j w =>
      by_cases hc : j.conn = i.conn
      · have h1 : answered i.conn [.resp j w] = 1 := by simp [answered, hc]
        have hj : j.seq = answered i.conn H := by rw [← hc]; exact place
        by_cases hs : i.seq = j.seq
        · have : i = j := by cases i; cases j; simp_all
          subst this
          exact ⟨w, by simp⟩
        · obtain ⟨v, hv⟩ := ih (by omega)
          exact ⟨v, List.mem_append_left _ hv⟩
      · exact other (by simp [answered, hc])

/-- What a turn means: every earlier request of the connection has its response, and this one
does not. -/
theorem inTurn_iff {H : List Event} (wf : Wf H) (order : InOrder H) (i : ReqId) :
    InTurn H i ↔ (∀ k < i.seq, ∃ v, .resp ⟨i.conn, k⟩ v ∈ H) ∧ ∀ v, .resp i v ∉ H := by
  have here := answered_iff wf order i
  constructor
  · intro h
    unfold InTurn at h
    refine ⟨fun k hk => (answered_iff wf order ⟨i.conn, k⟩).1 (by simp only; omega),
      fun v hv => ?_⟩
    have := here.2 ⟨v, hv⟩
    omega
  · rintro ⟨h1, h2⟩
    unfold InTurn
    have h3 : ¬ i.seq < answered i.conn H := fun h => (here.1 h).elim h2
    have h4 : ¬ answered i.conn H < i.seq := fun h =>
      absurd ((answered_iff wf order ⟨i.conn, answered i.conn H⟩).2 (h1 _ h)) (by simp)
    omega

/-! ## What is read is in order -/

theorem inOrderFrom_asks (c : Conn) (l : List (Except Refusal Request)) (H : List Event)
    (hb : l ≠ [] → broken c H = false) (hl : ∀ a b why, l = a ++ .error why :: b → b = []) :
    InOrderFrom H (l.mapIdx fun k m => inEvent c (asked c H + k) m) := by
  induction l generalizing H with
  | nil => trivial
  | cons m l ih =>
    rw [List.mapIdx_cons]
    refine ⟨?_, ?_⟩
    · cases m <;> exact ⟨rfl, hb (by simp)⟩
    · have hasked : asked c (H ++ [inEvent c (asked c H + 0) m]) = asked c H + 1 := by
        rw [asked_eq, List.countP_append, ← asked_eq]
        cases m <;> simp [inEvent, isAsk]
      have := ih (H ++ [inEvent c (asked c H + 0) m]) ?_ ?_
      · rw [hasked] at this
        simpa only [Nat.add_assoc, Nat.add_comm 1] using this
      · intro hne
        rw [broken_eq, List.any_append, ← broken_eq, hb (by simp)]
        cases m with
        | error why => exact absurd (hl [] l why rfl) hne
        | ok r => simp [inEvent, isBad]
      · intro a b why hab
        exact hl (m :: a) b why (by rw [hab]; rfl)

theorem inOrderFrom_answers (c : Conn) (l : List (Option Response)) (H : List Event) :
    InOrderFrom H (l.mapIdx fun k m => outEvent c (answered c H + k) m) := by
  induction l generalizing H with
  | nil => trivial
  | cons m l ih =>
    rw [List.mapIdx_cons]
    refine ⟨by cases m <;> rfl, ?_⟩
    have hanswered : answered c (H ++ [outEvent c (answered c H + 0) m]) = answered c H + 1 := by
      rw [answered_append]
      cases m <;> simp [outEvent, answered]
    have := ih (H ++ [outEvent c (answered c H + 0) m])
    rw [hanswered] at this
    simpa only [Nat.add_assoc, Nat.add_comm 1] using this

/-- What `httpOf` reads is in order, whatever the bytes: it numbers the messages of a connection by
their position. -/
theorem inOrder_httpOf (limits : Limits) (h : List NetEvent) : InOrder (httpOf limits h) := by
  induction h using snocInduction with
  | nil => trivial
  | snoc h e order =>
    rw [httpOf_snoc, inOrder_append]
    refine ⟨order, ?_⟩
    cases e with
    | accept c => trivial
    | close c => trivial
    | recv c d =>
      obtain ⟨l, hl, hnone⟩ := requestsOn_append limits c h [.recv c d]
      obtain ⟨ha, hb⟩ := asked_httpOf limits c h
      simp only [eventsAt, newEvents, hl, List.drop_left]
      rw [← ha]
      refine inOrderFrom_asks c l _ ?_ ?_
      · intro hne
        rw [hb]
        cases hany : (requestsOn limits c h).any isError with
        | false => rfl
        | true =>
          obtain ⟨m, hm, hm'⟩ := List.any_eq_true.1 hany
          cases m with
          | error why => exact absurd (hnone ⟨why, hm⟩) hne
          | ok _ => cases hm'
      · intro a b why hab
        refine messages_error_last (parseRequest_stable (limits := limits))
          (received c (h ++ [.recv c d]))
          (requestsOn limits c h ++ a) b why ?_
        change requestsOn limits c (h ++ [.recv c d]) = _
        rw [hl, hab, List.append_assoc]
    | send c d =>
      obtain ⟨l, hl⟩ := responsesOn_send limits c h d
      rw [eventsAt_send hl]
      split
      · trivial
      · next notJunk =>
        rw [← answered_of_not_sentJunk c h notJunk]
        exact inOrderFrom_answers c l _

/-! ## Clients cannot break well-formedness -/

/-- A request, or bytes in place of one. -/
def Event.isArrival : Event → Bool
  | .req _ _ | .bad _ _ => true
  | _ => false

/-- In a history that is in order, the name of what arrives is new. -/
theorem wfFrom_arrivals {H new : List Event} (order : InOrder (H ++ new))
    (arrivals : ∀ e ∈ new, e.isArrival = true) : WfFrom H new := by
  induction new generalizing H with
  | nil => trivial
  | cons e new ih =>
    rw [List.append_cons] at order
    refine ⟨?_, ih order fun e he => arrivals e (List.mem_cons_of_mem _ he)⟩
    obtain ⟨before, place⟩ := (inOrder_snoc _ _).1 ((inOrder_append _ _).1 order).1
    have isArrival := arrivals e (List.mem_cons_self)
    cases e with
    | req i r => exact fun h => by have := (arrived_iff before i).1 h; have := place.1; omega
    | bad i _ => exact fun h => by have := (arrived_iff before i).1 h; have := place.1; omega
    | resp i v => cases isArrival
    | junk i => cases isArrival

/-- Whatever arrives, a well-formed history stays well-formed. -/
theorem wf_recv {h : List NetEvent} (c : Conn) (d : Bytes) (wf : Wf (httpOf limits h)) :
    Wf (httpOf limits (h ++ [.recv c d])) := by
  have order := inOrder_httpOf limits (h ++ [.recv c d])
  rw [httpOf_snoc] at order ⊢
  refine (wf_append _ _).2 ⟨wf, wfFrom_arrivals order fun e he => ?_⟩
  simp only [eventsAt, newEvents, List.mem_mapIdx] at he
  obtain ⟨k, _, rfl⟩ := he
  generalize (List.drop _ _)[k] = m
  cases m <;> rfl

/-- When the server may answer: `c` has more requests than responses. -/
theorem wf_resp {h : List NetEvent} {c : Conn} {v : Response} (wf : Wf (httpOf limits h))
    (hlt : (responsesOn limits c h).length < (requestsOn limits c h).length) :
    Wf (httpOf limits h ++ [.resp ⟨c, (responsesOn limits c h).length⟩ v]) := by
  have order := inOrder_httpOf limits h
  refine (wf_snoc _ _).2 ⟨wf, (arrived_iff order _).2 ?_, fun sent => ?_⟩
  · simpa [(asked_httpOf limits c h).1] using hlt
  · have := responded_lt order sent
    simp only [(answered_httpOf c h wf).1] at this
    omega

/-! ## The two conditions together -/

/-- What may happen next in HTTP/1.1, in one condition. Requests on a connection are numbered in
order, with none after bytes that are not a request. A response goes to the oldest unanswered
request of its connection, so every request gets at most one, in order, and never early. The server
sends nothing else. -/
def AllowedInOrder (H : List Event) : Event → Prop
  | .req i _ | .bad i _ => i.seq = asked i.conn H ∧ broken i.conn H = false
  | .resp i _ => i.seq = answered i.conn H ∧ i.seq < asked i.conn H
  | .junk _ => False

/-- One more event keeps a history well-formed and in order exactly if it is `AllowedInOrder`. -/
theorem wf_inOrder_snoc (H : List Event) (e : Event) :
    Wf (H ++ [e]) ∧ InOrder (H ++ [e]) ↔ (Wf H ∧ InOrder H) ∧ AllowedInOrder H e := by
  rw [wf_snoc, inOrder_snoc]
  constructor
  · rintro ⟨⟨wf, allowed⟩, order, place⟩
    refine ⟨⟨wf, order⟩, ?_⟩
    cases e with
    | req i r => exact place
    | bad i _ => exact place
    | resp i v => exact ⟨place, (arrived_iff order i).1 allowed.1⟩
    | junk i => exact allowed
  · rintro ⟨⟨wf, order⟩, allowed⟩
    refine ⟨⟨wf, ?_⟩, order, ?_⟩
    · cases e with
      | req i r => exact fun h => by have := (arrived_iff order i).1 h; have := allowed.1; omega
      | bad i _ => exact fun h => by have := (arrived_iff order i).1 h; have := allowed.1; omega
      | resp i v =>
        exact ⟨(arrived_iff order i).2 allowed.2, fun h => by
          have := responded_lt order h; have := allowed.1; omega⟩
      | junk i => exact allowed
    · cases e with
      | req i r => exact allowed
      | bad i _ => exact allowed
      | resp i v => exact allowed.1
      | junk i => exact allowed.elim

/-- A connection has at most as many responses as requests. -/
theorem answered_le_asked {H : List Event} (wf : Wf H) (order : InOrder H) (c : Conn) :
    answered c H ≤ asked c H := by
  induction H using snocInduction with
  | nil => simp [answered]
  | snoc H e ih =>
    obtain ⟨⟨wf, order⟩, allowed⟩ := (wf_inOrder_snoc H e).1 ⟨wf, order⟩
    have ih := ih wf order
    rw [answered_append, asked_append]
    cases e with
    | req i r => simp only [answered, asked, List.countP_singleton] at ih ⊢; simp; omega
    | bad i _ => simp only [answered, asked, List.countP_singleton] at ih ⊢; simp; omega
    | junk i => exact allowed.elim
    | resp i v =>
      by_cases hc : i.conn = c
      · subst hc
        have h1 : i.seq = answered i.conn H := allowed.1
        have h2 : i.seq < asked i.conn H := allowed.2
        have h3 : answered i.conn [.resp i v] = 1 := by simp [answered]
        omega
      · have h3 : answered c [.resp i v] = 0 := by simp [answered, hc]
        omega

/-- A history is well-formed and in order exactly if each of its events was `AllowedInOrder` when
it happened. -/
theorem wf_inOrder_iff (H : List Event) :
    Wf H ∧ InOrder H ↔
      ∀ (before : List Event) (e : Event) (after : List Event),
        H = before ++ e :: after → AllowedInOrder before e := by
  induction H using snocInduction with
  | nil => exact ⟨fun _ before e after h => by simp at h, fun _ => ⟨trivial, trivial⟩⟩
  | snoc H last ih =>
    rw [wf_inOrder_snoc, ih]
    constructor
    · rintro ⟨earlier, here⟩ before e after split
      induction after using snocInduction with
      | nil =>
        obtain ⟨rfl, h⟩ := List.append_inj' split rfl
        cases h
        exact here
      | snoc after x _ =>
        rw [← List.cons_append, ← List.append_assoc] at split
        exact earlier before e after (List.append_inj' split rfl).1
    · intro all
      exact ⟨fun before e after split => all before e (after ++ [last]) (by rw [split]; simp),
        all H last [] rfl⟩

end Wandler
