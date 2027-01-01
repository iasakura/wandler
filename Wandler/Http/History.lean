/-
Histories: what a server has done, first as bytes, then as HTTP.

* `NetEvent` is one step of the network as the server sees it: a connection accepted, bytes
  received or sent, a connection closed. The network extension (`Wandler/Net`) records them,
  in one list for the whole server, so the order *between* connections is kept. Without it
  "this response came before that request" could not be said, nor linearizability.
* `Event` is one step of HTTP: a request arrived, a response left.
* `httpOf : List NetEvent → List Event` reads the second off the first. It is a function: an
  HTTP history is computed from bytes, never declared by ghost code. A request happens when
  its last byte is received, a response when its last byte is sent. Where a response ends
  depends on the method of the request that it answers (RFC 9112, 6.3), so a response is read
  with the requests that were received on its connection.
* `Wf` is what every HTTP history of a correct server satisfies, whatever the application.
  `wf_recv` says the clients cannot break it: only what the server sends can.
-/
module

public import Wandler.Http.Message

@[expose] public section

namespace Wandler

/-! ## Bytes -/

/-- A connection, by the number the network layer gave it. -/
abbrev Conn := BitVec 64

inductive NetEvent where
  | accept (c : Conn)
  | recv (c : Conn) (data : Bytes)
  | send (c : Conn) (data : Bytes)
  | close (c : Conn)
deriving Repr, DecidableEq

def NetEvent.conn : NetEvent → Conn
  | .accept c | .recv c _ | .send c _ | .close c => c

/-- `c` has not been used yet: nothing ever happened on it. -/
def Fresh (h : List NetEvent) (c : Conn) : Prop := ∀ e ∈ h, e.conn ≠ c

/-- Everything received on `c`. -/
def received (c : Conn) : List NetEvent → Bytes
  | [] => []
  | .recv c' d :: h => if c' = c then d ++ received c h else received c h
  | _ :: h => received c h

/-- Everything sent on `c`. -/
def sent (c : Conn) : List NetEvent → Bytes
  | [] => []
  | .send c' d :: h => if c' = c then d ++ sent c h else sent c h
  | _ :: h => sent c h

/-- `c` was accepted and the server has not closed it. -/
def IsOpen (h : List NetEvent) (c : Conn) : Prop := .accept c ∈ h ∧ .close c ∉ h

instance (h : List NetEvent) (c : Conn) : Decidable (IsOpen h c) := by
  unfold IsOpen; infer_instance

theorem Fresh.received {h : List NetEvent} {c : Conn} (hf : Fresh h c) : received c h = [] := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have := hf e (by simp)
    have ih := ih fun e he => hf e (by simp [he])
    cases e <;> simp_all [Wandler.received, NetEvent.conn]

theorem Fresh.sent {h : List NetEvent} {c : Conn} (hf : Fresh h c) : sent c h = [] := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have := hf e (by simp)
    have ih := ih fun e he => hf e (by simp [he])
    cases e <;> simp_all [Wandler.sent, NetEvent.conn]

/-! ## The messages in a byte stream -/

/-- The messages at the start of a stream, up to the first undecided one. `none` stands for
bytes that are not a message; nothing after them is read. -/
def messages {α : Type} (p : Bytes → Parse α)
    (hp : ∀ {bs a rest}, p bs = .done a rest → rest.length < bs.length) (bs : Bytes) :
    List (Option α) :=
  match _h : p bs with
  | .more => []
  | .bad => [none]
  | .done a rest => some a :: messages p hp rest
termination_by bs.length
decreasing_by exact hp _h

/-- A decision of `p` stands when more bytes arrive. -/
structure Stable {α : Type} (p : Bytes → Parse α) : Prop where
  lt : ∀ {bs a rest}, p bs = .done a rest → rest.length < bs.length
  bad : ∀ {bs} x, p bs = .bad → p (bs ++ x) = .bad
  done : ∀ {bs a rest} x, p bs = .done a rest → p (bs ++ x) = .done a (rest ++ x)

theorem parseRequest_stable : Stable parseRequest where
  lt {bs a rest} h := by
    unfold parseRequest at h
    split at h
    · cases h
    · cases h
    · next hp => cases h; exact parse_rest_lt readBody_stable hp
  bad {bs} x h := by
    unfold parseRequest at h ⊢
    split at h
    · cases h
    · next hp => rw [parse_append_bad readBody_stable x hp]
    · cases h
  done {bs a rest} x h := by
    unfold parseRequest at h ⊢
    split at h
    · cases h
    · cases h
    · next hp => cases h; rw [parse_append_done readBody_stable x hp]

theorem parseResponse_stable (method : Bytes) : Stable (parseResponse method) where
  lt {bs a rest} h := by
    unfold parseResponse at h
    split at h
    · cases h
    · cases h
    · next hp => cases h; exact parse_rest_lt readLength_stable hp
  bad {bs} x h := by
    unfold parseResponse at h ⊢
    split at h
    · cases h
    · next hp => rw [parse_append_bad readLength_stable x hp]
    · cases h
  done {bs a rest} x h := by
    unfold parseResponse at h ⊢
    split at h
    · cases h
    · cases h
    · next hp => cases h; rw [parse_append_done readLength_stable x hp]

section messages
variable {α : Type} {p : Bytes → Parse α} (S : Stable p)
include S

theorem messages_more {bs : Bytes} (h : p bs = .more) : messages p S.lt bs = [] := by
  rw [messages]; split <;> simp_all

theorem messages_bad {bs : Bytes} (h : p bs = .bad) : messages p S.lt bs = [none] := by
  rw [messages]; split <;> simp_all

theorem messages_done {bs rest : Bytes} {a : α} (h : p bs = .done a rest) :
    messages p S.lt bs = some a :: messages p S.lt rest := by
  rw [messages]; split <;> simp_all

/-- More bytes only add messages, and add none after bytes that are not a message. So how the
stream is cut into reads does not matter. -/
theorem messages_append (bs x : Bytes) :
    ∃ l, messages p S.lt (bs ++ x) = messages p S.lt bs ++ l ∧
      (none ∈ messages p S.lt bs → l = []) := by
  generalize hn : bs.length = n
  induction n using Nat.strongRecOn generalizing bs with
  | _ n ih =>
    cases h : p bs with
    | more => exact ⟨_, by rw [messages_more S h, List.nil_append], by simp [messages_more S h]⟩
    | bad => exact ⟨[], by rw [messages_bad S h, messages_bad S (S.bad x h)]; rfl, fun _ => rfl⟩
    | done a rest =>
      obtain ⟨l, hl, hnone⟩ := ih _ (hn ▸ S.lt h) rest rfl
      refine ⟨l, ?_, ?_⟩
      · rw [messages_done S h, messages_done S (S.done x h), hl]; rfl
      · rw [messages_done S h]; simpa using hnone

/-- `none` can only come last. -/
theorem messages_none_last (bs : Bytes) (l l' : List (Option α))
    (h : messages p S.lt bs = l ++ none :: l') : l' = [] := by
  generalize hn : bs.length = n
  induction n using Nat.strongRecOn generalizing bs l with
  | _ n ih =>
    cases hp : p bs with
    | more => rw [messages_more S hp] at h; simp at h
    | bad =>
      rw [messages_bad S hp] at h
      cases l <;> simp_all
    | done a rest =>
      rw [messages_done S hp] at h
      cases l with
      | nil => simp at h
      | cons m l =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih _ (hn ▸ S.lt hp) rest l h.2 rfl

end messages

/-- The requests received on `c`, in order. -/
def requestsOn (c : Conn) (h : List NetEvent) : List (Option Request) :=
  messages parseRequest parseRequest_stable.lt (received c h)

/-- The method of a message that was received: that of a request, and none for bytes that are not
a request. A response is read in the light of the method of the request that it answers. -/
def methodOf : Option Request → Bytes
  | some r => r.method
  | none => []

/-- The responses at the start of a stream, where `methods` are the methods of the messages that
they answer, in order. `none` stands for bytes that are not a response, or that were sent when no
message was left to answer; nothing after them is read. -/
def responses : List Bytes → Bytes → List (Option Response)
  | [], bs => if bs = [] then [] else [none]
  | method :: methods, bs =>
    match parseResponse method bs with
    | .more => []
    | .bad => [none]
    | .done v rest => some v :: responses methods rest

/-- The responses sent on `c`, in order: the `n`-th is read as the answer to the `n`-th message
received on `c`. -/
def responsesOn (c : Conn) (h : List NetEvent) : List (Option Response) :=
  responses ((requestsOn c h).map methodOf) (sent c h)

/-! ## HTTP -/

/-- The `seq`-th request on `conn`, counting from 0, and its response. HTTP/1.1 has no other
name for either: a response belongs to a request by its position. -/
structure ReqId where
  conn : Conn
  seq : Nat
deriving Repr, DecidableEq

inductive Event where
  /-- The request `i` arrived. -/
  | req (i : ReqId) (r : Request)
  /-- Bytes arrived where request `i` should be, and are not a request. -/
  | bad (i : ReqId)
  /-- The response to `i` left. -/
  | resp (i : ReqId) (v : Response)
  /-- The server sent bytes that are not a response. -/
  | junk (i : ReqId)
deriving Repr, DecidableEq

/-- The event of the `seq`-th message received on `c`. -/
def inEvent (c : Conn) (seq : Nat) : Option Request → Event
  | some r => .req ⟨c, seq⟩ r
  | none => .bad ⟨c, seq⟩

/-- The event of the `seq`-th message sent on `c`. -/
def outEvent (c : Conn) (seq : Nat) : Option Response → Event
  | some v => .resp ⟨c, seq⟩ v
  | none => .junk ⟨c, seq⟩

/-- The messages of `new` that are not in `old`, numbered from `old.length`. -/
def newEvents {α : Type} (f : Nat → Option α → Event) (old new : List (Option α)) : List Event :=
  (new.drop old.length).mapIdx fun k m => f (old.length + k) m

/-- The server has sent on `c` what it may not send: at some time (`h.take n` is the history after
its first `n` events), what it had sent was not responses to the requests that had arrived. -/
def SentJunk (c : Conn) (h : List NetEvent) : Prop :=
  ∃ n ≤ h.length, none ∈ responsesOn c (h.take n)

instance (c : Conn) (h : List NetEvent) : Decidable (SentJunk c h) := by
  unfold SentJunk; infer_instance

/-- The HTTP events of the network event `e` after the history `h`: the messages it completes.
Nothing is read of what the server sends on a connection after it has sent what it may not send.
So bytes that it sent before the request that they would answer stay what they were, and are
not read again as a response when that request arrives. -/
def eventsAt (h : List NetEvent) (e : NetEvent) : List Event :=
  match e with
  | .recv c _ => newEvents (inEvent c) (requestsOn c h) (requestsOn c (h ++ [e]))
  | .send c _ =>
    if SentJunk c h then []
    else newEvents (outEvent c) (responsesOn c h) (responsesOn c (h ++ [e]))
  | .accept _ | .close _ => []

def httpFrom (past : List NetEvent) : List NetEvent → List Event
  | [] => []
  | e :: h => eventsAt past e ++ httpFrom (past ++ [e]) h

/-- The HTTP history of a history of bytes. -/
def httpOf (h : List NetEvent) : List Event := httpFrom [] h

theorem httpFrom_append (past h h' : List NetEvent) :
    httpFrom past (h ++ h') = httpFrom past h ++ httpFrom (past ++ h) h' := by
  induction h generalizing past with
  | nil => simp [httpFrom]
  | cons e h ih => simp [httpFrom, ih, List.append_assoc]

theorem httpOf_snoc (h : List NetEvent) (e : NetEvent) :
    httpOf (h ++ [e]) = httpOf h ++ eventsAt h e := by
  simp [httpOf, httpFrom_append, httpFrom]

/-! ## Well-formed histories -/

/-- How many requests (or bytes in place of one) arrived on `c`. -/
def asked (c : Conn) (H : List Event) : Nat :=
  H.countP fun
    | .req i _ | .bad i => i.conn = c
    | _ => false

/-- How many responses left on `c`. -/
def answered (c : Conn) (H : List Event) : Nat :=
  H.countP fun
    | .resp i _ | .junk i => i.conn = c
    | _ => false

/-- Something other than a request arrived on `c`. -/
def broken (c : Conn) (H : List Event) : Bool :=
  H.any fun
    | .bad i => i.conn = c
    | _ => false

/-- What may happen next. Requests on a connection are numbered in order, with none after bytes
that are not a request. A response goes to the oldest unanswered request of its connection, so
every request gets at most one, in order, and never early. The server sends nothing else. -/
def Allowed (H : List Event) : Event → Prop
  | .req i _ | .bad i => i.seq = asked i.conn H ∧ broken i.conn H = false
  | .resp i _ => i.seq = answered i.conn H ∧ i.seq < asked i.conn H
  | .junk _ => False

instance (H : List Event) (e : Event) : Decidable (Allowed H e) := by
  cases e <;> unfold Allowed <;> infer_instance

def WfFrom (past : List Event) : List Event → Prop
  | [] => True
  | e :: H => Allowed past e ∧ WfFrom (past ++ [e]) H

instance decWfFrom : (past H : List Event) → Decidable (WfFrom past H)
  | _, [] => .isTrue trivial
  | past, e :: H => @instDecidableAnd _ _ _ (decWfFrom (past ++ [e]) H)

/-- Every event was allowed when it happened. -/
def Wf (H : List Event) : Prop := WfFrom [] H

instance (H : List Event) : Decidable (Wf H) := decWfFrom [] H

theorem wfFrom_append (past H H' : List Event) :
    WfFrom past (H ++ H') ↔ WfFrom past H ∧ WfFrom (past ++ H) H' := by
  induction H generalizing past with
  | nil => simp [WfFrom]
  | cons e H ih => simp [WfFrom, ih, and_assoc]

theorem wf_append (H H' : List Event) : Wf (H ++ H') ↔ Wf H ∧ WfFrom H H' := by
  simp [Wf, wfFrom_append]

theorem wf_snoc (H : List Event) (e : Event) : Wf (H ++ [e]) ↔ Wf H ∧ Allowed H e := by
  simp [wf_append, WfFrom]

/-! ## Turns -/

/-- It is the turn of the request `i`: it is the oldest of its connection that has no response.
The handler for `i` is called only then, so the handlers of one connection run one after the
other, in the order of the requests. -/
def InTurn (H : List Event) (i : ReqId) : Prop := i.seq = answered i.conn H

instance (H : List Event) (i : ReqId) : Decidable (InTurn H i) := by
  unfold InTurn; infer_instance

theorem answered_append (c : Conn) (H H' : List Event) :
    answered c (H ++ H') = answered c H + answered c H' := List.countP_append

theorem snocInduction {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l a, P l → P (l ++ [a])) (l : List α) : P l := by
  have : ∀ l : List α, P l.reverse := fun l => by
    induction l with
    | nil => exact nil
    | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using this l.reverse

/-- The responses of a connection are numbered without gaps. -/
theorem answered_iff {H : List Event} (wf : Wf H) (i : ReqId) :
    i.seq < answered i.conn H ↔ ∃ v, .resp i v ∈ H := by
  induction H using snocInduction with
  | nil => simp [answered]
  | snoc H e ih =>
    obtain ⟨wf, ha⟩ := (wf_snoc _ _).1 wf
    have ih := ih wf
    rw [answered_append]
    have other : (∀ v, e ≠ .resp i v) → answered i.conn [e] = 0 →
        (i.seq < answered i.conn H + answered i.conn [e] ↔ ∃ v, .resp i v ∈ H ++ [e]) := by
      intro h1 h2
      rw [h2, Nat.add_zero, ih]
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨v, h⟩ => ⟨v, .inl h⟩, fun ⟨v, h⟩ => ⟨v, h.resolve_right fun h => h1 v h.symm⟩⟩
    cases e with
    | req j r => exact other (by simp) (by simp [answered])
    | bad j => exact other (by simp) (by simp [answered])
    | junk j => exact absurd ha (by simp [Allowed])
    | resp j w =>
      by_cases hc : j.conn = i.conn
      · have h1 : answered i.conn [.resp j w] = 1 := by simp [answered, hc]
        have hj : j.seq = answered i.conn H := by rw [← hc]; exact ha.1
        rw [h1]
        by_cases hs : i.seq = j.seq
        · have : i = j := by cases i; cases j; simp_all
          subst this
          exact ⟨fun _ => ⟨w, by simp⟩, fun _ => by omega⟩
        · have hne : ∀ v, .resp i v ∈ H ++ [.resp j w] ↔ .resp i v ∈ H := by
            intro v
            simp only [List.mem_append, List.mem_singleton, Event.resp.injEq]
            exact ⟨fun h => h.resolve_right fun h => hs (by rw [h.1]), .inl⟩
          simp only [hne, ← ih]
          omega
      · exact other (fun v h => hc (by cases h; rfl)) (by simp [answered, hc])

/-- What a turn means: every earlier request of the connection has its response, and this one
does not. -/
theorem inTurn_iff {H : List Event} (wf : Wf H) (i : ReqId) :
    InTurn H i ↔ (∀ k < i.seq, ∃ v, .resp ⟨i.conn, k⟩ v ∈ H) ∧ ∀ v, .resp i v ∉ H := by
  have here := answered_iff wf i
  constructor
  · intro h
    unfold InTurn at h
    refine ⟨fun k hk => (answered_iff wf ⟨i.conn, k⟩).1 (by simp only; omega), fun v hv => ?_⟩
    have := here.2 ⟨v, hv⟩
    omega
  · rintro ⟨h1, h2⟩
    unfold InTurn
    have h3 : ¬ i.seq < answered i.conn H := fun h => (here.1 h).elim h2
    have h4 : ¬ answered i.conn H < i.seq := fun h =>
      absurd ((answered_iff wf ⟨i.conn, answered i.conn H⟩).2 (h1 _ h)) (by simp)
    omega

/-! ## Clients cannot break well-formedness -/

theorem received_append (c : Conn) (h h' : List NetEvent) :
    received c (h ++ h') = received c h ++ received c h' := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp only [List.cons_append, received, ih]; split <;> simp

theorem sent_append (c : Conn) (h h' : List NetEvent) :
    sent c (h ++ h') = sent c h ++ sent c h' := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp only [List.cons_append, sent, ih]; split <;> simp

theorem requestsOn_append (c : Conn) (h h' : List NetEvent) :
    ∃ l, requestsOn c (h ++ h') = requestsOn c h ++ l ∧ (none ∈ requestsOn c h → l = []) := by
  unfold requestsOn
  rw [received_append]
  exact messages_append parseRequest_stable _ _

/-- An event about a request on `c`. -/
def isAsk (c : Conn) : Event → Bool
  | .req i _ | .bad i => i.conn = c
  | _ => false

def isBad (c : Conn) : Event → Bool
  | .bad i => i.conn = c
  | _ => false

theorem asked_eq (c : Conn) (H : List Event) : asked c H = H.countP (isAsk c) := by
  unfold asked; congr 1

theorem broken_eq (c : Conn) (H : List Event) : broken c H = H.any (isBad c) := by
  unfold broken; congr 1

theorem countP_asks (c : Conn) (n : Nat) (l : List (Option Request)) :
    (l.mapIdx fun k m => inEvent c (n + k) m).countP (isAsk c) = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons m l ih =>
    have := ih (n + 1)
    simp only [Nat.add_assoc, Nat.add_comm 1] at this
    rw [List.mapIdx_cons, List.countP_cons, this]
    cases m <;> simp [inEvent, isAsk]

theorem any_asks (c : Conn) (n : Nat) (l : List (Option Request)) :
    (l.mapIdx fun k m => inEvent c (n + k) m).any (isBad c) = l.any Option.isNone := by
  induction l generalizing n with
  | nil => rfl
  | cons m l ih =>
    have := ih (n + 1)
    simp only [Nat.add_assoc, Nat.add_comm 1] at this
    rw [List.mapIdx_cons, List.any_cons, List.any_cons, this]
    cases m <;> simp [inEvent, isBad]

/-- Events that are not about requests on `c` do not count. -/
theorem asks_none {c : Conn} {α : Type} {f : Nat → Option α → Event} (old new : List (Option α))
    (hf : ∀ k m, isAsk c (f k m) = false) :
    (newEvents f old new).countP (isAsk c) = 0 ∧ (newEvents f old new).any (isBad c) = false := by
  have key : ∀ e ∈ newEvents f old new, isAsk c e = false := by
    intro e he
    simp only [newEvents, List.mem_mapIdx] at he
    obtain ⟨k, _, rfl⟩ := he
    exact hf _ _
  constructor
  · rw [List.countP_eq_zero]; intro e he; simp [key e he]
  · rw [List.any_eq_false]; intro e he
    have := key e he
    cases e <;> simp_all [isAsk, isBad]

/-- The requests in the HTTP history are the messages received. -/
theorem asked_httpOf (c : Conn) (h : List NetEvent) :
    asked c (httpOf h) = (requestsOn c h).length ∧
      broken c (httpOf h) = (requestsOn c h).any Option.isNone := by
  rw [asked_eq, broken_eq]
  induction h using snocInduction with
  | nil =>
    have : requestsOn c [] = [] := by
      unfold requestsOn; exact messages_more parseRequest_stable (bs := []) (by decide)
    simp [this, httpOf, httpFrom]
  | snoc h e ih =>
    rw [httpOf_snoc, List.countP_append, List.any_append, ih.1, ih.2]
    obtain ⟨l, hl, -⟩ := requestsOn_append c h [e]
    have other : received c (h ++ [e]) = received c h →
        (eventsAt h e).countP (isAsk c) = 0 ∧ (eventsAt h e).any (isBad c) = false →
        (requestsOn c h).length + (eventsAt h e).countP (isAsk c) =
          (requestsOn c (h ++ [e])).length ∧
        ((requestsOn c h).any Option.isNone || (eventsAt h e).any (isBad c)) =
          (requestsOn c (h ++ [e])).any Option.isNone := by
      intro hr ⟨h1, h2⟩
      rw [h1, h2]; simp [requestsOn, hr]
    cases e with
    | accept c' => exact other (by simp [received_append, received]) (by simp [eventsAt])
    | close c' => exact other (by simp [received_append, received]) (by simp [eventsAt])
    | send c' d =>
      refine other (by simp [received_append, received]) ?_
      simp only [eventsAt]
      split
      · exact ⟨rfl, rfl⟩
      · exact asks_none _ _ fun k m => by cases m <;> rfl
    | recv c' d =>
      by_cases hc : c' = c
      · subst hc
        simp only [eventsAt, newEvents, hl, List.drop_left, countP_asks, any_asks]
        simp
      · refine other (by simp [received_append, received, hc]) (asks_none _ _ ?_)
        intro k m; cases m <;> simp [inEvent, isAsk, hc]

theorem wfFrom_asks (c : Conn) (l : List (Option Request)) (H : List Event)
    (hb : l ≠ [] → broken c H = false) (hl : ∀ a b, l = a ++ none :: b → b = []) :
    WfFrom H (l.mapIdx fun k m => inEvent c (asked c H + k) m) := by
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
        | none => exact absurd (hl [] l rfl) hne
        | some r => simp [inEvent, isBad]
      · intro a b hab
        exact hl (m :: a) b (by rw [hab]; rfl)

/-- Whatever arrives, a well-formed history stays well-formed. -/
theorem wf_recv {h : List NetEvent} (c : Conn) (d : Bytes) (wf : Wf (httpOf h)) :
    Wf (httpOf (h ++ [.recv c d])) := by
  rw [httpOf_snoc, wf_append]
  refine ⟨wf, ?_⟩
  obtain ⟨l, hl, hnone⟩ := requestsOn_append c h [.recv c d]
  obtain ⟨ha, hb⟩ := asked_httpOf c h
  simp only [eventsAt, newEvents, hl, List.drop_left]
  rw [← ha]
  refine wfFrom_asks c l _ ?_ ?_
  · intro hne
    rw [hb]
    cases hany : (requestsOn c h).any Option.isNone with
    | false => rfl
    | true =>
      obtain ⟨m, hm, hm'⟩ := List.any_eq_true.1 hany
      cases m with
      | none => exact absurd (hnone hm) hne
      | some _ => cases hm'
  · intro a b hab
    refine messages_none_last parseRequest_stable (received c (h ++ [.recv c d]))
      (requestsOn c h ++ a) b ?_
    change requestsOn c (h ++ [.recv c d]) = _
    rw [hl, hab, List.append_assoc]

theorem wf_accept {h : List NetEvent} (c : Conn) (wf : Wf (httpOf h)) :
    Wf (httpOf (h ++ [.accept c])) := by
  simpa [httpOf_snoc, eventsAt] using wf

theorem wf_close {h : List NetEvent} (c : Conn) (wf : Wf (httpOf h)) :
    Wf (httpOf (h ++ [.close c])) := by
  simpa [httpOf_snoc, eventsAt] using wf

theorem wf_nil : Wf (httpOf []) := trivial

end Wandler
