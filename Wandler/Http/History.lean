/-
Histories: what a server has done, first as bytes, then as HTTP.

* `NetEvent` is one step of the network as the server sees it: a connection accepted, bytes
  received or sent, a connection closed. The network extension (`Wandler/Net`) records them,
  in one list for the whole server, so the order *between* connections is kept. Without it
  "this response came before that request" could not be said, nor linearizability.
* `Event` is one step of HTTP: a request arrived, a response left.
* `httpOf : Limits → List NetEvent → List Event` reads the second off the first. It is a function:
  an HTTP history is computed from bytes, never declared by ghost code. A request happens when its
  last byte is received, a response when its last byte is sent. Which bytes are too long to be a
  request depends on the limits of the server. Where a response ends depends on the method of the
  request that it answers (RFC 9112, 6.3), and only a client of HTTP/1.1 may get chunks (6.1), so a
  response is read with the requests that were received on its connection (`turns`). The interim
  response `100 Continue` is not the answer to a request, so it is no event where a client may wait
  for it. Anywhere else it is `junk`.
* `Wf` is what every HTTP history of a correct server satisfies, whatever the application and
  whatever the version of HTTP. `InOrder` is what HTTP/1.1 adds: the name of a message is its
  position. `wf_recv` in `Wandler/Http/InOrder.lean` says the clients cannot break `Wf`: only what
  the server sends can.
-/
module

public import Wandler.Http.Message

@[expose] public section

namespace Wandler

/-! ## Bytes -/

/-- A run of a server: one node, from one of its starts until it crashes. Several nodes may serve
together, and each may crash and start again. -/
structure Run where
  /-- Which node. Nodes that serve together have different numbers. -/
  node : Nat
  /-- How often the node had started before. -/
  starts : Nat
deriving Repr, DecidableEq, Inhabited

/-- The run of the same node after a crash. -/
def Run.next (run : Run) : Run := ⟨run.node, run.starts + 1⟩

/-- A connection: the run of the server that accepted it, and the number that the network layer
gave it in that run. A server that has crashed and started again gives out the same numbers, and so
does another node, so the number alone is not a name. The program sees only the number. -/
structure Conn where
  run : Run
  number : BitVec 64
deriving Repr, DecidableEq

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

/-- The messages at the start of a stream, up to the first undecided one. `.error why` stands for
bytes that are refused; nothing after them is read. -/
def messages {α : Type} (p : Bytes → Parse α)
    (hp : ∀ {bs a rest}, p bs = .done a rest → rest.length < bs.length) (bs : Bytes) :
    List (Except Refusal α) :=
  match _h : p bs with
  | .more => []
  | .bad why => [.error why]
  | .done a rest => .ok a :: messages p hp rest
termination_by bs.length
decreasing_by exact hp _h

/-- A decision of `p` stands when more bytes arrive. -/
structure Stable {α : Type} (p : Bytes → Parse α) : Prop where
  lt : ∀ {bs a rest}, p bs = .done a rest → rest.length < bs.length
  bad : ∀ {bs why} x, p bs = .bad why → p (bs ++ x) = .bad why
  done : ∀ {bs a rest} x, p bs = .done a rest → p (bs ++ x) = .done a (rest ++ x)

theorem parseRequest_stable {limits : Limits} : Stable (parseRequest limits) where
  lt {bs a rest} h := by
    unfold parseRequest at h
    split at h
    · cases h
    · cases h
    · next hp => cases h; exact parse_rest_lt readBody_stable hp
  bad {bs why} x h := by
    unfold parseRequest at h ⊢
    split at h
    · cases h
    · next hp => cases h; rw [parse_append_bad readBody_stable x hp]
    · cases h
  done {bs a rest} x h := by
    unfold parseRequest at h ⊢
    split at h
    · cases h
    · cases h
    · next hp => cases h; rw [parse_append_done readBody_stable x hp]

theorem parseRequest_nil {limits : Limits} : parseRequest limits [] = .more := by
  simp [parseRequest, parse, splitHead]

theorem parseResponse_stable (question : Question) : Stable (parseResponse question) where
  lt {bs a rest} h := by
    unfold parseResponse at h
    split at h
    · cases h
    · cases h
    · next hp => cases h; exact parse_rest_lt readResponseBody_stable hp
  bad {bs why} x h := by
    unfold parseResponse at h ⊢
    split at h
    · cases h
    · next hp => cases h; rw [parse_append_bad readResponseBody_stable x hp]
    · cases h
  done {bs a rest} x h := by
    unfold parseResponse at h ⊢
    split at h
    · cases h
    · cases h
    · next hp => cases h; rw [parse_append_done readResponseBody_stable x hp]

section messages
variable {α : Type} {p : Bytes → Parse α} (S : Stable p)
include S

theorem messages_more {bs : Bytes} (h : p bs = .more) : messages p S.lt bs = [] := by
  rw [messages]; split <;> simp_all

theorem messages_bad {bs : Bytes} {why : Refusal} (h : p bs = .bad why) :
    messages p S.lt bs = [.error why] := by
  rw [messages]; split <;> simp_all

theorem messages_done {bs rest : Bytes} {a : α} (h : p bs = .done a rest) :
    messages p S.lt bs = .ok a :: messages p S.lt rest := by
  rw [messages]; split <;> simp_all

/-- More bytes only add messages, and add none after bytes that are refused. So how the stream is
cut into reads does not matter. -/
theorem messages_append (bs x : Bytes) :
    ∃ l, messages p S.lt (bs ++ x) = messages p S.lt bs ++ l ∧
      ((∃ why, .error why ∈ messages p S.lt bs) → l = []) := by
  generalize hn : bs.length = n
  induction n using Nat.strongRecOn generalizing bs with
  | _ n ih =>
    cases h : p bs with
    | more => exact ⟨_, by rw [messages_more S h, List.nil_append], by simp [messages_more S h]⟩
    | bad why => exact ⟨[], by rw [messages_bad S h, messages_bad S (S.bad x h)]; rfl, fun _ => rfl⟩
    | done a rest =>
      obtain ⟨l, hl, hnone⟩ := ih _ (hn ▸ S.lt h) rest rfl
      refine ⟨l, ?_, ?_⟩
      · rw [messages_done S h, messages_done S (S.done x h), hl]; rfl
      · rw [messages_done S h]; simpa using hnone

/-- `.error why` can only come last. -/
theorem messages_error_last (bs : Bytes) (l l' : List (Except Refusal α)) (why : Refusal)
    (h : messages p S.lt bs = l ++ .error why :: l') : l' = [] := by
  generalize hn : bs.length = n
  induction n using Nat.strongRecOn generalizing bs l with
  | _ n ih =>
    cases hp : p bs with
    | more => rw [messages_more S hp] at h; simp at h
    | bad _ =>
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

/-- The requests received on `c`, in order, for a server with the limits `limits`. -/
def requestsOn (limits : Limits) (c : Conn) (h : List NetEvent) :
    List (Except Refusal Request) :=
  messages (parseRequest limits) parseRequest_stable.lt (received c h)

/-- What a response to a message that was received depends on (`Question`): the method and the
version of a request, and none for bytes that are refused. -/
def questionOf : Except Refusal Request → Question
  | .ok r => ⟨r.method, r.proto⟩
  | .error _ => ⟨[], []⟩

/-- What a server may send because of a message, or of the start of one. -/
inductive Turn where
  /-- The whole message has arrived, and the server may send its response, which is read as the
  answer to `question`. If `expects`, the server may send `continueResponse` once before the
  response. -/
  | answer (question : Question) (expects : Bool)
  /-- Only the head of the message has arrived, and the client may wait for `continueResponse`
  before it sends the rest. The server may send `continueResponse`, and nothing else. -/
  | waits
deriving Repr, DecidableEq

/-- What a server with the limits `limits` may send after it has received the bytes `bs`: one turn
for each message of `messages`, in order, and one for a message whose client may be waiting. -/
def turns (limits : Limits) (bs : Bytes) : List Turn :=
  match h : parseRequest limits bs with
  | .more => if expectsContinue limits bs then [.waits] else []
  | .bad why => [.answer (questionOf (.error why)) (expectsContinue limits bs)]
  | .done r rest => .answer (questionOf (.ok r)) (expectsContinue limits bs) :: turns limits rest
termination_by bs.length
decreasing_by exact parseRequest_stable.lt h

/-- The response at the start of `bs`, as `parseResponse` reads it. If `expects`, `continueResponse`
may come before it, once. It is not the response, so it is skipped. -/
def parseAnswer (question : Question) (expects : Bool) (bs : Bytes) : Parse Response :=
  if expects ∧ continueResponse <+: bs then
    parseResponse question (bs.drop continueResponse.length)
  else parseResponse question bs

/-- The responses at the start of a stream, where `turns` say what the server may send, in order.
`none` stands for bytes that the server may not send: they are not a response, or no message was
left to answer. Nothing after them is read. -/
def responses : List Turn → Bytes → List (Option Response)
  | [], bs => if bs = [] then [] else [none]
  | .waits :: _, bs => if bs <+: continueResponse then [] else [none]
  | .answer question expects :: turns, bs =>
    match parseAnswer question expects bs with
    | .more => []
    | .bad _ => [none]
    | .done v rest => some v :: responses turns rest

/-- The responses sent on `c`, in order: the `n`-th is read as the answer to the `n`-th message
received on `c`. -/
def responsesOn (limits : Limits) (c : Conn) (h : List NetEvent) : List (Option Response) :=
  responses (turns limits (received c h)) (sent c h)

/-! ## HTTP -/

/-- The name of a request, and of its response: its connection, and a number that no other
request of the connection has. What the number is depends on the version of HTTP. HTTP/1.1 has no
name for a message but its position, so there `seq` counts the requests of the connection from 0,
and a response belongs to a request by its position (`InOrder`). In HTTP/2 it can be the stream
identifier, which the client chooses. `Wf`, a `Contract` and the model of an application only ask
whether two names are the same, so they hold for both. -/
structure ReqId where
  conn : Conn
  seq : Nat
deriving Repr, DecidableEq

inductive Event where
  /-- The request `i` arrived. -/
  | req (i : ReqId) (r : Request)
  /-- Bytes arrived where request `i` should be, and the server refuses them because of `why`. -/
  | bad (i : ReqId) (why : Refusal)
  /-- The response to `i` left. -/
  | resp (i : ReqId) (v : Response)
  /-- The server sent bytes that are not a response. -/
  | junk (i : ReqId)
deriving Repr, DecidableEq

/-- The event of the `seq`-th message received on `c`. -/
def inEvent (c : Conn) (seq : Nat) : Except Refusal Request → Event
  | .ok r => .req ⟨c, seq⟩ r
  | .error why => .bad ⟨c, seq⟩ why

/-- The event of the `seq`-th message sent on `c`. -/
def outEvent (c : Conn) (seq : Nat) : Option Response → Event
  | some v => .resp ⟨c, seq⟩ v
  | none => .junk ⟨c, seq⟩

/-- The messages of `new` that are not in `old`, numbered from `old.length`. -/
def newEvents {α : Type} (f : Nat → α → Event) (old new : List α) : List Event :=
  (new.drop old.length).mapIdx fun k m => f (old.length + k) m

/-- The server has sent on `c` what it may not send: at some time (`h.take n` is the history after
its first `n` events), what it had sent was not responses to the requests that had arrived. -/
def SentJunk (limits : Limits) (c : Conn) (h : List NetEvent) : Prop :=
  ∃ n ≤ h.length, none ∈ responsesOn limits c (h.take n)

instance (limits : Limits) (c : Conn) (h : List NetEvent) : Decidable (SentJunk limits c h) := by
  unfold SentJunk; infer_instance

/-- The HTTP events of the network event `e` after the history `h`: the messages it completes.
Nothing is read of what the server sends on a connection after it has sent what it may not send.
So bytes that it sent before the request that they would answer stay what they were, and are
not read again as a response when that request arrives. -/
def eventsAt (limits : Limits) (h : List NetEvent) (e : NetEvent) : List Event :=
  match e with
  | .recv c _ => newEvents (inEvent c) (requestsOn limits c h) (requestsOn limits c (h ++ [e]))
  | .send c _ =>
    if SentJunk limits c h then []
    else newEvents (outEvent c) (responsesOn limits c h) (responsesOn limits c (h ++ [e]))
  | .accept _ | .close _ => []

def httpFrom (limits : Limits) (past : List NetEvent) : List NetEvent → List Event
  | [] => []
  | e :: h => eventsAt limits past e ++ httpFrom limits (past ++ [e]) h

/-- The HTTP history of a history of bytes, for a server with the limits `limits`. -/
def httpOf (limits : Limits) (h : List NetEvent) : List Event := httpFrom limits [] h

variable {limits : Limits}

theorem httpFrom_append (past h h' : List NetEvent) :
    httpFrom limits past (h ++ h') = httpFrom limits past h ++ httpFrom limits (past ++ h) h' := by
  induction h generalizing past with
  | nil => simp [httpFrom]
  | cons e h ih => simp [httpFrom, ih, List.append_assoc]

theorem httpOf_snoc (h : List NetEvent) (e : NetEvent) :
    httpOf limits (h ++ [e]) = httpOf limits h ++ eventsAt limits h e := by
  simp [httpOf, httpFrom_append, httpFrom]

/-! ## Well-formed histories

What every HTTP history of a correct server satisfies has two parts. `Wf`, here, holds for every
version of HTTP: it asks whether two requests have the same name, and never looks into a name.
`InOrder`, in the next section, is what HTTP/1.1 adds. -/

/-- The request `i` arrived, or bytes in its place. -/
def Arrived (H : List Event) (i : ReqId) : Prop := (∃ r, .req i r ∈ H) ∨ ∃ why, .bad i why ∈ H

/-- A response to `i` left. -/
def Responded (H : List Event) (i : ReqId) : Prop := ∃ v, .resp i v ∈ H

instance (H : List Event) (i : ReqId) : Decidable (Arrived H i) :=
  decidable_of_iff (H.any fun | .req j _ | .bad j _ => j = i | _ => false) <| by
    simp only [Arrived, List.any_eq_true]
    constructor
    · rintro ⟨e, he, h⟩
      cases e <;> simp at h
      · exact .inl ⟨_, h ▸ he⟩
      · exact .inr ⟨_, h ▸ he⟩
    · rintro (⟨r, h⟩ | ⟨why, h⟩) <;> exact ⟨_, h, by simp⟩

instance (H : List Event) (i : ReqId) : Decidable (Responded H i) :=
  decidable_of_iff (H.any fun | .resp j _ => j = i | _ => false) <| by
    simp only [Responded, List.any_eq_true]
    constructor
    · rintro ⟨e, he, h⟩
      cases e <;> simp at h
      exact ⟨_, h ▸ he⟩
    · rintro ⟨v, h⟩
      exact ⟨_, h, by simp⟩

/-- What may happen next, in any version of HTTP. A request, or bytes in place of one, has a name
that no earlier one has. A response goes to a request that has arrived and has no response yet, so
every request gets at most one, and never early. The server sends nothing else. -/
def Allowed (H : List Event) : Event → Prop
  | .req i _ | .bad i _ => ¬ Arrived H i
  | .resp i _ => Arrived H i ∧ ¬ Responded H i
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

/-! ## The order of HTTP/1.1

A message of HTTP/1.1 has no name but its position, so `httpOf` gives the number `k` to the `k`-th
request received on a connection and to the `k`-th response sent on it. `InOrder` says this of a
history. It is about how a stream is read, not about what the server does: it holds of `httpOf h`
for any bytes `h` (`inOrder_httpOf` in `Wandler/Http/InOrder.lean`). With `Wf` it says that a
response goes to the oldest unanswered request of its connection (`wf_inOrder_iff`). -/

/-- How many requests (or bytes in place of one) arrived on `c`. -/
def asked (c : Conn) (H : List Event) : Nat :=
  H.countP fun
    | .req i _ | .bad i _ => i.conn = c
    | _ => false

/-- How many responses left on `c`. -/
def answered (c : Conn) (H : List Event) : Nat :=
  H.countP fun
    | .resp i _ | .junk i => i.conn = c
    | _ => false

/-- Something other than a request arrived on `c`. -/
def broken (c : Conn) (H : List Event) : Bool :=
  H.any fun
    | .bad i _ => i.conn = c
    | _ => false

/-- The number of a message is its place. Requests on a connection are numbered in the order they
arrive, with none after bytes that are not a request. What the server sends on a connection is
numbered in the order it leaves. -/
def InPlace (H : List Event) : Event → Prop
  | .req i _ | .bad i _ => i.seq = asked i.conn H ∧ broken i.conn H = false
  | .resp i _ | .junk i => i.seq = answered i.conn H

instance (H : List Event) (e : Event) : Decidable (InPlace H e) := by
  cases e <;> unfold InPlace <;> infer_instance

def InOrderFrom (past : List Event) : List Event → Prop
  | [] => True
  | e :: H => InPlace past e ∧ InOrderFrom (past ++ [e]) H

instance decInOrderFrom : (past H : List Event) → Decidable (InOrderFrom past H)
  | _, [] => .isTrue trivial
  | past, e :: H => @instDecidableAnd _ _ _ (decInOrderFrom (past ++ [e]) H)

/-- Every event was in its place when it happened. -/
def InOrder (H : List Event) : Prop := InOrderFrom [] H

instance (H : List Event) : Decidable (InOrder H) := decInOrderFrom [] H

theorem inOrderFrom_append (past H H' : List Event) :
    InOrderFrom past (H ++ H') ↔ InOrderFrom past H ∧ InOrderFrom (past ++ H) H' := by
  induction H generalizing past with
  | nil => simp [InOrderFrom]
  | cons e H ih => simp [InOrderFrom, ih, and_assoc]

theorem inOrder_append (H H' : List Event) :
    InOrder (H ++ H') ↔ InOrder H ∧ InOrderFrom H H' := by
  simp [InOrder, inOrderFrom_append]

theorem inOrder_snoc (H : List Event) (e : Event) :
    InOrder (H ++ [e]) ↔ InOrder H ∧ InPlace H e := by
  simp [inOrder_append, InOrderFrom]

/-! ## Turns -/

/-- It is the turn of the request `i`, in HTTP/1.1: it is the oldest of its connection that has no
response (`inTurn_iff`). A server that speaks only HTTP/1.1 calls the handler for `i` only then, so
the handlers of one connection run one after the other, in the order of the requests. -/
def InTurn (H : List Event) (i : ReqId) : Prop := i.seq = answered i.conn H

instance (H : List Event) (i : ReqId) : Decidable (InTurn H i) := by
  unfold InTurn; infer_instance

theorem asked_append (c : Conn) (H H' : List Event) :
    asked c (H ++ H') = asked c H + asked c H' := List.countP_append

theorem answered_append (c : Conn) (H H' : List Event) :
    answered c (H ++ H') = answered c H + answered c H' := List.countP_append

theorem snocInduction {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l a, P l → P (l ++ [a])) (l : List α) : P l := by
  have : ∀ l : List α, P l.reverse := fun l => by
    induction l with
    | nil => exact nil
    | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using this l.reverse

/-! ## What `Wf` gives -/

theorem arrived_append {H H' : List Event} {i : ReqId} :
    Arrived (H ++ H') i ↔ Arrived H i ∨ Arrived H' i := by
  simp only [Arrived, List.mem_append]
  constructor
  · rintro (⟨r, h | h⟩ | ⟨why, h | h⟩)
    · exact .inl (.inl ⟨r, h⟩)
    · exact .inr (.inl ⟨r, h⟩)
    · exact .inl (.inr ⟨why, h⟩)
    · exact .inr (.inr ⟨why, h⟩)
  · rintro ((⟨r, h⟩ | ⟨why, h⟩) | (⟨r, h⟩ | ⟨why, h⟩))
    · exact .inl ⟨r, .inl h⟩
    · exact .inr ⟨why, .inl h⟩
    · exact .inl ⟨r, .inr h⟩
    · exact .inr ⟨why, .inr h⟩

/-- A request arrives at most once. -/
theorem req_fresh {H : List Event} {i : ReqId} {r : Request} (wf : Wf (H ++ [.req i r])) :
    (∀ r', .req i r' ∉ H) ∧ ∀ why, .bad i why ∉ H :=
  have new : ¬ Arrived H i := ((wf_snoc _ _).1 wf).2
  ⟨fun r' h => new (.inl ⟨r', h⟩), fun why h => new (.inr ⟨why, h⟩)⟩

/-- A response answers a request that arrived before it, or bytes in place of one. -/
theorem arrived_of_resp {H : List Event} (wf : Wf H) {i : ReqId} {v : Response}
    (sent : .resp i v ∈ H) : Arrived H i := by
  induction H using snocInduction with
  | nil => cases sent
  | snoc H e ih =>
    obtain ⟨wf, allowed⟩ := (wf_snoc _ _).1 wf
    rcases List.mem_append.1 sent with sent | sent
    · exact arrived_append.2 (.inl (ih wf sent))
    · cases List.mem_singleton.1 sent
      exact arrived_append.2 (.inl allowed.1)

/-- A request gets at most one response. -/
theorem resp_once {before after : List Event} {i : ReqId} {v : Response}
    (wf : Wf (before ++ .resp i v :: after)) :
    ¬ Responded before i ∧ ¬ Responded after i := by
  have first : ¬ Responded before i := by
    rw [List.append_cons] at wf
    exact ((wf_snoc _ _).1 ((wf_append _ _).1 wf).1).2.2
  refine ⟨first, ?_⟩
  induction after using snocInduction with
  | nil => rintro ⟨_, h⟩; cases h
  | snoc after e ih =>
    rw [← List.cons_append, ← List.append_assoc] at wf
    obtain ⟨wf, allowed⟩ := (wf_snoc _ _).1 wf
    rintro ⟨w, h⟩
    rcases List.mem_append.1 h with h | h
    · exact ih wf ⟨w, h⟩
    · cases List.mem_singleton.1 h
      exact allowed.2 ⟨v, by simp⟩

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

theorem requestsOn_append (limits : Limits) (c : Conn) (h h' : List NetEvent) :
    ∃ l, requestsOn limits c (h ++ h') = requestsOn limits c h ++ l ∧
      ((∃ why, .error why ∈ requestsOn limits c h) → l = []) := by
  unfold requestsOn
  rw [received_append]
  exact messages_append parseRequest_stable _ _

/-- An event about a request on `c`. -/
def isAsk (c : Conn) : Event → Bool
  | .req i _ | .bad i _ => i.conn = c
  | _ => false

def isBad (c : Conn) : Event → Bool
  | .bad i _ => i.conn = c
  | _ => false

theorem asked_eq (c : Conn) (H : List Event) : asked c H = H.countP (isAsk c) := by
  unfold asked; congr 1

theorem broken_eq (c : Conn) (H : List Event) : broken c H = H.any (isBad c) := by
  unfold broken; congr 1

/-- Bytes that are refused, among the messages received. -/
def isError : Except Refusal Request → Bool
  | .error _ => true
  | .ok _ => false

theorem countP_asks (c : Conn) (n : Nat) (l : List (Except Refusal Request)) :
    (l.mapIdx fun k m => inEvent c (n + k) m).countP (isAsk c) = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons m l ih =>
    have := ih (n + 1)
    simp only [Nat.add_assoc, Nat.add_comm 1] at this
    rw [List.mapIdx_cons, List.countP_cons, this]
    cases m <;> simp [inEvent, isAsk]

theorem any_asks (c : Conn) (n : Nat) (l : List (Except Refusal Request)) :
    (l.mapIdx fun k m => inEvent c (n + k) m).any (isBad c) = l.any isError := by
  induction l generalizing n with
  | nil => rfl
  | cons m l ih =>
    have := ih (n + 1)
    simp only [Nat.add_assoc, Nat.add_comm 1] at this
    rw [List.mapIdx_cons, List.any_cons, List.any_cons, this]
    cases m <;> simp [inEvent, isBad, isError]

/-- Events that are not about requests on `c` do not count. -/
theorem asks_none {c : Conn} {α : Type} {f : Nat → α → Event} (old new : List α)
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
theorem asked_httpOf (limits : Limits) (c : Conn) (h : List NetEvent) :
    asked c (httpOf limits h) = (requestsOn limits c h).length ∧
      broken c (httpOf limits h) = (requestsOn limits c h).any isError := by
  rw [asked_eq, broken_eq]
  induction h using snocInduction with
  | nil =>
    have : requestsOn limits c [] = [] := by
      unfold requestsOn; exact messages_more parseRequest_stable parseRequest_nil
    simp [this, httpOf, httpFrom]
  | snoc h e ih =>
    rw [httpOf_snoc, List.countP_append, List.any_append, ih.1, ih.2]
    obtain ⟨l, hl, -⟩ := requestsOn_append limits c h [e]
    have other : received c (h ++ [e]) = received c h →
        (eventsAt limits h e).countP (isAsk c) = 0 ∧ (eventsAt limits h e).any (isBad c) = false →
        (requestsOn limits c h).length + (eventsAt limits h e).countP (isAsk c) =
          (requestsOn limits c (h ++ [e])).length ∧
        ((requestsOn limits c h).any isError || (eventsAt limits h e).any (isBad c)) =
          (requestsOn limits c (h ++ [e])).any isError := by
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

theorem wf_accept {h : List NetEvent} (c : Conn) (wf : Wf (httpOf limits h)) :
    Wf (httpOf limits (h ++ [.accept c])) := by
  simpa [httpOf_snoc, eventsAt] using wf

theorem wf_close {h : List NetEvent} (c : Conn) (wf : Wf (httpOf limits h)) :
    Wf (httpOf limits (h ++ [.close c])) := by
  simpa [httpOf_snoc, eventsAt] using wf

theorem wf_nil : Wf (httpOf limits []) := trivial

end Wandler
