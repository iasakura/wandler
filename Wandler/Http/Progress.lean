/-
What one step of the network does to the HTTP history: the facts that the framework's proof
rests on.

* `httpOf_recv`: receiving bytes adds the requests they complete, numbered.
* `httpOf_send_part`, `httpOf_send_last`: sending a response in pieces adds nothing until the last
  piece, which adds the response.
* `Sent methods ss n`: the bytes `ss` are `n` whole responses, to the first `n` of the messages
  with the methods `methods`.
-/
module

public import Wandler.Http.History
public import Wandler.Http.Render

@[expose] public section

namespace Wandler

variable {limits : Limits}

/-! ## Reading responses -/

theorem parseResponse_nil (method : Bytes) : parseResponse method [] = .more := by
  simp [parseResponse, parse, splitHead]

theorem responses_nil (methods : List Bytes) : responses methods [] = [] := by
  cases methods with
  | nil => simp [responses]
  | cons m ms => simp [responses, parseResponse_nil]

/-- More bytes only add responses, and none after bytes that are not a response. -/
theorem responses_append (methods : List Bytes) (bs x : Bytes) :
    ∃ l, responses methods (bs ++ x) = responses methods bs ++ l ∧
      (none ∈ responses methods bs → l = []) := by
  induction methods generalizing bs with
  | nil =>
    by_cases hbs : bs = []
    · subst hbs
      exact ⟨responses [] x, by simp [responses], by simp [responses]⟩
    · exact ⟨[], by simp [responses, hbs], fun _ => rfl⟩
  | cons m ms ih =>
    cases hp : parseResponse m bs with
    | more => exact ⟨responses (m :: ms) (bs ++ x), by simp [responses, hp], by simp [responses, hp]⟩
    | bad _ =>
      exact ⟨[], by simp [responses, hp, (parseResponse_stable m).bad x hp], fun _ => rfl⟩
    | done v rest =>
      obtain ⟨l, hl, hnone⟩ := ih rest
      refine ⟨l, ?_, ?_⟩
      · simp only [responses, hp, (parseResponse_stable m).done x hp, hl]
        rfl
      · simpa [responses, hp] using hnone

/-- Requests that arrive later do not change how the bytes sent so far are read, if all of those
bytes are responses, or the start of one. -/
theorem responses_more {methods : List Bytes} (extra : List Bytes) {bs : Bytes}
    (h : none ∉ responses methods bs) :
    responses (methods ++ extra) bs = responses methods bs := by
  induction methods generalizing bs with
  | nil =>
    have hbs : bs = [] := by
      by_cases hbs : bs = []
      · exact hbs
      · simp [responses, hbs] at h
    subst hbs
    rw [List.nil_append, responses_nil, responses_nil]
  | cons m ms ih =>
    simp only [List.cons_append, responses] at h ⊢
    cases hp : parseResponse m bs with
    | more => rfl
    | bad _ => simp [hp] at h
    | done v rest =>
      rw [hp] at h
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      simp only
      rw [ih h]

/-- A well-formed history has no bytes that the server sent and that are not a response. -/
theorem wf_junk {H : List Event} (wf : Wf H) (i : ReqId) : .junk i ∉ H := by
  induction H using snocInduction with
  | nil => simp
  | snoc H e ih =>
    obtain ⟨wf, ha⟩ := (wf_snoc _ _).1 wf
    intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact ih wf hm
    · rw [← List.mem_singleton.1 hm] at ha
      exact ha

/-! ## Counting responses -/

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

theorem countP_newEvents_zero {α : Type} {f : Nat → α → Event} {q : Event → Bool}
    (old new : List α) (hf : ∀ k m, q (f k m) = false) :
    (newEvents f old new).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  simp only [newEvents, List.mem_mapIdx] at he
  obtain ⟨k, _, rfl⟩ := he
  simp [hf]

theorem responsesOn_other {c : Conn} {h : List NetEvent} {e : NetEvent}
    (hr : received c (h ++ [e]) = received c h) (hs : sent c (h ++ [e]) = sent c h) :
    responsesOn limits c (h ++ [e]) = responsesOn limits c h := by
  simp [responsesOn, requestsOn, hr, hs]

theorem responsesOn_nil (c : Conn) : responsesOn limits c [] = [] := by
  unfold responsesOn; exact responses_nil _

/-- Bytes that are received do not change how the bytes sent so far are read, if all of those
bytes are responses, or the start of one. -/
theorem responsesOn_recv {c : Conn} {h : List NetEvent} (c' : Conn) (d : Bytes)
    (all : none ∉ responsesOn limits c h) :
    responsesOn limits c (h ++ [.recv c' d]) = responsesOn limits c h := by
  by_cases hc : c' = c
  · subst hc
    obtain ⟨l, hl, -⟩ := requestsOn_append limits c' h [.recv c' d]
    unfold responsesOn
    rw [hl, show sent c' (h ++ [.recv c' d]) = sent c' h by simp [sent_append, sent],
      List.map_append]
    exact responses_more _ all
  · exact responsesOn_other (by simp [received_append, received, hc]) (by simp [sent_append, sent])

/-- Bytes that are sent add to the responses that are read. -/
theorem responsesOn_send (limits : Limits) (c : Conn) (h : List NetEvent) (d : Bytes) :
    ∃ l, responsesOn limits c (h ++ [.send c d]) = responsesOn limits c h ++ l := by
  obtain ⟨l, hl, -⟩ := responses_append ((requestsOn limits c h).map methodOf) (sent c h) d
  refine ⟨l, ?_⟩
  unfold responsesOn
  rw [show requestsOn limits c (h ++ [.send c d]) = requestsOn limits c h by
      simp [requestsOn, received_append, received],
    show sent c (h ++ [.send c d]) = sent c h ++ d by simp [sent_append, sent], hl]

/-! ## After what the server may not send -/

theorem sentJunk_snoc (c : Conn) (h : List NetEvent) (e : NetEvent) :
    SentJunk limits c (h ++ [e]) ↔
      SentJunk limits c h ∨ none ∈ responsesOn limits c (h ++ [e]) := by
  constructor
  · rintro ⟨n, hn, hm⟩
    by_cases hle : n ≤ h.length
    · exact .inl ⟨n, hle, by rwa [List.take_append_of_le_length hle] at hm⟩
    · exact .inr (by rwa [List.take_of_length_le (by simp; omega)] at hm)
  · rintro (⟨n, hn, hm⟩ | hm)
    · exact ⟨n, by simp; omega, by rwa [List.take_append_of_le_length hn]⟩
    · exact ⟨(h ++ [e]).length, Nat.le_refl _, by rwa [List.take_length]⟩

/-- Until then, all the bytes sent are responses, or the start of one. -/
theorem SentJunk.all {c : Conn} {h : List NetEvent} (hj : ¬ SentJunk limits c h) :
    none ∉ responsesOn limits c h :=
  fun hm => hj ⟨h.length, Nat.le_refl _, by rwa [List.take_length]⟩

/-- The events of bytes that the server sends on `c`: the responses that they complete, numbered by
their position, and none after it has sent what it may not send. -/
theorem eventsAt_send {c : Conn} {h : List NetEvent} {d : Bytes} {l : List (Option Response)}
    (hl : responsesOn limits c (h ++ [.send c d]) = responsesOn limits c h ++ l) :
    eventsAt limits h (.send c d) =
      if SentJunk limits c h then []
      else l.mapIdx fun k m => outEvent c ((responsesOn limits c h).length + k) m := by
  simp only [eventsAt, newEvents, hl, List.drop_left]

/-- Until the server sends on `c` what it may not send, the responses in the HTTP history are those
that are read off the bytes sent. This holds whatever the bytes, with or without `Wf`. -/
theorem answered_of_not_sentJunk (c : Conn) (h : List NetEvent)
    (hj : ¬ SentJunk limits c h) :
    answered c (httpOf limits h) = (responsesOn limits c h).length := by
  rw [answered_eq]
  induction h using snocInduction with
  | nil => simp [responsesOn_nil, httpOf, httpFrom]
  | snoc h e ih =>
    have hjh : ¬ SentJunk limits c h := fun hh => hj ((sentJunk_snoc c h e).2 (.inl hh))
    rw [httpOf_snoc, List.countP_append, ih hjh]
    have other : responsesOn limits c (h ++ [e]) = responsesOn limits c h →
        (eventsAt limits h e).countP (isAnswer c) = 0 →
        (responsesOn limits c h).length + (eventsAt limits h e).countP (isAnswer c) =
          (responsesOn limits c (h ++ [e])).length := by
      intro hr h0
      rw [hr, h0]; rfl
    cases e with
    | accept c' =>
      exact other (responsesOn_other (by simp [received_append, received])
        (by simp [sent_append, sent])) (by simp [eventsAt])
    | close c' =>
      exact other (responsesOn_other (by simp [received_append, received])
        (by simp [sent_append, sent])) (by simp [eventsAt])
    | recv c' d =>
      exact other (responsesOn_recv c' d (SentJunk.all hjh))
        (countP_newEvents_zero _ _ fun k m => by cases m <;> rfl)
    | send c' d =>
      by_cases hc : c' = c
      · subst hc
        obtain ⟨l, hl⟩ := responsesOn_send limits c' h d
        rw [eventsAt_send hl, ite_eq_right hjh, countP_answers, hl, List.length_append]
      · refine other (responsesOn_other (by simp [received_append, received])
          (by simp [sent_append, sent, hc])) ?_
        simp only [eventsAt]
        split
        · rfl
        · exact countP_newEvents_zero _ _ fun k m => by
            cases m <;> simp [outEvent, isAnswer, hc]

/-- `SentJunk` says in terms of bytes that a `junk` has happened on the connection: the HTTP
history has one. So `httpOf` reads nothing that the server sends on a connection after a `junk`. -/
theorem sentJunk_iff (limits : Limits) (c : Conn) (h : List NetEvent) :
    SentJunk limits c h ↔ ∃ i, i.conn = c ∧ .junk i ∈ httpOf limits h := by
  induction h using snocInduction with
  | nil =>
    constructor
    · rintro ⟨n, -, hm⟩
      rw [List.take_nil, responsesOn_nil] at hm
      cases hm
    · rintro ⟨i, -, hm⟩
      cases hm
  | snoc h e ih =>
    rw [sentJunk_snoc, httpOf_snoc]
    by_cases hjh : SentJunk limits c h
    · obtain ⟨i, hi, hm⟩ := ih.1 hjh
      exact ⟨fun _ => ⟨i, hi, List.mem_append_left _ hm⟩, fun _ => .inl hjh⟩
    have all := SentJunk.all hjh
    have old : ∀ i, i.conn = c → .junk i ∉ httpOf limits h := fun i hi hm => hjh (ih.2 ⟨i, hi, hm⟩)
    -- an event that adds neither bytes that are not a response nor a `junk`
    have other : responsesOn limits c (h ++ [e]) = responsesOn limits c h →
        (∀ i, i.conn = c → .junk i ∉ eventsAt limits h e) →
        (SentJunk limits c h ∨ none ∈ responsesOn limits c (h ++ [e]) ↔
          ∃ i, i.conn = c ∧ .junk i ∈ httpOf limits h ++ eventsAt limits h e) := by
      intro hr hnew
      rw [hr]
      constructor
      · rintro (hj | hm)
        · exact absurd hj hjh
        · exact absurd hm all
      · rintro ⟨i, hi, hm⟩
        rcases List.mem_append.1 hm with hm | hm
        · exact absurd hm (old i hi)
        · exact absurd hm (hnew i hi)
    cases e with
    | accept c' =>
      exact other (responsesOn_other (by simp [received_append, received])
        (by simp [sent_append, sent])) (by simp [eventsAt])
    | close c' =>
      exact other (responsesOn_other (by simp [received_append, received])
        (by simp [sent_append, sent])) (by simp [eventsAt])
    | recv c' d =>
      refine other (responsesOn_recv c' d all) fun i _ hm => ?_
      simp only [eventsAt, newEvents, List.mem_mapIdx] at hm
      obtain ⟨k, hk, hev⟩ := hm
      revert hev
      cases ((requestsOn limits c' (h ++ [.recv c' d])).drop (requestsOn limits c' h).length)[k] <;>
        simp [inEvent]
    | send c' d =>
      obtain ⟨l, hl⟩ := responsesOn_send limits c' h d
      by_cases hc : c' = c
      · subst hc
        rw [hl, eventsAt_send hl, ite_eq_right hjh]
        constructor
        · rintro (hj | hm)
          · exact absurd hj hjh
          · rcases List.mem_append.1 hm with hm | hm
            · exact absurd hm all
            · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hm
              refine ⟨⟨c', (responsesOn limits c' h).length + k⟩, rfl, List.mem_append_right _ ?_⟩
              rw [List.mem_mapIdx]
              exact ⟨k, hk, by rw [hget]; rfl⟩
        · rintro ⟨i, hi, hm⟩
          rcases List.mem_append.1 hm with hm | hm
          · exact absurd hm (old i hi)
          · rw [List.mem_mapIdx] at hm
            obtain ⟨k, hk, hev⟩ := hm
            right
            refine List.mem_append_right _ (List.mem_iff_getElem.2 ⟨k, hk, ?_⟩)
            revert hev
            cases l[k] <;> simp [outEvent]
      · refine other (responsesOn_other (by simp [received_append, received])
          (by simp [sent_append, sent, hc])) fun i hi hm => ?_
        rw [eventsAt_send hl] at hm
        split at hm
        · cases hm
        · rw [List.mem_mapIdx] at hm
          obtain ⟨k, hk, hev⟩ := hm
          revert hev
          cases l[k] with
          | none => simp only [outEvent, Event.junk.injEq]; rintro rfl; exact hc hi
          | some v => simp [outEvent]

/-- In a well-formed history, the server has sent nothing that it may not send. -/
theorem not_sentJunk_of_wf (c : Conn) (h : List NetEvent) (wf : Wf (httpOf limits h)) :
    ¬ SentJunk limits c h := fun hj =>
  let ⟨i, _, hm⟩ := (sentJunk_iff limits c h).1 hj
  wf_junk wf i hm

/-- In a well-formed history, the responses in the HTTP history are those that are read off the
bytes sent, and all of those bytes are responses, or the start of one. -/
theorem answered_httpOf (c : Conn) (h : List NetEvent) (wf : Wf (httpOf limits h)) :
    answered c (httpOf limits h) = (responsesOn limits c h).length ∧
      none ∉ responsesOn limits c h :=
  have hj := not_sentJunk_of_wf c h wf
  ⟨answered_of_not_sentJunk c h hj, SentJunk.all hj⟩

/-! ## Finding a request in the history -/

theorem inEvent_mem (limits : Limits) (c : Conn) (h : List NetEvent) (k : Nat)
    (m : Except Refusal Request)
    (hk : (requestsOn limits c h)[k]? = some m) : inEvent c k m ∈ httpOf limits h := by
  induction h using snocInduction with
  | nil =>
    have : requestsOn limits c [] = [] := by
      unfold requestsOn; exact messages_more parseRequest_stable parseRequest_nil
    simp [this] at hk
  | snoc h e ih =>
    rw [httpOf_snoc, List.mem_append]
    obtain ⟨l, hl, -⟩ := requestsOn_append limits c h [e]
    rcases Nat.lt_or_ge k (requestsOn limits c h).length with hlt | hge
    · left; apply ih
      rwa [hl, List.getElem?_append_left hlt] at hk
    · right
      rw [hl, List.getElem?_append_right hge] at hk
      have hne : l ≠ [] := by rintro rfl; simp at hk
      have hsame : received c (h ++ [e]) ≠ received c h := by
        intro hr
        have : requestsOn limits c (h ++ [e]) = requestsOn limits c h := by simp [requestsOn, hr]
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
          exact ⟨k - (requestsOn limits c' h).length, hlt, by rw [hget]; congr 1; omega⟩
        · exact absurd (by simp [received_append, received, hc]) hsame

/-! ## Receiving -/

/-- The requests that `d` completes on `c`, after the bytes `rs`. -/
def newRequests (limits : Limits) (rs d : Bytes) : List (Except Refusal Request) :=
  (messages (parseRequest limits) parseRequest_stable.lt (rs ++ d)).drop
    (messages (parseRequest limits) parseRequest_stable.lt rs).length

theorem httpOf_recv (limits : Limits) (h : List NetEvent) (c : Conn) (d : Bytes) :
    httpOf limits (h ++ [.recv c d]) = httpOf limits h ++
      (newRequests limits (received c h) d).mapIdx fun k m =>
        inEvent c ((requestsOn limits c h).length + k) m := by
  rw [httpOf_snoc]
  simp [eventsAt, newEvents, newRequests, requestsOn, received_append, received]

/-! ## Sending -/

/-- The methods of the messages at the start of the bytes `rs`. -/
abbrev methodsOf (limits : Limits) (rs : Bytes) : List Bytes :=
  (messages (parseRequest limits) parseRequest_stable.lt rs).map methodOf

/-- The bytes `bytes` are the response `v` to a request with the method `method`, whatever follows
them. -/
def Renders (method : Bytes) (v : Response) (bytes : Bytes) : Prop :=
  ∀ rest, parseResponse method (bytes ++ rest) = .done v rest

/-- A proper prefix of a response is not a message yet. -/
theorem Renders.part {method : Bytes} {v : Response} {a b : Bytes}
    (h : Renders method v (a ++ b)) (hne : b ≠ []) : parseResponse method a = .more := by
  have hr := h []
  rw [List.append_nil] at hr
  cases ha : parseResponse method a with
  | more => rfl
  | bad _ => rw [(parseResponse_stable method).bad b ha] at hr; cases hr
  | done m rest =>
    rw [(parseResponse_stable method).done b ha] at hr
    simp only [Parse.done.injEq, List.append_eq_nil_iff] at hr
    exact absurd hr.2.2 hne

/-- A response to anything but a `HEAD` request is sent with its body. -/
theorem Response.onWire_of_ne {method : Bytes} (h : method ≠ ascii "HEAD") (v : Response) :
    v.onWire method = { v with fields := v.sentFields } := by
  simp [Response.onWire, h]

/-- What the server writes for a response that a handler may give is what a client gets of it. -/
theorem renders_render (method : Bytes) (now : Nat) (closing : Bool) {v : Response}
    (hv : v.Valid) :
    Renders method (v.onWire method) (v.render now closing (method = ascii "HEAD")) :=
  parseResponse_render method now closing hv

/-- `ss` is `n` whole responses, to the first `n` of the messages with the methods `methods`. What
follows `ss` is read afresh, as the answers to the messages after these, whichever messages arrive
later. -/
def Sent (methods : List Bytes) (ss : Bytes) (n : Nat) : Prop :=
  ∃ read : List Response, read.length = n ∧ n ≤ methods.length ∧
    ∀ extra x, responses (methods ++ extra) (ss ++ x) =
      read.map some ++ responses ((methods ++ extra).drop n) x

theorem sent_nil (methods : List Bytes) : Sent methods [] 0 :=
  ⟨[], rfl, Nat.zero_le _, fun _ _ => rfl⟩

/-- More messages arrive. -/
theorem Sent.more {methods : List Bytes} {ss : Bytes} {n : Nat} (h : Sent methods ss n)
    (extra : List Bytes) : Sent (methods ++ extra) ss n := by
  obtain ⟨read, hn, hle, h⟩ := h
  exact ⟨read, hn, by rw [List.length_append]; omega,
    fun extra' x => by rw [List.append_assoc]; exact h _ x⟩

/-- More bytes are received. -/
theorem Sent.recv {rs ss : Bytes} {n : Nat} (h : Sent (methodsOf limits rs) ss n) (d : Bytes) :
    Sent (methodsOf limits (rs ++ d)) ss n := by
  obtain ⟨l, hl, -⟩ := messages_append parseRequest_stable rs d
  rw [methodsOf, hl, List.map_append]
  exact h.more _

theorem drop_getElem? {α : Type} {l : List α} {n : Nat} {x : α} (h : l[n]? = some x) :
    l.drop n = x :: l.drop (n + 1) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons hlt

/-- What follows `ss` is read as the answer to the message `n`. -/
theorem Sent.after {methods : List Bytes} {ss : Bytes} {n : Nat} {method : Bytes}
    (h : Sent methods ss n) (hm : methods[n]? = some method) :
    ∃ read : List Response, read.length = n ∧
      (∀ a, parseResponse method a = .more → responses methods (ss ++ a) = read.map some) ∧
      ∀ a v, parseResponse method a = .done v [] →
        responses methods (ss ++ a) = read.map some ++ [some v] := by
  obtain ⟨read, hn, -, hread⟩ := h
  refine ⟨read, hn, fun a ha => ?_, fun a v ha => ?_⟩
  · have := hread [] a
    rw [List.append_nil, drop_getElem? hm] at this
    rw [this]
    simp [responses, ha]
  · have := hread [] a
    rw [List.append_nil, drop_getElem? hm] at this
    rw [this]
    simp [responses, ha, responses_nil]

/-- The bytes sent so far are `n` responses. -/
theorem Sent.length {methods : List Bytes} {ss : Bytes} {n : Nat} (h : Sent methods ss n) :
    (responses methods ss).length = n := by
  obtain ⟨read, hn, -, hread⟩ := h
  have := hread [] []
  rw [List.append_nil, List.append_nil, responses_nil, List.append_nil] at this
  rw [this, List.length_map, hn]

/-- A whole response is sent. -/
theorem Sent.next {methods : List Bytes} {ss : Bytes} {n : Nat} {method : Bytes} {v : Response}
    {bytes : Bytes} (h : Sent methods ss n) (hm : methods[n]? = some method)
    (hr : Renders method v bytes) : Sent methods (ss ++ bytes) (n + 1) := by
  obtain ⟨read, hn, -, hread⟩ := h
  have hlt : n < methods.length := (List.getElem?_eq_some_iff.1 hm).1
  refine ⟨read ++ [v], by simp [hn], hlt, fun extra x => ?_⟩
  have hm' : (methods ++ extra)[n]? = some method := by
    rw [List.getElem?_append_left hlt]; exact hm
  rw [List.append_assoc, hread extra (bytes ++ x), drop_getElem? hm']
  simp [responses, hr x]

/-- The answer to bytes that are refused. -/
theorem renders_refusal (why : Refusal) (now : Nat) :
    Renders (methodOf (.error why)) (.refusal why) ((Response.refusal why).render now true) := by
  have := renders_render [] now true (v := .refusal why) (by cases why <;> decide)
  rwa [show (Response.refusal why).onWire [] = .refusal why by cases why <;> decide,
    show decide (([] : Bytes) = ascii "HEAD") = false from by decide] at this

section send
variable {h : List NetEvent} {c : Conn} {ss a d : Bytes} {n : Nat} {method : Bytes} {v : Response}

theorem responsesOn_sent (hs : sent c h = ss ++ a)
    (hsent : Sent ((requestsOn limits c h).map methodOf) ss n)
    (hm : ((requestsOn limits c h).map methodOf)[n]? = some method) :
    ∃ read : List Response, read.length = n ∧
      (parseResponse method a = .more → responsesOn limits c h = read.map some) ∧
      (parseResponse method (a ++ d) = .more →
        responsesOn limits c (h ++ [.send c d]) = read.map some) ∧
      ∀ v, parseResponse method (a ++ d) = .done v [] →
        responsesOn limits c (h ++ [.send c d]) = read.map some ++ [some v] := by
  obtain ⟨read, hn, hmore, hdone⟩ := hsent.after hm
  have hreq : requestsOn limits c (h ++ [.send c d]) = requestsOn limits c h := by
    simp [requestsOn, received_append, received]
  have hs' : sent c (h ++ [.send c d]) = ss ++ (a ++ d) := by simp [sent_append, sent, hs]
  refine ⟨read, hn, fun ha => ?_, fun ha => ?_, fun v ha => ?_⟩
  · unfold responsesOn; rw [hs]; exact hmore a ha
  · unfold responsesOn; rw [hreq, hs']; exact hmore _ ha
  · unfold responsesOn; rw [hreq, hs']; exact hdone _ v ha

/-- While a response is being sent, as many responses as before are read. -/
theorem responsesOn_length (hs : sent c h = ss ++ a)
    (hsent : Sent ((requestsOn limits c h).map methodOf) ss n)
    (hm : ((requestsOn limits c h).map methodOf)[n]? = some method)
    (ha : parseResponse method a = .more) : (responsesOn limits c h).length = n := by
  obtain ⟨read, hn, h1, -, -⟩ := responsesOn_sent (d := []) hs hsent hm
  rw [h1 ha, List.length_map, hn]

/-- A piece of a response that is not the last adds nothing to the HTTP history. -/
theorem httpOf_send_part {b : Bytes} (hs : sent c h = ss ++ a)
    (hsent : Sent ((requestsOn limits c h).map methodOf) ss n)
    (hm : ((requestsOn limits c h).map methodOf)[n]? = some method)
    (hr : Renders method v (a ++ d ++ b)) (hne : b ≠ []) :
    httpOf limits (h ++ [.send c d]) = httpOf limits h := by
  obtain ⟨read, hn, h1, h2, -⟩ := responsesOn_sent (d := d) hs hsent hm
  have h1 := h1 (Renders.part (b := d ++ b) (by simpa using hr) (by simp [hne]))
  have h2 := h2 (hr.part hne)
  rw [httpOf_snoc]
  simp [eventsAt, newEvents, h1, h2]

/-- The last piece adds the response. -/
theorem httpOf_send_last (hs : sent c h = ss ++ a)
    (hsent : Sent ((requestsOn limits c h).map methodOf) ss n)
    (hm : ((requestsOn limits c h).map methodOf)[n]? = some method)
    (hr : Renders method v (a ++ d)) (hd : d ≠ []) (wf : Wf (httpOf limits h)) :
    httpOf limits (h ++ [.send c d]) = httpOf limits h ++ [.resp ⟨c, n⟩ v] := by
  obtain ⟨read, hn, h1, -, h2⟩ := responsesOn_sent (d := d) hs hsent hm
  have h1 := h1 (hr.part hd)
  have h2 := h2 v (by simpa using hr [])
  rw [httpOf_snoc]
  simp [eventsAt, newEvents, h1, h2, outEvent, hn, not_sentJunk_of_wf c h wf]

end send

end Wandler
