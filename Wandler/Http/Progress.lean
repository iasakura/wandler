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
public import Wandler.Http.Stream

@[expose] public section

namespace Wandler

variable {limits : Limits}

/-! ## Heads whose client may wait -/

/-- The head of `bs` is whole, so more bytes do not change what it says. -/
theorem expectsContinue_append (x : Bytes) {bs : Bytes} (h : expectsContinue limits bs = true) :
    expectsContinue limits (bs ++ x) = true := by
  unfold expectsContinue at h ⊢
  cases hs : splitHead bs with
  | none => rw [hs] at h; cases h
  | some hr => rw [hs] at h; rw [splitHead_append x hs]; exact h

/-- Also if `parseRequest` has decided, more bytes do not change what the head says. -/
theorem expectsContinue_decided (x : Bytes) {bs : Bytes} (h : parseRequest limits bs ≠ .more) :
    expectsContinue limits (bs ++ x) = expectsContinue limits bs := by
  unfold expectsContinue
  cases hs : splitHead bs with
  | some hr => rw [splitHead_append x hs]
  | none =>
    have long : limits.head < bs.length := by
      refine Classical.byContradiction fun short => h ?_
      simp [parseRequest, parse, hs, short]
    cases hx : splitHead (bs ++ x) with
    | none => rfl
    | some hr =>
      have := splitHead_append_none hs hx
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inl (by omega)

/-! ## Turns -/

theorem turns_more {bs : Bytes} (h : parseRequest limits bs = .more) :
    turns limits bs = if expectsContinue limits bs then [.waits] else [] := by
  rw [turns]; split <;> simp_all

theorem turns_bad {bs : Bytes} {why : Refusal} (h : parseRequest limits bs = .bad why) :
    turns limits bs = [.answer (questionOf (.error why)) (expectsContinue limits bs)] := by
  rw [turns]; split <;> simp_all

theorem turns_done {bs rest : Bytes} {r : Request} (h : parseRequest limits bs = .done r rest) :
    turns limits bs =
      .answer (questionOf (.ok r)) (expectsContinue limits bs) :: turns limits rest := by
  rw [turns]; split <;> simp_all

/-- The first turn is for the first message. -/
theorem turns_head {bs : Bytes} {m : Except Refusal Request}
    (h : (messages (parseRequest limits) parseRequest_stable.lt bs)[0]? = some m) :
    ∃ l, turns limits bs = .answer (questionOf m) (expectsContinue limits bs) :: l := by
  cases hp : parseRequest limits bs with
  | more => rw [messages_more parseRequest_stable hp] at h; cases h
  | bad why => rw [messages_bad parseRequest_stable hp] at h; cases h; exact ⟨_, turns_bad hp⟩
  | done r rest =>
    rw [messages_done parseRequest_stable hp] at h; cases h; exact ⟨_, turns_done hp⟩

/-! ## Reading responses -/

theorem parseResponse_nil (question : Question) : parseResponse question [] = .more := by
  simp [parseResponse, parse, splitHead]

/-- `continueResponse` is not read as the response to a request. -/
theorem parseResponse_continue (question : Question) (x : Bytes) :
    parseResponse question (continueResponse ++ x) = .bad .malformed := by
  have split : splitHead continueResponse = some (ascii "HTTP/1.1 100 Continue", []) := by decide
  have lines : readLines (ascii "HTTP/1.1 100 Continue") =
    some (ascii "HTTP/1.1 100 Continue", []) := by decide
  have status : readStatusLine (ascii "HTTP/1.1 100 Continue") = some 100 := by decide
  simp [parseResponse, parse, splitHead_append x split, readResponseHead, lines, status]

/-- Before the last byte of `continueResponse`, it has no head that is whole. -/
theorem splitHead_partContinue {bs : Bytes} (h : bs <+: continueResponse)
    (part : bs ≠ continueResponse) : splitHead bs = none := by
  have parts : ∀ n < continueResponse.length, splitHead (continueResponse.take n) = none := by
    decide
  obtain ⟨x, h⟩ := h
  have short : bs.length < continueResponse.length := by
    rw [← h, List.length_append]
    have : x ≠ [] := by rintro rfl; exact part (by simpa using h)
    have := List.length_pos_iff.2 this
    omega
  have := parts _ short
  rwa [← h, List.take_left] at this

/-- Nor is it a response if only a part of it has been sent. -/
theorem parseResponse_partContinue (question : Question) {bs : Bytes} (h : bs <+: continueResponse)
    (part : bs ≠ continueResponse) : parseResponse question bs = .more := by
  simp [parseResponse, parse, splitHead_partContinue h part]

theorem parseAnswer_skip (question : Question) (x : Bytes) :
    parseAnswer question true (continueResponse ++ x) = parseResponse question x := by
  rw [parseAnswer, ite_eq_left ⟨rfl, List.prefix_append _ _⟩, List.drop_left]

/-- Until the response begins, nothing is read. -/
theorem parseAnswer_wait (question : Question) {bs : Bytes} (h : bs <+: continueResponse) :
    parseAnswer question true bs = .more := by
  by_cases whole : bs = continueResponse
  · have := parseAnswer_skip question []
    rwa [List.append_nil, parseResponse_nil, ← whole] at this
  · rw [parseAnswer, ite_eq_right, parseResponse_partContinue question h whole]
    rintro ⟨-, h'⟩
    exact whole (h.eq_of_length_le h'.length_le)

theorem parseAnswer_nil (question : Question) (expects : Bool) :
    parseAnswer question expects [] = .more := by
  rw [parseAnswer, ite_eq_right (fun h => absurd h.2 (by decide)), parseResponse_nil]

/-- What `parseAnswer` skips, it skips also when more bytes arrive. -/
theorem parseAnswer_append {question : Question} {expects : Bool} {bs : Bytes} (x : Bytes)
    (h : parseAnswer question expects bs ≠ .more) :
    ∃ bs', parseAnswer question expects bs = parseResponse question bs' ∧
      parseAnswer question expects (bs ++ x) = parseResponse question (bs' ++ x) ∧
      bs'.length ≤ bs.length := by
  by_cases skip : expects ∧ continueResponse <+: bs
  · obtain ⟨rfl, y, rfl⟩ := skip
    exact ⟨y, parseAnswer_skip question y, by rw [List.append_assoc, parseAnswer_skip], by simp⟩
  · refine ⟨bs, by rw [parseAnswer, ite_eq_right skip], ?_, Nat.le_refl _⟩
    rw [parseAnswer, ite_eq_right]
    rintro ⟨rfl, long⟩
    rcases List.prefix_or_prefix_of_prefix long (List.prefix_append bs x) with h' | h'
    · exact skip ⟨rfl, h'⟩
    · exact h (parseAnswer_wait question h')

theorem parseAnswer_stable (question : Question) (expects : Bool) :
    Stable (parseAnswer question expects) where
  lt {bs a rest} h := by
    obtain ⟨bs', e, -, le⟩ := parseAnswer_append [] (by rw [h]; simp)
    exact Nat.lt_of_lt_of_le ((parseResponse_stable question).lt (e.symm.trans h)) le
  bad {bs why} x h := by
    obtain ⟨bs', e, e', -⟩ := parseAnswer_append x (by rw [h]; simp)
    exact e'.trans ((parseResponse_stable question).bad x (e.symm.trans h))
  done {bs a rest} x h := by
    obtain ⟨bs', e, e', -⟩ := parseAnswer_append x (by rw [h]; simp)
    exact e'.trans ((parseResponse_stable question).done x (e.symm.trans h))

theorem responses_nil (ts : List Turn) : responses ts [] = [] := by
  rcases ts with _ | ⟨_ | _, ts⟩ <;> simp [responses, parseAnswer_nil]

/-- While the server sends `continueResponse` to a client that may wait, nothing is read. -/
theorem responses_wait {buf bs : Bytes} (expects : expectsContinue limits buf = true)
    (h : bs <+: continueResponse) : responses (turns limits buf) bs = [] := by
  cases hp : parseRequest limits buf with
  | more => rw [turns_more hp, expects]; simp [responses, h]
  | bad why => rw [turns_bad hp, expects, responses, parseAnswer_wait _ h]
  | done r rest => rw [turns_done hp, expects, responses, parseAnswer_wait _ h]

/-- More bytes only add responses, and none after bytes that are not a response. -/
theorem responses_append (ts : List Turn) (bs x : Bytes) :
    ∃ l, responses ts (bs ++ x) = responses ts bs ++ l ∧
      (none ∈ responses ts bs → l = []) := by
  induction ts generalizing bs with
  | nil =>
    by_cases hbs : bs = []
    · subst hbs
      exact ⟨responses [] x, by simp [responses], by simp [responses]⟩
    · exact ⟨[], by simp [responses, hbs], fun _ => rfl⟩
  | cons t ts ih =>
    cases t with
    | waits =>
      by_cases hbs : bs <+: continueResponse
      · exact ⟨responses (.waits :: ts) (bs ++ x), by simp [responses, hbs],
          by simp [responses, hbs]⟩
      · refine ⟨[], ?_, fun _ => rfl⟩
        rw [responses, responses, ite_eq_right hbs,
          ite_eq_right fun h => hbs ((List.prefix_append bs x).trans h)]; rfl
    | answer m e =>
    cases hp : parseAnswer m e bs with
    | more =>
      exact ⟨responses (.answer m e :: ts) (bs ++ x), by simp [responses, hp],
        by simp [responses, hp]⟩
    | bad _ =>
      exact ⟨[], by simp [responses, hp, (parseAnswer_stable m e).bad x hp], fun _ => rfl⟩
    | done v rest =>
      obtain ⟨l, hl, hnone⟩ := ih rest
      refine ⟨l, ?_, ?_⟩
      · simp only [responses, hp, (parseAnswer_stable m e).done x hp, hl]
        rfl
      · simpa [responses, hp] using hnone

/-- Bytes that arrive later do not change how the bytes sent so far are read, if all of those bytes
are responses, or the start of one. -/
theorem responses_recv {rs ss : Bytes} (d : Bytes) (all : none ∉ responses (turns limits rs) ss) :
    responses (turns limits (rs ++ d)) ss = responses (turns limits rs) ss := by
  generalize hn : rs.length = n
  induction n using Nat.strongRecOn generalizing rs ss with
  | _ n ih =>
    cases hp : parseRequest limits rs with
    | more =>
      rw [turns_more hp] at all ⊢
      cases he : expectsContinue limits rs with
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte, responses] at all ⊢
        have hss : ss = [] := by
          refine Classical.byContradiction fun hss => all ?_
          simp [hss]
        rw [hss, responses_nil]; rfl
      | true =>
        simp only [he, ↓reduceIte, responses] at all ⊢
        have hss : ss <+: continueResponse := by
          refine Classical.byContradiction fun hss => all ?_
          simp [hss]
        rw [ite_eq_left hss, responses_wait (expectsContinue_append d he) hss]
    | bad why =>
      rw [turns_bad hp, turns_bad (parseRequest_stable.bad d hp),
        expectsContinue_decided d (by rw [hp]; simp)]
    | done r rest =>
      rw [turns_done hp] at all ⊢
      rw [turns_done (parseRequest_stable.done d hp),
        expectsContinue_decided d (by rw [hp]; simp)]
      simp only [responses] at all ⊢
      cases ha : parseAnswer (questionOf (.ok r)) (expectsContinue limits rs) ss with
      | more => rfl
      | bad _ => rfl
      | done v ss' =>
        rw [ha] at all
        simp only [List.mem_cons, reduceCtorEq, false_or] at all ⊢
        rw [ih _ (hn ▸ parseRequest_stable.lt hp) all rfl]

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
  simp [responsesOn, hr, hs]

theorem responsesOn_nil (c : Conn) : responsesOn limits c [] = [] := by
  unfold responsesOn; exact responses_nil _

/-- Bytes that are received do not change how the bytes sent so far are read, if all of those
bytes are responses, or the start of one. -/
theorem responsesOn_recv {c : Conn} {h : List NetEvent} (c' : Conn) (d : Bytes)
    (all : none ∉ responsesOn limits c h) :
    responsesOn limits c (h ++ [.recv c' d]) = responsesOn limits c h := by
  by_cases hc : c' = c
  · subst hc
    unfold responsesOn
    rw [show sent c' (h ++ [.recv c' d]) = sent c' h by simp [sent_append, sent],
      show received c' (h ++ [.recv c' d]) = received c' h ++ d by
        simp [received_append, received]]
    exact responses_recv d all
  · exact responsesOn_other (by simp [received_append, received, hc]) (by simp [sent_append, sent])

/-- Bytes that are sent add to the responses that are read. -/
theorem responsesOn_send (limits : Limits) (c : Conn) (h : List NetEvent) (d : Bytes) :
    ∃ l, responsesOn limits c (h ++ [.send c d]) = responsesOn limits c h ++ l := by
  obtain ⟨l, hl, -⟩ := responses_append (turns limits (received c h)) (sent c h) d
  refine ⟨l, ?_⟩
  unfold responsesOn
  rw [show received c (h ++ [.send c d]) = received c h by simp [received_append, received],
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

/-- The bytes `bytes` are the response `v` to a request with `question`, whatever follows them. -/
def Renders (question : Question) (v : Response) (bytes : Bytes) : Prop :=
  ∀ rest, parseResponse question (bytes ++ rest) = .done v rest

/-- A response to anything but a `HEAD` request is sent with its body. -/
theorem Response.onWire_of_ne {method : Bytes} (h : method ≠ ascii "HEAD") (v : Response) :
    v.onWire method = { v with fields := v.sentFields } := by
  simp [Response.onWire, h]

/-- What the server writes for a response that a handler may give is what a client gets of it. -/
theorem renders_render (question : Question) (now : Nat) (closing : Bool) {v : Response}
    (hv : v.Valid) :
    Renders question (v.onWire question.method)
      (v.render now closing (question.method = ascii "HEAD")) :=
  parseResponse_render question now closing hv

/-- What the server has sent for the next message: `continueResponse` if `told`. -/
def interim (told : Bool) : Bytes := if told then continueResponse else []

/-- The bytes of a response are read as the response also after `continueResponse`, if the client
may have waited for that. -/
theorem Renders.answer {question : Question} {v : Response} {bytes : Bytes}
    (h : Renders question v bytes) {told expects : Bool} (may : told = true → expects = true)
    (rest : Bytes) :
    parseAnswer question expects (interim told ++ (bytes ++ rest)) = .done v rest := by
  cases told with
  | true => rw [may rfl, interim, ite_eq_left rfl, parseAnswer_skip]; exact h rest
  | false =>
    rw [interim, ite_eq_right (by simp), List.nil_append, parseAnswer, ite_eq_right]
    · exact h rest
    · rintro ⟨-, x, hx⟩
      have := h rest
      rw [← hx, parseResponse_continue] at this
      cases this

/-- `ss` is `n` whole responses, to the first `n` messages of `rs`, and then `continueResponse` if
`told`. `buf` is what follows these messages. What follows `ss` is read afresh, as the answers to
the messages of `buf`, whatever arrives later: by `httpOf`, which reads `responses`, and by
`streamOf`, which reads `seenAll`. -/
structure Sent (limits : Limits) (rs buf ss : Bytes) (n : Nat) (told : Bool) : Prop where
  read : ∃ read : List Response, read.length = n ∧
    (∀ later x, responses (turns limits (rs ++ later)) (ss ++ x) =
      read.map some ++ responses (turns limits (buf ++ later)) (interim told ++ x)) ∧
    ∀ later x, seenAll (turns limits (rs ++ later)) (ss ++ x) =
      read.map .complete ++ seenAll (turns limits (buf ++ later)) (interim told ++ x)
  may : told = true → expectsContinue limits buf = true

theorem sent_nil : Sent limits [] [] [] 0 false :=
  ⟨⟨[], rfl, fun _ _ => rfl, fun _ _ => rfl⟩, by simp⟩

/-- More bytes are received. -/
theorem Sent.recv {rs buf ss : Bytes} {n : Nat} {told : Bool}
    (h : Sent limits rs buf ss n told) (d : Bytes) :
    Sent limits (rs ++ d) (buf ++ d) ss n told := by
  obtain ⟨⟨read, hn, h, parts⟩, may⟩ := h
  exact ⟨⟨read, hn, fun later x => by rw [List.append_assoc, List.append_assoc, h],
      fun later x => by rw [List.append_assoc, List.append_assoc, parts]⟩,
    fun t => expectsContinue_append d (may t)⟩

/-- What follows `ss` is read as the answer to the first message of `buf`. -/
theorem Sent.after {rs buf ss : Bytes} {n : Nat} {told : Bool} {m : Except Refusal Request}
    (h : Sent limits rs buf ss n told)
    (hm : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m) :
    ∃ read : List Response, read.length = n ∧
      (∀ a, parseAnswer (questionOf m) (expectsContinue limits buf) (interim told ++ a) = .more →
        responses (turns limits rs) (ss ++ a) = read.map some) ∧
      ∀ a v, parseAnswer (questionOf m) (expectsContinue limits buf) (interim told ++ a) =
          .done v [] →
        responses (turns limits rs) (ss ++ a) = read.map some ++ [some v] := by
  obtain ⟨⟨read, hn, h, -⟩, -⟩ := h
  obtain ⟨l, hl⟩ := turns_head hm
  refine ⟨read, hn, fun a ha => ?_, fun a v ha => ?_⟩
  all_goals
    have := h [] a
    rw [List.append_nil, List.append_nil, hl] at this
    rw [this]
    simp [responses, ha, responses_nil]

/-- The bytes sent so far are `n` responses. -/
theorem Sent.length {rs buf ss : Bytes} {n : Nat} {told : Bool}
    (h : Sent limits rs buf ss n told) : (responses (turns limits rs) ss).length = n := by
  obtain ⟨⟨read, hn, h, -⟩, may⟩ := h
  have h := h [] []
  rw [List.append_nil, List.append_nil, List.append_nil, List.append_nil] at h
  have none : responses (turns limits buf) (interim told) = [] := by
    cases told with
    | false => exact responses_nil _
    | true => exact responses_wait (may rfl) (List.prefix_refl _)
  rw [h, none, List.append_nil, List.length_map, hn]

/-- A whole response is sent. -/
theorem Sent.next {rs buf rest ss : Bytes} {n : Nat} {told : Bool} {r : Request} {v : Response}
    {bytes : Bytes} (h : Sent limits rs buf ss n told)
    (hbuf : parseRequest limits buf = .done r rest)
    (hr : Renders (questionOf (.ok r)) v bytes) :
    Sent limits rs rest (ss ++ bytes) (n + 1) false := by
  obtain ⟨⟨read, hn, h, parts⟩, may⟩ := h
  refine ⟨⟨read ++ [v], by simp [hn], fun later x => ?_, fun later x => ?_⟩, by simp⟩
  · rw [List.append_assoc, h, turns_done (parseRequest_stable.done later hbuf),
      expectsContinue_decided later (by rw [hbuf]; simp), responses,
      hr.answer may x]
    simp [interim]
  · rw [List.append_assoc, parts, turns_done (parseRequest_stable.done later hbuf),
      expectsContinue_decided later (by rw [hbuf]; simp), seenAll,
      hr.answer may x]
    simp [interim]

/-- `continueResponse` is sent. -/
theorem Sent.tell {rs buf ss : Bytes} {n : Nat} (h : Sent limits rs buf ss n false)
    (expects : expectsContinue limits buf = true) :
    Sent limits rs buf (ss ++ continueResponse) n true := by
  obtain ⟨⟨read, hn, h, parts⟩, -⟩ := h
  exact ⟨⟨read, hn, fun later x => by rw [List.append_assoc, h]; rfl,
    fun later x => by rw [List.append_assoc, parts]; rfl⟩, fun _ => expects⟩

/-- The answer to bytes that are refused. -/
theorem renders_refusal (why : Refusal) (now : Nat) :
    Renders (questionOf (.error why)) (.refusal why) ((Response.refusal why).render now true) := by
  have := renders_render ⟨[], []⟩ now true (v := .refusal why) (by cases why <;> decide)
  rwa [show (Response.refusal why).onWire [] = .refusal why by cases why <;> decide,
    show decide (([] : Bytes) = ascii "HEAD") = false from by decide] at this

section send
variable {h : List NetEvent} {c : Conn} {buf ss a d : Bytes} {n : Nat} {told : Bool}
  {m : Except Refusal Request} {v : Response}

theorem responsesOn_sent (hs : sent c h = ss ++ a)
    (hsent : Sent limits (received c h) buf ss n told)
    (hm : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m) :
    ∃ read : List Response, read.length = n ∧
      (parseAnswer (questionOf m) (expectsContinue limits buf) (interim told ++ a) = .more →
        responsesOn limits c h = read.map some) ∧
      (parseAnswer (questionOf m) (expectsContinue limits buf) (interim told ++ (a ++ d)) = .more →
        responsesOn limits c (h ++ [.send c d]) = read.map some) ∧
      ∀ v, parseAnswer (questionOf m) (expectsContinue limits buf) (interim told ++ (a ++ d)) =
          .done v [] →
        responsesOn limits c (h ++ [.send c d]) = read.map some ++ [some v] := by
  obtain ⟨read, hn, hmore, hdone⟩ := hsent.after hm
  have hreq : received c (h ++ [.send c d]) = received c h := by
    simp [received_append, received]
  have hs' : sent c (h ++ [.send c d]) = ss ++ (a ++ d) := by simp [sent_append, sent, hs]
  refine ⟨read, hn, fun ha => ?_, fun ha => ?_, fun v ha => ?_⟩
  · unfold responsesOn; rw [hs]; exact hmore a ha
  · unfold responsesOn; rw [hreq, hs']; exact hmore _ ha
  · unfold responsesOn; rw [hreq, hs']; exact hdone _ v ha

/-- A proper prefix of a response is not a message yet, also after `continueResponse`. -/
theorem Renders.part {question : Question} {a b : Bytes} (h : Renders question v (a ++ b))
    (hne : b ≠ []) {expects : Bool} (may : told = true → expects = true) :
    parseAnswer question expects (interim told ++ a) = .more := by
  have hr := h.answer may []
  rw [List.append_nil, ← List.append_assoc] at hr
  cases ha : parseAnswer question expects (interim told ++ a) with
  | more => rfl
  | bad _ => rw [(parseAnswer_stable question expects).bad b ha] at hr; cases hr
  | done m rest =>
    rw [(parseAnswer_stable question expects).done b ha] at hr
    simp only [Parse.done.injEq, List.append_eq_nil_iff] at hr
    exact absurd hr.2.2 hne

/-- While a response is being sent, as many responses as before are read. -/
theorem responsesOn_length {b : Bytes} (hs : sent c h = ss ++ a)
    (hsent : Sent limits (received c h) buf ss n told)
    (hm : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m)
    (hr : Renders (questionOf m) v (a ++ b)) (hne : b ≠ []) :
    (responsesOn limits c h).length = n := by
  obtain ⟨read, hn, h1, -, -⟩ := responsesOn_sent (d := []) hs hsent hm
  rw [h1 (hr.part hne hsent.may), List.length_map, hn]

/-- A piece of a response that is not the last adds nothing to the HTTP history. -/
theorem httpOf_send_part {b : Bytes} (hs : sent c h = ss ++ a)
    (hsent : Sent limits (received c h) buf ss n told)
    (hm : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m)
    (hr : Renders (questionOf m) v (a ++ d ++ b)) (hne : b ≠ []) :
    httpOf limits (h ++ [.send c d]) = httpOf limits h := by
  obtain ⟨read, hn, h1, h2, -⟩ := responsesOn_sent (d := d) hs hsent hm
  have h1 := h1 (Renders.part (b := d ++ b) (by simpa using hr) (by simp [hne]) hsent.may)
  have h2 := h2 (hr.part hne hsent.may)
  rw [httpOf_snoc]
  simp [eventsAt, newEvents, h1, h2]

/-- The last piece adds the response. -/
theorem httpOf_send_last (hs : sent c h = ss ++ a)
    (hsent : Sent limits (received c h) buf ss n told)
    (hm : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m)
    (hr : Renders (questionOf m) v (a ++ d)) (hd : d ≠ []) (wf : Wf (httpOf limits h)) :
    httpOf limits (h ++ [.send c d]) = httpOf limits h ++ [.resp ⟨c, n⟩ v] := by
  obtain ⟨read, hn, h1, -, h2⟩ := responsesOn_sent (d := d) hs hsent hm
  have h1 := h1 (hr.part hd hsent.may)
  have h2 := h2 v (by simpa using hr.answer hsent.may [])
  rw [httpOf_snoc]
  simp [eventsAt, newEvents, h1, h2, outEvent, hn, not_sentJunk_of_wf c h wf]

/-- `continueResponse` is not in the HTTP history, nor is a piece of it. -/
theorem httpOf_send_continue {b : Bytes} (hs : sent c h = ss ++ a)
    (hsent : Sent limits (received c h) buf ss n false)
    (expects : expectsContinue limits buf = true) (whole : a ++ d ++ b = continueResponse) :
    httpOf limits (h ++ [.send c d]) = httpOf limits h := by
  obtain ⟨⟨read, hn, hread, -⟩, -⟩ := hsent
  have same (x : Bytes) (hx : x <+: continueResponse) :
      responses (turns limits (received c h)) (ss ++ x) = read.map some := by
    have := hread [] x
    rw [List.append_nil, List.append_nil] at this
    rw [this, show interim false ++ x = x from rfl, responses_wait expects hx, List.append_nil]
  have h1 : responsesOn limits c h = read.map some := by
    unfold responsesOn
    rw [hs]; exact same a ⟨d ++ b, by rw [← List.append_assoc]; exact whole⟩
  have h2 : responsesOn limits c (h ++ [.send c d]) = read.map some := by
    unfold responsesOn
    rw [show received c (h ++ [.send c d]) = received c h by simp [received_append, received],
      show sent c (h ++ [.send c d]) = ss ++ (a ++ d) by simp [sent_append, sent, hs]]
    exact same _ ⟨b, whole⟩
  rw [httpOf_snoc]
  simp [eventsAt, newEvents, h1, h2]

end send

end Wandler
