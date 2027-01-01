/-
What is proved of `historyOf`, the HTTP history of a server whose connections speak HTTP/1.1 or
HTTP/2.

* `historyOf_conn`: the events of a connection in the history are the history of the octets of
  that connection alone (`octetsOn`).
* `historyOf_single`: the history of one connection is what `httpOf` reads of it, if the client
  speaks HTTP/1.1, and what `h2Of` reads of it, if the client speaks HTTP/2. This holds if the
  server has sent nothing on the connection before it knew the version (`SentEarly`).
* `wf_iff_conns`: a history is well-formed exactly if the events of each connection are.

So what is proved of `httpOf` and of `h2Of` for one connection is proved of `historyOf`.
-/
module

public import Wandler.Http.InOrder
public import Wandler.Http.Versions

@[expose] public section

namespace Wandler

open H2 (clientPreface h2Of h2From readingsAfter)

/-! ## The version does not change -/

theorem versionOf_http2 {received : Bytes} (more : Bytes) (h : versionOf received = .http2) :
    versionOf (received ++ more) = .http2 := by
  unfold versionOf at h ⊢
  split at h
  · next isPreface => rw [ite_eq_left (isPreface.trans (List.prefix_append _ _))]
  · split at h <;> cases h

theorem versionOf_http1 {received : Bytes} (more : Bytes) (h : versionOf received = .http1) :
    versionOf (received ++ more) = .http1 := by
  unfold versionOf at h ⊢
  split at h
  · cases h
  · next notPreface =>
    split at h
    · cases h
    · next notStart =>
      have first : ¬ clientPreface <+: received ++ more := fun isPreface =>
        (List.prefix_or_prefix_of_prefix isPreface (List.prefix_append received more)).elim
          notPreface notStart
      have second : ¬ received ++ more <+: clientPreface := fun isStart =>
        notStart ((List.prefix_append received more).trans isStart)
      rw [ite_eq_right first, ite_eq_right second]

/-! ## The octets of one connection -/

theorem NetEvent.conn_of_carries {c : Conn} {e : NetEvent} (carries : e.carries c = true) :
    e.conn = c := by
  cases e <;> simp_all [NetEvent.carries, NetEvent.conn]

theorem octetsOn_snoc (c : Conn) (h : List NetEvent) (e : NetEvent) :
    octetsOn c (h ++ [e]) = if e.carries c then octetsOn c h ++ [e] else octetsOn c h := by
  unfold octetsOn
  rw [List.filter_append]
  by_cases here : e.carries c = true
  · simp [here]
  · simp [here]

theorem octetsOn_self {c : Conn} {h : List NetEvent} (own : ∀ e ∈ h, e.carries c = true) :
    octetsOn c h = h :=
  List.filter_eq_self.2 own

theorem mem_octetsOn {c : Conn} {h : List NetEvent} {e : NetEvent} (mem : e ∈ octetsOn c h) :
    e.carries c = true := (List.mem_filter.1 mem).2

theorem octetsOn_octetsOn (c : Conn) (h : List NetEvent) :
    octetsOn c (octetsOn c h) = octetsOn c h :=
  octetsOn_self fun _ mem => mem_octetsOn mem

variable {limits : Limits} {hpack : H2.Compression}

theorem eventsAt_conn (own : List NetEvent) (e : NetEvent) :
    ∀ ev ∈ eventsAt limits own e, ev.conn = e.conn := by
  intro ev mem
  cases e with
  | accept c => cases mem
  | close c => cases mem
  | recv c data =>
    simp only [eventsAt, newEvents, List.mem_mapIdx] at mem
    obtain ⟨k, _, rfl⟩ := mem
    generalize (List.drop _ _)[k] = message
    cases message <;> rfl
  | send c data =>
    simp only [eventsAt] at mem
    split at mem
    · cases mem
    · simp only [newEvents, List.mem_mapIdx] at mem
      obtain ⟨k, _, rfl⟩ := mem
      generalize (List.drop _ _)[k] = message
      cases message <;> rfl

theorem httpOf_conn {c : Conn} (h : List NetEvent) (single : ∀ e ∈ h, e.conn = c) :
    ∀ ev ∈ httpOf limits h, ev.conn = c := by
  induction h using snocInduction with
  | nil => exact fun _ mem => by cases mem
  | snoc h e ih =>
    intro ev mem
    rw [httpOf_snoc] at mem
    rcases List.mem_append.1 mem with before | now
    · exact ih (fun x mem => single x (List.mem_append_left _ mem)) ev before
    · exact (eventsAt_conn h e ev now).trans (single e (by simp))

theorem h2From_conn (readings : Conn → H2.Reading hpack.Table) (e : NetEvent) :
    ∀ ev ∈ h2From limits hpack readings [e], ev.conn = e.conn := by
  intro ev mem
  cases e with
  | accept c => simp [h2From] at mem
  | close c => simp [h2From] at mem
  | recv c data =>
    rw [H2.h2From_recv] at mem
    obtain ⟨⟨stream, request⟩, _, rfl⟩ := List.mem_map.1 mem
    cases request <;> rfl
  | send c data =>
    rw [H2.h2From_send] at mem
    rcases H2.send_events _ _ ev mem with ⟨stream, v, rfl⟩ | rfl <;> rfl

theorem h2Of_conn {c : Conn} (h : List NetEvent) (single : ∀ e ∈ h, e.conn = c) :
    ∀ ev ∈ h2Of limits hpack h, ev.conn = c := by
  induction h using snocInduction with
  | nil => exact fun _ mem => by cases mem
  | snoc h e ih =>
    intro ev mem
    rw [H2.h2Of_snoc] at mem
    rcases List.mem_append.1 mem with before | now
    · exact ih (fun x mem => single x (List.mem_append_left _ mem)) ev before
    · exact (h2From_conn _ e ev now).trans (single e (by simp))

/-- What a network event adds to the history is about its connection. -/
theorem versionEventsAt_conn {own : List NetEvent} {e : NetEvent}
    (single : ∀ x ∈ own, x.conn = e.conn) :
    ∀ ev ∈ versionEventsAt limits hpack own e, ev.conn = e.conn := by
  have all : ∀ x ∈ own ++ [e], x.conn = e.conn := fun x mem => by
    rcases List.mem_append.1 mem with before | now
    · exact single x before
    · rw [List.mem_singleton.1 now]
  intro ev mem
  unfold versionEventsAt at mem
  split at mem
  · exact eventsAt_conn own e ev mem
  · exact h2From_conn _ e ev mem
  · exact httpOf_conn _ all ev mem
  · exact h2Of_conn _ all ev mem
  · cases e with
    | send c data => cases List.mem_singleton.1 mem; rfl
    | accept c => cases mem
    | recv c data => cases mem
    | close c => cases mem

/-! ## The history, one network event at a time -/

theorem historyFrom_append (past h later : List NetEvent) :
    historyFrom limits hpack past (h ++ later) =
      historyFrom limits hpack past h ++ historyFrom limits hpack (past ++ h) later := by
  induction h generalizing past with
  | nil => simp [historyFrom]
  | cons e h ih => simp [historyFrom, ih, List.append_assoc]

/-- What one more network event adds to the history. -/
theorem historyOf_snoc (h : List NetEvent) (e : NetEvent) :
    historyOf limits hpack (h ++ [e]) =
      historyOf limits hpack h ++ versionEventsAt limits hpack (octetsOn e.conn h) e := by
  simp [historyOf, historyFrom_append, historyFrom]

/-! ## One connection -/

theorem octetsOn_cons (c : Conn) (e : NetEvent) (h : List NetEvent) :
    octetsOn c (e :: h) = if e.carries c then e :: octetsOn c h else octetsOn c h := by
  unfold octetsOn
  by_cases here : e.carries c = true
  · simp [here]
  · simp [here]

theorem received_octetsOn (c : Conn) (h : List NetEvent) :
    received c (octetsOn c h) = received c h := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    rw [octetsOn_cons]
    cases e with
    | recv other data =>
      by_cases here : other = c
      · rw [ite_eq_left (by simp [NetEvent.carries, here])]
        simp only [received, ih]
      · rw [ite_eq_right (by simp [NetEvent.carries, here]), ih]
        exact (ite_eq_right here).symm
    | send other data =>
      by_cases here : other = c
      · rw [ite_eq_left (by simp [NetEvent.carries, here])]
        simp only [received, ih]
      · rw [ite_eq_right (by simp [NetEvent.carries, here]), ih]
        rfl
    | accept other => rw [ite_eq_right (by simp [NetEvent.carries]), ih]; rfl
    | close other => rw [ite_eq_right (by simp [NetEvent.carries]), ih]; rfl

theorem received_snoc (c : Conn) (h : List NetEvent) (e : NetEvent) :
    ∃ more, received c (h ++ [e]) = received c h ++ more := by
  rw [received_append]
  exact ⟨_, rfl⟩

/-- The history of one connection on which the server has sent nothing before it knew the version:
nothing while the version is not known, then what `httpOf` reads, or what `h2Of` reads. -/
theorem historyOf_single {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (notEarly : ¬ SentEarly c own) :
    historyOf limits hpack own =
      match versionOf (received c own) with
      | .undecided => []
      | .http1 => httpOf limits own
      | .http2 => h2Of limits hpack own := by
  induction own using snocInduction with
  | nil =>
    rw [show versionOf (received c []) = .undecided from show versionOf [] = .undecided by decide]
    rfl
  | snoc own e ih =>
    have isConn : e.conn = c := NetEvent.conn_of_carries (single e (by simp))
    have before : ∀ x ∈ own, x.carries c = true := fun x mem =>
      single x (List.mem_append_left _ mem)
    have wasNotEarly : ¬ SentEarly c own := fun ⟨first, data, after, isOwn, undecided⟩ =>
      notEarly ⟨first, data, after ++ [e], by rw [isOwn]; simp, undecided⟩
    have was := ih before wasNotEarly
    obtain ⟨more, grown⟩ := received_snoc c own e
    rw [historyOf_snoc, isConn, octetsOn_self before, was]
    unfold versionEventsAt
    rw [isConn]
    cases version : versionOf (received c own) with
    | http1 =>
      rw [grown, versionOf_http1 more version]
      exact (httpOf_snoc own e).symm
    | http2 =>
      rw [grown, versionOf_http2 more version]
      exact (H2.h2Of_snoc own e).symm
    | undecided =>
      cases after : versionOf (received c (own ++ [e])) with
      | http1 => rfl
      | http2 => rfl
      | undecided =>
        cases e with
        | send other data =>
          cases isConn
          exact absurd ⟨own, data, [], rfl, version⟩ notEarly
        | accept other => rfl
        | recv other data => rfl
        | close other => rfl

/-! ## Well-formed histories, one connection at a time -/

theorem arrived_filter (H : List Event) (i : ReqId) :
    Arrived (H.filter (·.conn = i.conn)) i ↔ Arrived H i := by
  simp only [Arrived, List.mem_filter]
  constructor
  · rintro (⟨r, mem, _⟩ | ⟨why, mem, _⟩)
    · exact .inl ⟨r, mem⟩
    · exact .inr ⟨why, mem⟩
  · rintro (⟨r, mem⟩ | ⟨why, mem⟩)
    · exact .inl ⟨r, mem, by simp [Event.conn]⟩
    · exact .inr ⟨why, mem, by simp [Event.conn]⟩

theorem responded_filter (H : List Event) (i : ReqId) :
    Responded (H.filter (·.conn = i.conn)) i ↔ Responded H i := by
  simp only [Responded, List.mem_filter]
  exact ⟨fun ⟨v, mem, _⟩ => ⟨v, mem⟩, fun ⟨v, mem⟩ => ⟨v, mem, by simp [Event.conn]⟩⟩

/-- Whether an event is allowed depends on the events of its connection, and on no others. -/
theorem allowed_filter (H : List Event) (e : Event) :
    Allowed (H.filter (·.conn = e.conn)) e ↔ Allowed H e := by
  cases e with
  | req i r => exact not_congr (arrived_filter H i)
  | bad i why => exact not_congr (arrived_filter H i)
  | resp i v => exact and_congr (arrived_filter H i) (not_congr (responded_filter H i))
  | junk i => exact Iff.rfl

/-- A history is well-formed exactly if the events of each connection are. `Wf` compares the names
of requests, and the name of a request has its connection. -/
theorem wf_iff_conns (H : List Event) : Wf H ↔ ∀ c : Conn, Wf (H.filter (·.conn = c)) := by
  induction H using snocInduction with
  | nil => exact ⟨fun _ _ => trivial, fun _ => trivial⟩
  | snoc H e ih =>
    have own : [e].filter (·.conn = e.conn) = [e] := by simp
    rw [wf_snoc, ih]
    constructor
    · rintro ⟨each, allowed⟩ c
      rw [List.filter_append]
      by_cases here : e.conn = c
      · subst here
        rw [own, wf_snoc]
        exact ⟨each _, (allowed_filter H e).2 allowed⟩
      · rw [show [e].filter (·.conn = c) = [] by simp [here], List.append_nil]
        exact each c
    · intro each
      refine ⟨fun c => ?_, ?_⟩
      · have wf := each c
        rw [List.filter_append] at wf
        exact ((wf_append _ _).1 wf).1
      · have wf := each e.conn
        rw [List.filter_append, own, wf_snoc] at wf
        exact (allowed_filter H e).1 wf.2

/-! ## What the server may not do before it knows the version -/

theorem received_send (c other : Conn) (own : List NetEvent) (data : Bytes) :
    received c (own ++ [.send other data]) = received c own := by
  simp [received_append, received]

theorem versionEventsAt_send_early {own : List NetEvent} {c : Conn} {data : Bytes}
    (undecided : versionOf (received c own) = .undecided) :
    versionEventsAt limits hpack own (.send c data) = [.junk ⟨c, 0⟩] := by
  unfold versionEventsAt
  dsimp only [NetEvent.conn]
  rw [received_send, undecided]

theorem historyOf_append (h later : List NetEvent) :
    historyOf limits hpack (h ++ later) =
      historyOf limits hpack h ++ historyFrom limits hpack h later := by
  simp [historyOf, historyFrom_append]

/-- What the server sends before it knows the version is in the history as what it may not send. -/
theorem junk_of_sentEarly {c : Conn} {h : List NetEvent} (early : SentEarly c h) :
    .junk ⟨c, 0⟩ ∈ historyOf limits hpack h := by
  obtain ⟨before, data, after, rfl, undecided⟩ := early
  rw [List.append_cons, historyOf_append, historyOf_snoc]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [show (NetEvent.send c data).conn = c from rfl,
    versionEventsAt_send_early (by rw [received_octetsOn]; exact undecided)]
  exact List.mem_singleton.2 rfl

/-- A well-formed history has nothing that the server may not send. -/
theorem not_junk_of_wf {H : List Event} (wf : Wf H) (i : ReqId) : .junk i ∉ H :=
  H2.not_junk_of_wfFrom wf i

theorem not_sentEarly_of_wf {c : Conn} {h : List NetEvent} (wf : Wf (historyOf limits hpack h)) :
    ¬ SentEarly c h :=
  fun early => not_junk_of_wf wf _ (junk_of_sentEarly early)

/-- The history of one connection is well-formed exactly if the server has sent nothing before it
knew the version, and what `httpOf` reads, or what `h2Of` reads, is well-formed. So what is proved
of a connection of one version holds in a server that speaks both. -/
theorem wf_historyOf_single {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) :
    Wf (historyOf limits hpack own) ↔
      ¬ SentEarly c own ∧
        match versionOf (received c own) with
        | .undecided => True
        | .http1 => Wf (httpOf limits own)
        | .http2 => Wf (h2Of limits hpack own) := by
  constructor
  · intro wf
    have notEarly : ¬ SentEarly c own := not_sentEarly_of_wf wf
    refine ⟨notEarly, ?_⟩
    rw [historyOf_single own single notEarly] at wf
    generalize versionOf (received c own) = version at wf ⊢
    cases version
    · trivial
    · exact wf
    · exact wf
  · rintro ⟨notEarly, wf⟩
    rw [historyOf_single own single notEarly]
    generalize versionOf (received c own) = version at wf ⊢
    cases version
    · trivial
    · exact wf
    · exact wf

/-! ## Clients cannot break well-formedness -/

theorem versionEventsAt_accept (own : List NetEvent) (c : Conn) :
    versionEventsAt limits hpack own (.accept c) = [] := by
  unfold versionEventsAt
  have same : received c (own ++ [.accept c]) = received c own := by
    simp [received_append, received]
  dsimp only [NetEvent.conn]
  rw [same]
  cases versionOf (received c own)
  · rfl
  · rfl
  · simp [h2From]

theorem versionEventsAt_close (own : List NetEvent) (c : Conn) :
    versionEventsAt limits hpack own (.close c) = [] := by
  unfold versionEventsAt
  have same : received c (own ++ [.close c]) = received c own := by
    simp [received_append, received]
  dsimp only [NetEvent.conn]
  rw [same]
  cases versionOf (received c own)
  · rfl
  · rfl
  · simp [h2From]

/-- Accepting a connection adds nothing to the history. -/
theorem historyOf_accept (h : List NetEvent) (c : Conn) :
    historyOf limits hpack (h ++ [.accept c]) = historyOf limits hpack h := by
  rw [historyOf_snoc, versionEventsAt_accept, List.append_nil]

/-- Closing a connection adds nothing to the history. -/
theorem historyOf_close (h : List NetEvent) (c : Conn) :
    historyOf limits hpack (h ++ [.close c]) = historyOf limits hpack h := by
  rw [historyOf_snoc, versionEventsAt_close, List.append_nil]

/-- What a network event adds to the history of its connection alone is what it adds to the
history. -/
theorem historyOf_octetsOn_snoc (h : List NetEvent) (e : NetEvent) :
    historyOf limits hpack (octetsOn e.conn (h ++ [e])) =
      historyOf limits hpack (octetsOn e.conn h ++ [e]) := by
  rw [octetsOn_snoc]
  cases e with
  | recv c data => rw [ite_eq_left (by simp [NetEvent.carries, NetEvent.conn])]
  | send c data => rw [ite_eq_left (by simp [NetEvent.carries, NetEvent.conn])]
  | accept c => rw [ite_eq_right (by simp [NetEvent.carries]), historyOf_accept]
  | close c => rw [ite_eq_right (by simp [NetEvent.carries]), historyOf_close]

/-- The events of a connection in the history are the history of that connection alone: what
happens on other connections does not matter to it. -/
theorem historyOf_conn (c : Conn) (h : List NetEvent) :
    (historyOf limits hpack h).filter (·.conn = c) = historyOf limits hpack (octetsOn c h) := by
  induction h using snocInduction with
  | nil => rfl
  | snoc h e ih =>
    have single : ∀ x ∈ octetsOn e.conn h, x.conn = e.conn := fun x mem =>
      NetEvent.conn_of_carries (mem_octetsOn mem)
    rw [historyOf_snoc, List.filter_append, ih]
    by_cases here : e.conn = c
    · subst here
      rw [historyOf_octetsOn_snoc, historyOf_snoc, octetsOn_octetsOn,
        List.filter_eq_self.2 fun ev mem => by simp [versionEventsAt_conn single ev mem]]
    · rw [octetsOn_snoc, ite_eq_right fun carries => here (NetEvent.conn_of_carries carries),
        List.filter_eq_nil_iff.2 fun ev mem => by
          simp [versionEventsAt_conn single ev mem, here], List.append_nil]

/-- The history is well-formed exactly if the history of each connection alone is. -/
theorem wf_historyOf_iff (h : List NetEvent) :
    Wf (historyOf limits hpack h) ↔ ∀ c, Wf (historyOf limits hpack (octetsOn c h)) := by
  rw [wf_iff_conns]
  exact forall_congr' fun c => by rw [historyOf_conn]

/-- A network event keeps the history well-formed exactly if it keeps the history of its own
connection well-formed. -/
theorem wf_historyOf_snoc (h : List NetEvent) (e : NetEvent) :
    Wf (historyOf limits hpack (h ++ [e])) ↔
      Wf (historyOf limits hpack h) ∧
        Wf (historyOf limits hpack (octetsOn e.conn h ++ [e])) := by
  rw [wf_historyOf_iff, wf_historyOf_iff h]
  constructor
  · intro each
    have own := each e.conn
    rw [historyOf_octetsOn_snoc] at own
    refine ⟨fun c => ?_, own⟩
    by_cases here : e.conn = c
    · subst here
      rw [historyOf_snoc] at own
      exact ((wf_append _ _).1 own).1
    · have wf := each c
      rwa [octetsOn_snoc,
        ite_eq_right fun carries => here (NetEvent.conn_of_carries carries)] at wf
  · rintro ⟨each, own⟩ c
    by_cases here : e.conn = c
    · subst here
      rwa [historyOf_octetsOn_snoc]
    · rw [octetsOn_snoc, ite_eq_right fun carries => here (NetEvent.conn_of_carries carries)]
      exact each c

/-- The server has sent nothing on a connection whose version it does not know, unless it has sent
early. -/
theorem no_send_of_undecided {c : Conn} {own : List NetEvent} (notEarly : ¬ SentEarly c own)
    (undecided : versionOf (received c own) = .undecided) (data : Bytes) :
    .send c data ∉ own := by
  intro mem
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  refine notEarly ⟨before, data, after, rfl, ?_⟩
  rw [received_append] at undecided
  cases version : versionOf (received c before) with
  | undecided => rfl
  | http1 => rw [versionOf_http1 _ version] at undecided; cases undecided
  | http2 => rw [versionOf_http2 _ version] at undecided; cases undecided

/-- What `httpOf` reads of a connection on which the server has sent nothing is well-formed. -/
theorem wf_httpOf_of_no_send {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own) :
    Wf (httpOf limits own) := by
  induction own using snocInduction with
  | nil => exact wf_nil
  | snoc own e ih =>
    have before := ih (fun x mem => single x (List.mem_append_left _ mem))
      (fun data mem => silent data (List.mem_append_left _ mem))
    cases e with
    | accept other => exact wf_accept other before
    | close other => exact wf_close other before
    | recv other data => exact wf_recv other data before
    | send other data =>
      cases NetEvent.conn_of_carries (single (.send other data) (by simp))
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)

/-- What `h2Of` reads of a connection on which the server has sent nothing is well-formed. -/
theorem wf_h2Of_of_no_send {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own) :
    Wf (h2Of limits hpack own) := by
  induction own using snocInduction with
  | nil => exact trivial
  | snoc own e ih =>
    have before := ih (fun x mem => single x (List.mem_append_left _ mem))
      (fun data mem => silent data (List.mem_append_left _ mem))
    cases e with
    | accept other => rw [H2.h2Of_snoc]; simpa [h2From] using before
    | close other => rw [H2.h2Of_snoc]; simpa [h2From] using before
    | recv other data => exact H2.wf_recv other data before
    | send other data =>
      cases NetEvent.conn_of_carries (single (.send other data) (by simp))
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)

theorem not_sentEarly_recv {c : Conn} {own : List NetEvent} (notEarly : ¬ SentEarly c own)
    (other : Conn) (data : Bytes) : ¬ SentEarly c (own ++ [.recv other data]) := by
  rintro ⟨before, sentData, after, same, undecided⟩
  rcases List.eq_nil_or_concat after with rfl | ⟨rest, last, rfl⟩
  · cases List.append_inj_right' same rfl
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at same
    obtain ⟨isOwn, _⟩ := List.append_inj' same rfl
    exact notEarly ⟨before, sentData, rest, isOwn, undecided⟩

/-- Clients cannot make the history ill-formed, whatever they send, and whichever version they
speak. -/
theorem wf_historyOf_recv {h : List NetEvent} (c : Conn) (data : Bytes)
    (wf : Wf (historyOf limits hpack h)) :
    Wf (historyOf limits hpack (h ++ [.recv c data])) := by
  refine (wf_historyOf_snoc h _).2 ⟨wf, ?_⟩
  show Wf (historyOf limits hpack (octetsOn c h ++ [.recv c data]))
  have single : ∀ e ∈ octetsOn c h, e.carries c = true := fun e mem => mem_octetsOn mem
  have all : ∀ e ∈ octetsOn c h ++ [.recv c data], e.carries c = true := fun e mem => by
    rcases List.mem_append.1 mem with before | now
    · exact single e before
    · rw [List.mem_singleton.1 now]; simp [NetEvent.carries]
  obtain ⟨notEarly, was⟩ := (wf_historyOf_single _ single).1 ((wf_historyOf_iff h).1 wf c)
  refine (wf_historyOf_single _ all).2 ⟨not_sentEarly_recv notEarly c data, ?_⟩
  obtain ⟨more, grown⟩ := received_snoc c (octetsOn c h) (.recv c data)
  cases version : versionOf (received c (octetsOn c h)) with
  | http1 =>
    rw [version] at was
    rw [grown, versionOf_http1 more version]
    exact wf_recv c data was
  | http2 =>
    rw [version] at was
    rw [grown, versionOf_http2 more version]
    exact H2.wf_recv c data was
  | undecided =>
    have silent := no_send_of_undecided notEarly version
    cases versionOf (received c (octetsOn c h ++ [.recv c data])) with
    | undecided => trivial
    | http1 => exact wf_recv c data (wf_httpOf_of_no_send _ single silent)
    | http2 => exact H2.wf_recv c data (wf_h2Of_of_no_send _ single silent)

end Wandler
