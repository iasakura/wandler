/-
What a network event adds to the history of a server whose connections speak HTTP/1.1 or HTTP/2,
in the form that the proof of a server uses.

* What a client sends adds only arrivals: requests, and bytes in place of one
  (`versionEventsAt_recv_arrivals`).
* On a connection of HTTP/1.1, a network event adds what it adds to `httpOf` of the connection
  (`versionEventsAt_http1`), and keeps the history well-formed if it keeps `httpOf` of the
  connection well-formed (`wf_historyOf_snoc_http1`). So the theorems about one connection of
  HTTP/1.1 (`Wandler/Http/Progress.lean`) are used as they are.
* The bytes that decide that a client speaks HTTP/1.1 bring all the messages received so far
  (`versionEventsAt_decided_http1`).
-/
module

public import Wandler.Http.Progress
public import Wandler.Http.VersionsFacts

@[expose] public section

namespace Wandler

open H2 (h2Of h2From)

variable {limits : Limits} {hpack : H2.Compression}

/-! ## What a client adds -/

/-- A request arrived, or bytes in place of one. -/
def Event.IsArrival : Event → Prop
  | .req _ _ | .bad _ _ => True
  | .resp _ _ | .junk _ => False

theorem eventsAt_recv_arrivals (own : List NetEvent) (c : Conn) (data : Bytes) :
    ∀ ev ∈ eventsAt limits own (.recv c data), ev.IsArrival := by
  intro ev mem
  simp only [eventsAt, newEvents, List.mem_mapIdx] at mem
  obtain ⟨k, _, rfl⟩ := mem
  generalize (List.drop _ _)[k] = message
  cases message <;> trivial

theorem h2From_recv_arrivals (readings : Conn → H2.Reading hpack.Table) (c : Conn)
    (data : Bytes) : ∀ ev ∈ h2From limits hpack readings [.recv c data], ev.IsArrival := by
  intro ev mem
  rw [H2.h2From_recv] at mem
  obtain ⟨⟨stream, request⟩, _, rfl⟩ := List.mem_map.1 mem
  cases request <;> trivial

/-- What `httpOf` reads of a connection on which the server has sent nothing are arrivals. -/
theorem httpOf_arrivals {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own) :
    ∀ ev ∈ httpOf limits own, ev.IsArrival := by
  induction own using snocInduction with
  | nil => exact fun _ mem => by cases mem
  | snoc own e ih =>
    have before := ih (fun x mem => single x (List.mem_append_left _ mem))
      (fun data mem => silent data (List.mem_append_left _ mem))
    intro ev mem
    rw [httpOf_snoc] at mem
    rcases List.mem_append.1 mem with old | new
    · exact before ev old
    · cases e with
      | accept other => cases new
      | close other => cases new
      | recv other data => exact eventsAt_recv_arrivals own other data ev new
      | send other data =>
        cases NetEvent.conn_of_carries (single (.send other data) (by simp))
        exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)

/-- What `h2Of` reads of a connection on which the server has sent nothing are arrivals. -/
theorem h2Of_arrivals {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own) :
    ∀ ev ∈ h2Of limits hpack own, ev.IsArrival := by
  induction own using snocInduction with
  | nil => exact fun _ mem => by cases mem
  | snoc own e ih =>
    have before := ih (fun x mem => single x (List.mem_append_left _ mem))
      (fun data mem => silent data (List.mem_append_left _ mem))
    intro ev mem
    rw [H2.h2Of_snoc] at mem
    rcases List.mem_append.1 mem with old | new
    · exact before ev old
    · cases e with
      | accept other => simp [h2From] at new
      | close other => simp [h2From] at new
      | recv other data => exact h2From_recv_arrivals _ other data ev new
      | send other data =>
        cases NetEvent.conn_of_carries (single (.send other data) (by simp))
        exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)

/-- What a client sends adds only arrivals to the history, whichever version it speaks, and also
when it decides the version. -/
theorem versionEventsAt_recv_arrivals {c : Conn} {own : List NetEvent} (data : Bytes)
    (single : ∀ e ∈ own, e.carries c = true) (notEarly : ¬ SentEarly c own) :
    ∀ ev ∈ versionEventsAt limits hpack own (.recv c data), ev.IsArrival := by
  have all : ∀ e ∈ own ++ [.recv c data], e.carries c = true := fun e mem => by
    rcases List.mem_append.1 mem with before | now
    · exact single e before
    · rw [List.mem_singleton.1 now]; simp [NetEvent.carries]
  intro ev mem
  unfold versionEventsAt at mem
  dsimp only [NetEvent.conn] at mem
  cases version : versionOf (received c own) with
  | http1 =>
    rw [version] at mem
    exact eventsAt_recv_arrivals own c data ev mem
  | http2 =>
    rw [version] at mem
    exact h2From_recv_arrivals _ c data ev mem
  | undecided =>
    rw [version] at mem
    have silent : ∀ sent, .send c sent ∉ own ++ [.recv c data] := fun sent mem => by
      rcases List.mem_append.1 mem with before | now
      · exact no_send_of_undecided notEarly version sent before
      · cases List.mem_singleton.1 now
    cases after : versionOf (received c (own ++ [.recv c data])) with
    | undecided => rw [after] at mem; cases mem
    | http1 => rw [after] at mem; exact httpOf_arrivals _ all silent ev mem
    | http2 => rw [after] at mem; exact h2Of_arrivals _ all silent ev mem

/-! ## A connection of HTTP/1.1 -/

/-- On a connection of HTTP/1.1, a network event adds what it adds to `httpOf` of the
connection. -/
theorem versionEventsAt_http1 {own : List NetEvent} {e : NetEvent}
    (version : versionOf (received e.conn own) = .http1) :
    versionEventsAt limits hpack own e = eventsAt limits own e := by
  unfold versionEventsAt
  rw [version]

/-- What a network event adds to `httpOf`. -/
theorem eventsAt_of_httpOf {own : List NetEvent} {e : NetEvent} {new : List Event}
    (adds : httpOf limits (own ++ [e]) = httpOf limits own ++ new) : eventsAt limits own e = new :=
  List.append_cancel_left ((httpOf_snoc own e).symm.trans adds)

/-- One more network event is sent early only if it is one: the server sends it before it knows
the version. -/
theorem not_sentEarly_snoc {c : Conn} {own : List NetEvent} {e : NetEvent}
    (notEarly : ¬ SentEarly c own)
    (late : versionOf (received c own) = .undecided → ∀ data, e ≠ .send c data) :
    ¬ SentEarly c (own ++ [e]) := by
  rintro ⟨before, data, after, same, undecided⟩
  rcases List.eq_nil_or_concat after with rfl | ⟨rest, last, rfl⟩
  · obtain ⟨isOwn, isSend⟩ := List.append_inj' same rfl
    cases isOwn
    exact late undecided data (List.singleton_inj.1 isSend)
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at same
    obtain ⟨isOwn, _⟩ := List.append_inj' same rfl
    exact notEarly ⟨before, data, rest, isOwn, undecided⟩

/-- In a well-formed history, what `httpOf` reads of a connection of HTTP/1.1 is well-formed. -/
theorem wf_httpOf_of_wf {c : Conn} {h : List NetEvent} (wf : Wf (historyOf limits hpack h))
    (version : versionOf (received c (octetsOn c h)) = .http1) :
    Wf (httpOf limits (octetsOn c h)) := by
  have single := ((wf_historyOf_single (limits := limits) (hpack := hpack) (c := c) _
    fun _ mem => mem_octetsOn mem).1 ((wf_historyOf_iff h).1 wf c)).2
  rwa [version] at single

/-- What `httpOf` reads of a connection of HTTP/1.1 is in the history. -/
theorem mem_historyOf_of_http1 {c : Conn} {h : List NetEvent} {ev : Event}
    (wf : Wf (historyOf limits hpack h))
    (version : versionOf (received c (octetsOn c h)) = .http1)
    (mem : ev ∈ httpOf limits (octetsOn c h)) : ev ∈ historyOf limits hpack h := by
  have notEarly : ¬ SentEarly c (octetsOn c h) :=
    not_sentEarly_of_wf (limits := limits) (hpack := hpack) ((wf_historyOf_iff h).1 wf c)
  have single : historyOf limits hpack (octetsOn c h) = httpOf limits (octetsOn c h) := by
    have single := historyOf_single (limits := limits) (hpack := hpack) (octetsOn c h)
      (fun _ mem => mem_octetsOn mem) notEarly
    rw [version] at single
    exact single
  rw [← single, ← historyOf_conn] at mem
  exact (List.mem_filter.1 mem).1

/-- On a connection of HTTP/1.1, a network event keeps the history well-formed if it keeps what
`httpOf` reads of the connection well-formed. -/
theorem wf_historyOf_snoc_http1 {h : List NetEvent} {e : NetEvent}
    (carries : e.carries e.conn = true)
    (version : versionOf (received e.conn (octetsOn e.conn h)) = .http1)
    (wf : Wf (historyOf limits hpack h))
    (wf1 : Wf (httpOf limits (octetsOn e.conn h ++ [e]))) :
    Wf (historyOf limits hpack (h ++ [e])) := by
  refine (wf_historyOf_snoc h e).2 ⟨wf, ?_⟩
  have all : ∀ x ∈ octetsOn e.conn h ++ [e], x.carries e.conn = true := fun x mem => by
    rcases List.mem_append.1 mem with before | now
    · exact mem_octetsOn before
    · rw [List.mem_singleton.1 now]; exact carries
  have notEarly : ¬ SentEarly e.conn (octetsOn e.conn h) :=
    not_sentEarly_of_wf (limits := limits) (hpack := hpack) ((wf_historyOf_iff h).1 wf e.conn)
  have late : versionOf (received e.conn (octetsOn e.conn h)) = .undecided →
      ∀ data, e ≠ .send e.conn data := fun undecided => by
    rw [version] at undecided
    cases undecided
  refine (wf_historyOf_single _ all).2 ⟨not_sentEarly_snoc notEarly late, ?_⟩
  obtain ⟨more, grown⟩ := received_snoc e.conn (octetsOn e.conn h) e
  rw [grown, versionOf_http1 more version]
  exact wf1

/-- What a network event adds to `httpOf` of a connection of HTTP/1.1, it adds to the history. -/
theorem historyOf_snoc_http1 {h own : List NetEvent} {e : NetEvent} {new : List Event}
    (same : octetsOn e.conn h = own) (version : versionOf (received e.conn own) = .http1)
    (adds : httpOf limits (own ++ [e]) = httpOf limits own ++ new) :
    historyOf limits hpack (h ++ [e]) = historyOf limits hpack h ++ new := by
  rw [historyOf_snoc, same, versionEventsAt_http1 version, eventsAt_of_httpOf adds]

/-- What `httpOf` reads of a connection on which the server has sent nothing: the messages among
the bytes received, in their order. -/
theorem httpOf_of_no_send {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own) :
    httpOf limits own = (requestsOn limits c own).mapIdx (inEvent c) := by
  induction own using snocInduction with
  | nil =>
    have none : requestsOn limits c [] = [] := messages_more parseRequest_stable parseRequest_nil
    rw [none]
    rfl
  | snoc own e ih =>
    have before := ih (fun x mem => single x (List.mem_append_left _ mem))
      (fun data mem => silent data (List.mem_append_left _ mem))
    have carries := single e (List.mem_append_right _ (List.mem_singleton.2 rfl))
    cases e with
    | accept other => cases carries
    | close other => cases carries
    | send other data =>
      cases NetEvent.conn_of_carries carries
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)
    | recv other data =>
      obtain rfl : other = c := NetEvent.conn_of_carries carries
      obtain ⟨new, grown, -⟩ := requestsOn_append limits other own [.recv other data]
      have drop : newRequests limits (received other own) data = new := by
        unfold requestsOn at grown
        rw [received_append, show received other [.recv other data] = data by simp [received]]
          at grown
        rw [newRequests, grown, List.drop_left]
      rw [httpOf_recv, before, drop, grown, List.mapIdx_append]
      simp only [Nat.add_comm]

/-- Nothing was sent on a connection without a `.send`. -/
theorem sent_of_no_send {c : Conn} {own : List NetEvent} (silent : ∀ data, .send c data ∉ own) :
    sent c own = [] := by
  induction own with
  | nil => rfl
  | cons e own ih =>
    have rest := ih fun data mem => silent data (List.mem_cons_of_mem _ mem)
    cases e with
    | send other data =>
      have other_ne : other ≠ c := fun same => silent data (same ▸ List.mem_cons_self ..)
      simp [sent, other_ne, rest]
    | accept other => exact rest
    | close other => exact rest
    | recv other data => exact rest

/-- The bytes that decide that the client speaks HTTP/1.1 bring all the messages received so far:
nothing was read of the connection before. -/
theorem versionEventsAt_decided_http1 {c : Conn} {own : List NetEvent} {data : Bytes}
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ sent, .send c sent ∉ own)
    (before : versionOf (received c own) = .undecided)
    (after : versionOf (received c own ++ data) = .http1) :
    versionEventsAt limits hpack own (.recv c data) =
      (messages (parseRequest limits) parseRequest_stable.lt (received c own ++ data)).mapIdx
        (inEvent c) := by
  have grown : received c (own ++ [.recv c data]) = received c own ++ data := by
    simp [received_append, received]
  have all : ∀ e ∈ own ++ [.recv c data], e.carries c = true := fun e mem => by
    rcases List.mem_append.1 mem with old | new
    · exact single e old
    · rw [List.mem_singleton.1 new]; simp [NetEvent.carries]
  have none : ∀ sent, .send c sent ∉ own ++ [.recv c data] := fun sent mem => by
    rcases List.mem_append.1 mem with old | new
    · exact silent sent old
    · cases List.mem_singleton.1 new
  unfold versionEventsAt
  dsimp only [NetEvent.conn]
  rw [before, grown, after]
  dsimp only
  rw [httpOf_of_no_send _ all none, requestsOn, grown]

end Wandler
