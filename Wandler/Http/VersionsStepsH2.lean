/-
What a network event adds to the history of a server whose connections speak HTTP/1.1 or HTTP/2, on
a connection of HTTP/2: `Wandler/Http/VersionsSteps.lean`, for that version.

* A network event adds what it adds to `h2Of` of the connection (`versionEventsAt_http2`).
* What the server sends keeps the history well-formed, unless it may not send it
  (`wf_historyOf_send_http2`).
* When the connection preface of the client is complete, the server has read nothing but the preface,
  and the octets after it are those that it has not read yet (`behind_start`).
-/
module

public import Wandler.Http.VersionsSteps
public import Wandler.Http.H2.Behind

@[expose] public section

namespace Wandler

open H2 (h2Of h2From)

variable {limits : Limits} {hpack : H2.Compression}

/-- On a connection of HTTP/2, a network event adds what it adds to `h2Of` of the connection. -/
theorem versionEventsAt_http2 {own : List NetEvent} {e : NetEvent}
    (version : versionOf (received e.conn own) = .http2) :
    versionEventsAt limits hpack own e =
      h2From limits hpack (H2.readingsAfter limits hpack own) [e] := by
  unfold versionEventsAt
  rw [version]

/-- In a well-formed history, what `h2Of` reads of a connection of HTTP/2 is well-formed. -/
theorem wf_h2Of_of_wf {c : Conn} {h : List NetEvent} (wf : Wf (historyOf limits hpack h))
    (version : versionOf (received c (octetsOn c h)) = .http2) :
    Wf (h2Of limits hpack (octetsOn c h)) := by
  have single := ((wf_historyOf_single (limits := limits) (hpack := hpack) (c := c) _
    fun _ mem => mem_octetsOn mem).1 ((wf_historyOf_iff h).1 wf c)).2
  rwa [version] at single

/-- What `h2Of` reads of a connection of HTTP/2 is in the history. -/
theorem mem_historyOf_of_http2 {c : Conn} {h : List NetEvent} {ev : Event}
    (wf : Wf (historyOf limits hpack h))
    (version : versionOf (received c (octetsOn c h)) = .http2)
    (mem : ev ∈ h2Of limits hpack (octetsOn c h)) : ev ∈ historyOf limits hpack h := by
  have notEarly : ¬ SentEarly c (octetsOn c h) :=
    not_sentEarly_of_wf (limits := limits) (hpack := hpack) ((wf_historyOf_iff h).1 wf c)
  have single : historyOf limits hpack (octetsOn c h) = h2Of limits hpack (octetsOn c h) := by
    have single := historyOf_single (limits := limits) (hpack := hpack) (octetsOn c h)
      (fun _ mem => mem_octetsOn mem) notEarly
    rw [version] at single
    exact single
  rw [← single, ← historyOf_conn] at mem
  exact (List.mem_filter.1 mem).1

/-- On a connection of HTTP/2, a network event keeps the history well-formed if it keeps what
`h2Of` reads of the connection well-formed. -/
theorem wf_historyOf_snoc_http2 {h : List NetEvent} {e : NetEvent}
    (carries : e.carries e.conn = true)
    (version : versionOf (received e.conn (octetsOn e.conn h)) = .http2)
    (wf : Wf (historyOf limits hpack h))
    (wf2 : Wf (h2Of limits hpack (octetsOn e.conn h ++ [e]))) :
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
  rw [grown, versionOf_http2 more version]
  exact wf2

/-- What the server sends on a connection of HTTP/2, if it may send it: it adds the responses that
it completes, and the history stays well-formed. -/
theorem wf_historyOf_send_http2 {c : Conn} {h own : List NetEvent} {data : Bytes}
    (same : octetsOn c h = own) (version : versionOf (received c own) = .http2)
    (wf : Wf (historyOf limits hpack h))
    (clean : ((H2.readingsAfter limits hpack own c).send hpack c data).1.junk = false) :
    historyOf limits hpack (h ++ [.send c data]) =
        historyOf limits hpack h ++ ((H2.readingsAfter limits hpack own c).send hpack c data).2 ∧
      Wf (historyOf limits hpack (h ++ [.send c data])) := by
  subst same
  have adds : versionEventsAt limits hpack (octetsOn c h) (.send c data) =
      ((H2.readingsAfter limits hpack (octetsOn c h) c).send hpack c data).2 := by
    rw [versionEventsAt_http2 (e := .send c data) version, H2.h2From_send]
  refine ⟨by rw [historyOf_snoc, show (NetEvent.send c data).conn = c from rfl, adds], ?_⟩
  refine wf_historyOf_snoc_http2 (by simp [NetEvent.carries, NetEvent.conn]) version wf ?_
  have before := wf_h2Of_of_wf wf version
  refine H2.wf_send c data before fun i mem => ?_
  rw [H2.h2Of_snoc, H2.h2From_send] at mem
  rcases List.mem_append.1 mem with old | new
  · exact not_junk_of_wf before i old
  · exact H2.not_junk_of_clean clean i new

/-! ## The connection preface -/

/-- Before the preface of the client is complete, `h2Of` reads nothing. -/
theorem readingsAfter_undecided {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own)
    (undecided : versionOf (received c own) = .undecided) :
    H2.readingsAfter limits hpack own c =
        { H2.Reading.initial hpack with received := received c own } ∧
      h2Of limits hpack own = [] := by
  induction own using snocInduction with
  | nil => exact ⟨rfl, rfl⟩
  | snoc own e ih =>
    cases e with
    | accept other => cases single _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
    | close other => cases single _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
    | send other data =>
      cases NetEvent.conn_of_carries (single _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)
    | recv other data =>
      obtain rfl : other = c :=
        NetEvent.conn_of_carries (single _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
      have grown : received other (own ++ [.recv other data]) = received other own ++ data := by
        simp [received_append, received]
      rw [grown] at undecided
      have before : versionOf (received other own) = .undecided := by
        cases version : versionOf (received other own) with
        | undecided => rfl
        | http1 => rw [versionOf_http1 data version] at undecided; cases undecided
        | http2 => rw [versionOf_http2 data version] at undecided; cases undecided
      obtain ⟨isReading, isEmpty⟩ := ih (fun x mem => single x (List.mem_append_left _ mem))
        (fun sent mem => silent sent (List.mem_append_left _ mem)) before
      have step : ({ H2.Reading.initial hpack with received := received other own } :
          H2.Reading hpack.Table).receive limits hpack data =
          ({ H2.Reading.initial hpack with received := received other own ++ data }, []) := by
        unfold versionOf at undecided
        split at undecided
        · cases undecided
        · next notPreface =>
          split at undecided
          · next isStart =>
            simp [H2.Reading.receive, H2.Reading.initial, H2.Reading.afterPreface, notPreface,
              isStart]
          · cases undecided
      rw [H2.readingsAfter_recv, H2.h2Of_recv, isReading, step, isEmpty, grown]
      exact ⟨rfl, rfl⟩

/-- The reading of a server that has read the preface of the client, and nothing after it. -/
def H2.Reading.start (hpack : H2.Compression) : H2.Reading hpack.Table :=
  { H2.Reading.initial hpack with prefaced := true }

/-- The octets `data` complete the preface of the client. The octets after the preface have arrived,
and the server has not read them. What has arrived by the history is what waits in them. -/
theorem behind_start {c : Conn} {own : List NetEvent} {data : Bytes}
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ sent, .send c sent ∉ own)
    (before : versionOf (received c own) = .undecided)
    (after : versionOf (received c own ++ data) = .http2) :
    H2.Behind limits hpack (H2.readingsAfter limits hpack (own ++ [.recv c data]) c)
        (H2.Reading.start hpack) ((received c own ++ data).drop H2.clientPreface.length) ∧
      h2Of limits hpack (own ++ [.recv c data]) =
        ((H2.Reading.start hpack).waiting limits hpack
          ((received c own ++ data).drop H2.clientPreface.length)).map (H2.arrivedEvent c) ∧
      versionEventsAt limits hpack own (.recv c data) =
        ((H2.Reading.start hpack).waiting limits hpack
          ((received c own ++ data).drop H2.clientPreface.length)).map (H2.arrivedEvent c) := by
  have grown : received c (own ++ [.recv c data]) = received c own ++ data := by
    simp [received_append, received]
  obtain ⟨isReading, isEmpty⟩ := readingsAfter_undecided (limits := limits) (hpack := hpack) own
    single silent before
  have isPreface : H2.clientPreface <+: received c own ++ data := by
    unfold versionOf at after
    split at after
    · assumption
    · split at after <;> cases after
  have step : ({ H2.Reading.initial hpack with received := received c own } :
      H2.Reading hpack.Table).receive limits hpack data =
      (H2.Reading.start hpack).readAll limits hpack
        ((received c own ++ data).drop H2.clientPreface.length) := by
    simp [H2.Reading.receive, H2.Reading.initial, H2.Reading.afterPreface, isPreface,
      H2.Reading.readAll, H2.Reading.start]
  have all : h2Of limits hpack (own ++ [.recv c data]) =
      ((H2.Reading.start hpack).waiting limits hpack
        ((received c own ++ data).drop H2.clientPreface.length)).map (H2.arrivedEvent c) := by
    rw [H2.h2Of_recv, isReading, step, isEmpty]
    rfl
  refine ⟨?_, all, ?_⟩
  · rw [H2.readingsAfter_recv, isReading, step]
    exact ⟨⟨_, rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · rw [← all]
    unfold versionEventsAt
    dsimp only [NetEvent.conn]
    rw [before, grown, after]

end Wandler
