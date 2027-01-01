/-
Facts about the history with parts of a server whose connections speak HTTP/1.1 or HTTP/2
(`Wandler/Http/VersionsStream.lean`).

* `wholeOf_streamAllOf`: without the parts it is `historyOf`.
* `parts_streamAllOf_conn`: the parts of a response depend on its connection, and on no other.
* `parts_streamAllOf_http1`: on a connection that speaks HTTP/1.1, they are those of `streamOf`.
* `tracksParts_streamAllOf`: on a connection that speaks HTTP/2, the state of the connection knows
  them.
-/
module

public import Wandler.Http.H2.StreamFacts
public import Wandler.Http.VersionsStream
public import Wandler.Http.VersionsFacts

@[expose] public section

namespace Wandler

variable {limits : Limits} {hpack : H2.Compression}

/-! ## The history, one network event at a time -/

theorem streamAllFrom_append (past h later : List NetEvent) :
    streamAllFrom limits hpack past (h ++ later) =
      streamAllFrom limits hpack past h ++ streamAllFrom limits hpack (past ++ h) later := by
  induction h generalizing past with
  | nil => simp [streamAllFrom]
  | cons e h ih => simp [streamAllFrom, ih, List.append_assoc]

/-- What one more network event adds. -/
theorem streamAllOf_snoc (h : List NetEvent) (e : NetEvent) :
    streamAllOf limits hpack (h ++ [e]) =
      streamAllOf limits hpack h ++ versionStreamAt limits hpack (octetsOn e.conn h) e := by
  simp [streamAllOf, streamAllFrom_append, streamAllFrom]

/-! ## Without the parts -/

/-- Without the parts, a network event adds what it adds to `historyOf`. -/
theorem wholeOf_versionStreamAt (own : List NetEvent) (e : NetEvent) :
    wholeOf (versionStreamAt limits hpack own e) = versionEventsAt limits hpack own e := by
  unfold versionStreamAt
  split
  · next version =>
    unfold versionEventsAt
    rw [version]
    exact wholeOf_streamAt own _
  · next c octets version =>
    unfold versionEventsAt
    rw [version, H2.wholeOf_sendParts]
    exact (H2.h2From_send _ _ _).symm
  · exact wholeOf_whole _

/-- Without the parts, the history is `historyOf`. -/
theorem wholeOf_streamAllOf (limits : Limits) (hpack : H2.Compression) (h : List NetEvent) :
    wholeOf (streamAllOf limits hpack h) = historyOf limits hpack h := by
  induction h using snocInduction with
  | nil => rfl
  | snoc h e ih =>
    rw [streamAllOf_snoc, historyOf_snoc, wholeOf_append, ih, wholeOf_versionStreamAt]

/-! ## Events that add no parts -/

/-- What the server does not send adds events of whole messages only. -/
theorem versionStreamAt_other {own : List NetEvent} {e : NetEvent}
    (notSent : ∀ c octets, e ≠ .send c octets) :
    versionStreamAt limits hpack own e = (versionEventsAt limits hpack own e).map .whole := by
  cases e with
  | send c octets => exact absurd rfl (notSent c octets)
  | _ =>
    unfold versionStreamAt
    split
    · next version => unfold versionEventsAt; rw [version]; rfl
    · next same => cases same
    · rfl

/-- On a connection of HTTP/2, the server adds the parts that its frames show. -/
theorem versionStreamAt_http2 {c : Conn} {own : List NetEvent} (octets : Bytes)
    (version : versionOf (received c own) = .http2) :
    versionStreamAt limits hpack own (.send c octets) =
      (H2.readingsAfter limits hpack own c).sendParts hpack c octets := by
  unfold versionStreamAt
  simp only [NetEvent.conn, version]

theorem streamAllOf_accept (h : List NetEvent) (c : Conn) :
    streamAllOf limits hpack (h ++ [.accept c]) = streamAllOf limits hpack h := by
  rw [streamAllOf_snoc, versionStreamAt_other (fun _ _ same => by cases same),
    versionEventsAt_accept]
  exact List.append_nil _

theorem streamAllOf_close (h : List NetEvent) (c : Conn) :
    streamAllOf limits hpack (h ++ [.close c]) = streamAllOf limits hpack h := by
  rw [streamAllOf_snoc, versionStreamAt_other (fun _ _ same => by cases same),
    versionEventsAt_close]
  exact List.append_nil _

/-! ## The parts of a response -/

/-- `first` and `second` have the same parts of the response to `i`. -/
def SameParts (first second : List StreamEvent) (i : ReqId) : Prop :=
  headOf first i = headOf second i ∧ shownOf first i = shownOf second i

/-- `events` has no part of the response to `i`. -/
def NoParts (events : List StreamEvent) (i : ReqId) : Prop :=
  headOf events i = none ∧ shownOf events i = []

theorem noParts_whole (events : List Event) (i : ReqId) : NoParts (events.map .whole) i :=
  ⟨headOf_whole _ _, shownOf_whole _ _⟩

theorem SameParts.append {first second more more' : List StreamEvent} {i : ReqId}
    (before : SameParts first second i) (now : SameParts more more' i) :
    SameParts (first ++ more) (second ++ more') i := by
  constructor
  · rw [headOf_append, headOf_append, before.1, now.1]
  · rw [shownOf_append, shownOf_append, before.2, now.2]

theorem NoParts.same {events events' : List StreamEvent} {i : ReqId} (none : NoParts events i)
    (none' : NoParts events' i) : SameParts events events' i :=
  ⟨none.1.trans none'.1.symm, none.2.trans none'.2.symm⟩

theorem NoParts.append_same {events more : List StreamEvent} {i : ReqId} (none : NoParts more i) :
    SameParts (events ++ more) events i := by
  constructor
  · rw [headOf_append, none.1, Option.or_none]
  · rw [shownOf_append, none.2, List.append_nil]

/-- What HTTP/1.1 adds is about the connection of the event. -/
theorem noParts_streamAt {own : List NetEvent} {e : NetEvent} {i : ReqId} (ne : i.conn ≠ e.conn) :
    NoParts (streamAt limits own e) i := by
  cases e with
  | send c octets =>
    have ne : i.conn ≠ c := ne
    unfold streamAt
    split
    · exact ⟨rfl, rfl⟩
    · rw [newParts_eq]
      refine ⟨?_, ?_⟩
      · rw [headOf_append, headOf_whole, headOf_newPartsFrom_conn ne]; rfl
      · rw [shownOf_append, shownOf_whole, shownOf_newPartsFrom_conn ne]; rfl
  | accept c => exact noParts_whole _ i
  | recv c octets => exact noParts_whole _ i
  | close c => exact noParts_whole _ i

/-- What a network event adds is about its connection. -/
theorem noParts_versionStreamAt {own : List NetEvent} {e : NetEvent} {i : ReqId}
    (ne : i.conn ≠ e.conn) : NoParts (versionStreamAt limits hpack own e) i := by
  unfold versionStreamAt
  split
  · exact noParts_streamAt ne
  · next c octets version => exact H2.noParts_sendParts ne _ _
  · exact noParts_whole _ i

/-- The parts of a response depend on the octets of its connection, and on no others. -/
theorem parts_streamAllOf_conn (h : List NetEvent) (i : ReqId) :
    SameParts (streamAllOf limits hpack h) (streamAllOf limits hpack (octetsOn i.conn h)) i := by
  induction h using snocInduction with
  | nil => exact ⟨rfl, rfl⟩
  | snoc h e ih =>
    rw [octetsOn_snoc, streamAllOf_snoc]
    split
    · next carries =>
      have isConn := NetEvent.conn_of_carries carries
      rw [streamAllOf_snoc, isConn, octetsOn_octetsOn]
      exact ih.append ⟨rfl, rfl⟩
    · next carries =>
      have none : NoParts (versionStreamAt limits hpack (octetsOn e.conn h) e) i := by
        by_cases here : i.conn = e.conn
        · rw [versionStreamAt_other fun c octets isSend => ?_]
          · exact noParts_whole _ i
          · subst isSend
            exact carries (by simp [NetEvent.carries, here, NetEvent.conn])
        · exact noParts_versionStreamAt here
      exact ⟨none.append_same.1.trans ih.1, none.append_same.2.trans ih.2⟩

/-- On a connection that does not speak HTTP/2, the parts are those of `streamOf`. -/
theorem parts_streamAllOf_http1 {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (notEarly : ¬ SentEarly c own)
    (version : versionOf (received c own) ≠ .http2) (i : ReqId) :
    SameParts (streamAllOf limits hpack own) (streamOf limits own) i := by
  induction own using snocInduction with
  | nil => exact ⟨rfl, rfl⟩
  | snoc own e ih =>
    have isConn : e.conn = c := NetEvent.conn_of_carries (single e (by simp))
    have before : ∀ x ∈ own, x.carries c = true := fun x mem =>
      single x (List.mem_append_left _ mem)
    obtain ⟨more, grown⟩ := received_snoc c own e
    have wasNot : versionOf (received c own) ≠ .http2 := fun was =>
      version (by rw [grown]; exact versionOf_http2 more was)
    have was := ih before (fun ⟨first, data, after, isOwn, undecided⟩ =>
      notEarly ⟨first, data, after ++ [e], by rw [isOwn]; simp, undecided⟩) wasNot
    rw [streamAllOf_snoc, streamOf_snoc, isConn, octetsOn_self before]
    refine was.append ?_
    cases known : versionOf (received c own) with
    | http1 =>
      unfold versionStreamAt
      rw [isConn, known]
      exact ⟨rfl, rfl⟩
    | http2 => exact absurd known wasNot
    | undecided =>
      cases e with
      | send other octets =>
        cases isConn
        exact absurd ⟨own, octets, [], rfl, known⟩ notEarly
      | accept other =>
        rw [versionStreamAt_other (fun _ _ same => by cases same)]
        exact (noParts_whole _ i).same (noParts_whole _ i)
      | recv other octets =>
        rw [versionStreamAt_other (fun _ _ same => by cases same)]
        exact (noParts_whole _ i).same (noParts_whole _ i)
      | close other =>
        rw [versionStreamAt_other (fun _ _ same => by cases same)]
        exact (noParts_whole _ i).same (noParts_whole _ i)

/-- On a connection that does not speak HTTP/1.1, the state of the connection knows the parts. -/
theorem tracksParts_streamAllOf {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (notEarly : ¬ SentEarly c own)
    (version : versionOf (received c own) ≠ .http1) :
    H2.TracksParts c (H2.readingsAfter limits hpack own c).state
      (streamAllOf limits hpack own) := by
  induction own using snocInduction with
  | nil => exact H2.tracksParts_initial hpack c
  | snoc own e ih =>
    have isConn : e.conn = c := NetEvent.conn_of_carries (single e (by simp))
    have before : ∀ x ∈ own, x.carries c = true := fun x mem =>
      single x (List.mem_append_left _ mem)
    obtain ⟨more, grown⟩ := received_snoc c own e
    have wasNot : versionOf (received c own) ≠ .http1 := fun was =>
      version (by rw [grown]; exact versionOf_http1 more was)
    have was := ih before (fun ⟨first, data, after, isOwn, undecided⟩ =>
      notEarly ⟨first, data, after ++ [e], by rw [isOwn]; simp, undecided⟩) wasNot
    rw [streamAllOf_snoc, H2.readingsAfter_snoc, isConn, octetsOn_self before]
    have carries : e.carries c = true := single e (by simp)
    cases e with
    | accept other => cases carries
    | close other => cases carries
    | recv other octets =>
      have isConn : other = c := isConn
      subst isConn
      rw [versionStreamAt_other (fun _ _ same => by cases same)]
      simp only [H2.readingsFrom, ↓reduceIte]
      exact was.receive octets _
    | send other octets =>
      have isConn : other = c := isConn
      subst isConn
      cases known : versionOf (received other own) with
      | http1 => exact absurd known wasNot
      | undecided => exact absurd ⟨own, octets, [], rfl, known⟩ notEarly
      | http2 =>
        rw [versionStreamAt_http2 octets known]
        simp only [H2.readingsFrom, ↓reduceIte]
        exact was.send octets

/-! ## One connection in the whole history -/

/-- What the server sends on the connection `c` adds what it adds to the octets `own` of `c`. -/
theorem streamAllOf_send {c : Conn} {h own : List NetEvent} (same : octetsOn c h = own)
    (octets : Bytes) :
    streamAllOf limits hpack (h ++ [.send c octets]) =
      streamAllOf limits hpack h ++ versionStreamAt limits hpack own (.send c octets) := by
  subst same
  exact streamAllOf_snoc h (.send c octets)

/-- What is in the history of a connection is in the whole history. -/
theorem mem_historyOf_of_own {c : Conn} {h own : List NetEvent} (same : octetsOn c h = own)
    {event : Event} (mem : event ∈ historyOf limits hpack own) :
    event ∈ historyOf limits hpack h := by
  subst same
  rw [← historyOf_conn] at mem
  exact (List.mem_filter.1 mem).1

/-- A response that may be added to the history of its connection may be added to the whole
history. -/
theorem wf_historyOf_resp {i : ReqId} {h own : List NetEvent} (same : octetsOn i.conn h = own)
    {response : Response} (wf : Wf (historyOf limits hpack h))
    (allowed : Allowed (historyOf limits hpack own) (.resp i response)) :
    Wf (historyOf limits hpack h ++ [.resp i response]) := by
  subst same
  rw [← historyOf_conn] at allowed
  exact (wf_snoc _ _).2 ⟨wf, (allowed_filter _ (.resp i response)).1 allowed⟩

end Wandler
