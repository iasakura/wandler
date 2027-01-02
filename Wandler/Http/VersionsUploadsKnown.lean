/-
What the state of a connection of HTTP/2 knows of the history of the whole server.

* `knows_uploadsAllOf`: if the server has made no mistake, the state of every connection that speaks
  HTTP/2 knows what has arrived of its requests, and which parts of its responses have left
  (`H2.Uploading.Knows`).
-/
module

public import Wandler.Http.H2.UploadsLeave
public import Wandler.Http.VersionsUploadsFacts

@[expose] public section

namespace Wandler

variable {limits : Limits} {hpack : H2.Compression}

/-! ## The connection of an event -/

/-- The connection that an event is about. -/
def UploadEvent.conn : UploadEvent → Conn
  | .stream (.whole event) => event.conn
  | .stream (.head i _) | .stream (.data i _) | .arriving i _ | .early i _ => i.conn

theorem arrivedIn_conn {c c' : Conn} (ne : c' ≠ c) {more : List UploadEvent}
    (all : ∀ e ∈ more, e.conn = c') (stream : Nat) : arrivedIn more ⟨c, stream⟩ = none := by
  unfold arrivedIn
  rw [List.findSome?_eq_none_iff]
  intro e mem
  have isConn := all e (List.mem_reverse.1 mem)
  cases e with
  | arriving i r =>
    refine ite_eq_right fun is => ne ?_
    rw [← isConn, is]
    rfl
  | _ => rfl

theorem streamIn_conn {c' : Conn} {more : List UploadEvent} (all : ∀ e ∈ more, e.conn = c') :
    ∀ e ∈ streamIn more, (UploadEvent.stream e).conn = c' := by
  intro e mem
  obtain ⟨event, isMem, is⟩ := List.mem_filterMap.1 mem
  cases event with
  | stream event => cases is; exact all _ isMem
  | _ => cases is

theorem parts_conn {c c' : Conn} (ne : c' ≠ c) {events : List StreamEvent}
    (all : ∀ e ∈ events, (UploadEvent.stream e).conn = c') (stream : Nat) :
    headOf events ⟨c, stream⟩ = none ∧ shownOf events ⟨c, stream⟩ = [] := by
  induction events with
  | nil => exact ⟨rfl, rfl⟩
  | cons e events ih =>
    obtain ⟨head, shown⟩ := ih fun e mem => all e (List.mem_cons_of_mem _ mem)
    have isConn := all e List.mem_cons_self
    rw [← List.singleton_append, headOf_append, shownOf_append, head, shown]
    cases e with
    | whole event => exact ⟨rfl, rfl⟩
    | head i h =>
      have other : i ≠ ⟨c, stream⟩ := fun is => ne (by rw [← isConn, is]; rfl)
      simp [headOf, shownOf, other]
    | data i content =>
      have other : i ≠ ⟨c, stream⟩ := fun is => ne (by rw [← isConn, is]; rfl)
      simp [headOf, shownOf, other]

theorem wholeOf_conn {c' : Conn} {events : List StreamEvent}
    (all : ∀ e ∈ events, (UploadEvent.stream e).conn = c') :
    ∀ e ∈ wholeOf events, e.conn = c' := by
  intro e mem
  obtain ⟨event, isMem, is⟩ := List.mem_filterMap.1 mem
  cases event with
  | whole event => cases is; exact all _ isMem
  | _ => cases is

/-- Events of another connection change nothing of what the state of a connection knows. -/
theorem H2.Uploading.Knows.other {Table : Type} {c c' : Conn} {uploading : H2.Uploading Table}
    {uploads more : List UploadEvent} (old : uploading.Knows limits c uploads) (ne : c' ≠ c)
    (all : ∀ e ∈ more, e.conn = c') : uploading.Knows limits c (uploads ++ more) := by
  have events := streamIn_conn all
  have wholes := wholeOf_conn events
  refine old.elsewhere (arrivedIn_conn ne all) (fun stream => ?_) (fun stream => ?_)
    (parts_conn ne events)
  · rintro (⟨r, mem⟩ | ⟨why, mem⟩) <;> exact ne (wholes _ mem).symm
  · rintro ⟨v, mem⟩
    exact ne (wholes _ mem).symm

/-! ## The events of a network event are of its connection -/

theorem newEvents_conn {α : Type} {c : Conn} {f : Nat → α → Event} (all : ∀ k m, (f k m).conn = c)
    (old new : List α) : ∀ ev ∈ newEvents f old new, ev.conn = c := by
  intro ev mem
  simp only [newEvents, List.mem_mapIdx] at mem
  obtain ⟨k, _, rfl⟩ := mem
  exact all _ _

theorem newParts_conn (c : Conn) (old new : List Seen) :
    ∀ ev ∈ newParts c old new, (UploadEvent.stream ev).conn = c := by
  intro ev mem
  unfold newParts at mem
  obtain ⟨parts, isPart, mem⟩ := List.mem_flatten.1 mem
  obtain ⟨k, _, rfl⟩ := List.mem_mapIdx.1 isPart
  unfold partsOf at mem
  simp only [List.mem_append] at mem
  rcases mem with (mem | mem) | mem
  all_goals
    split at mem
    · cases List.mem_singleton.1 mem; rfl
    · cases mem

theorem uploadsAt_conn (own : List NetEvent) (e : NetEvent) :
    ∀ ev ∈ uploadsAt limits own e, ev.conn = e.conn := by
  intro ev mem
  cases e with
  | accept c => cases mem
  | close c => cases mem
  | recv c data =>
    unfold uploadsAt at mem
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨event, isMem, rfl⟩ := List.mem_map.1 mem
      exact newEvents_conn (c := c) (fun _ m => by cases m <;> rfl) _ _ _ isMem
    · obtain ⟨⟨i, r⟩, isMem, rfl⟩ := List.mem_map.1 mem
      unfold arrivingOn at isMem
      cases found : arriving limits (afterMessages limits (received c (own ++ [.recv c data]))) with
      | none => rw [found] at isMem; cases isMem
      | some r =>
        rw [found] at isMem
        cases List.mem_singleton.1 isMem
        rfl
  | send c data =>
    unfold uploadsAt at mem
    dsimp only at mem
    split at mem
    · cases mem
    · rcases List.mem_append.1 mem with mem | mem
      · unfold newAnswers at mem
        rcases List.mem_append.1 mem with mem | mem
        · obtain ⟨event, isMem, rfl⟩ := List.mem_map.1 mem
          exact newParts_conn _ _ _ _ isMem
        · split at mem
          · split at mem
            · cases mem
            · cases List.mem_singleton.1 mem; rfl
          · cases mem
      · obtain ⟨event, isMem, rfl⟩ := List.mem_map.1 mem
        exact newEvents_conn (c := c) (fun _ m => by cases m <;> rfl) _ _ _
          (List.mem_filter.1 isMem).1

theorem uploadsOf_conn {c : Conn} (h : List NetEvent) (single : ∀ e ∈ h, e.conn = c) :
    ∀ ev ∈ uploadsOf limits h, ev.conn = c := by
  induction h using snocInduction with
  | nil => exact fun _ mem => by cases mem
  | snoc h e ih =>
    intro ev mem
    rw [uploadsOf_snoc] at mem
    rcases List.mem_append.1 mem with before | now
    · exact ih (fun x mem => single x (List.mem_append_left _ mem)) ev before
    · exact (uploadsAt_conn h e ev now).trans (single e (by simp))

namespace H2

theorem framesUploads_conn {c : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table, ∀ ev ∈ framesUploads limits hpack c reading frames,
      ev.conn = c := by
  induction frames with
  | nil => exact fun _ _ mem => by cases mem
  | cons frame frames ih =>
    intro reading ev mem
    obtain ⟨raw, octets⟩ := frame
    unfold framesUploads at mem
    split at mem
    · cases mem
    · dsimp only at mem
      rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_append.1 mem with mem | mem
        · obtain ⟨⟨stream, request⟩, -, rfl⟩ := List.mem_map.1 mem
          cases request <;> rfl
        · unfold arrivingEvents at mem
          split at mem
          · cases mem
          · split at mem
            · obtain ⟨r, -, rfl⟩ := List.mem_map.1 mem; rfl
            · cases mem
      · exact ih _ ev mem

theorem partEvents_conn {Table : Type} {c : Conn} (client : ClientSide Table)
    (parts : List (Nat × Part)) :
    ∀ early, ∀ ev ∈ (partEvents c client early parts).2, ev.conn = c := by
  induction parts with
  | nil => exact fun _ _ mem => by cases mem
  | cons part parts ih =>
    intro early ev mem
    obtain ⟨stream, part⟩ := part
    by_cases goes : (client.isArriving stream || (early stream).isSome) = true
    · rw [partEvents_early _ _ _ goes] at mem
      rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨left, -, rfl⟩ := List.mem_map.1 mem; rfl
      · exact ih _ ev mem
    · rw [partEvents_whole _ _ _ goes] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · cases part <;> rfl
      · exact ih _ ev mem

theorem Uploading.sendFrames_conn {c : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ uploading : Uploading hpack.Table,
      ∀ ev ∈ (uploading.sendFrames limits hpack c frames).2, ev.conn = c := by
  induction frames with
  | nil => exact fun _ _ mem => by cases mem
  | cons frame frames ih =>
    intro uploading ev mem
    obtain ⟨raw, octets⟩ := frame
    unfold Uploading.sendFrames at mem
    split at mem
    · cases mem
    · dsimp only at mem
      rcases List.mem_append.1 mem with mem | mem
      · unfold Uploading.sendRaw at mem
        dsimp only at mem
        rcases List.mem_append.1 mem with mem | mem
        · exact partEvents_conn _ _ _ ev mem
        · split at mem
          · cases List.mem_singleton.1 mem; rfl
          · cases mem
      · exact ih _ ev mem

theorem Uploading.step_conn {c : Conn} (uploading : Uploading hpack.Table) (e : NetEvent) :
    ∀ ev ∈ (uploading.step limits hpack c e).2, ev.conn = c := by
  intro ev mem
  cases e with
  | accept c => cases mem
  | close c => cases mem
  | recv other data =>
    unfold Uploading.step Reading.receiveUploads at mem
    dsimp only at mem
    split at mem
    · cases mem
    · split at mem
      · cases mem
      · exact framesUploads_conn _ _ ev mem
  | send other data =>
    unfold Uploading.step at mem
    dsimp only at mem
    split at mem
    · cases mem
    · exact Uploading.sendFrames_conn _ _ ev mem

theorem Uploading.run_conn {c : Conn} (own : List NetEvent) :
    ∀ uploading : Uploading hpack.Table, ∀ ev ∈ (uploading.run limits hpack c own).2,
      ev.conn = c := by
  induction own with
  | nil => exact fun _ _ mem => by cases mem
  | cons e own ih =>
    intro uploading ev mem
    unfold Uploading.run at mem
    rcases List.mem_append.1 mem with mem | mem
    · exact uploading.step_conn e ev mem
    · exact ih _ ev mem

/-! ## A mistake of the server is in the history -/

theorem Uploading.junk_of_sendFrames {c : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ uploading : Uploading hpack.Table, uploading.reading.junk = false →
      (uploading.sendFrames limits hpack c frames).1.reading.junk = true →
      .stream (.whole (.junk ⟨c, 0⟩)) ∈ (uploading.sendFrames limits hpack c frames).2 := by
  induction frames with
  | nil => exact fun _ clean junk => by cases clean.symm.trans junk
  | cons frame frames ih =>
    intro uploading clean junk
    obtain ⟨raw, octets⟩ := frame
    unfold Uploading.sendFrames at junk ⊢
    rw [ite_eq_right (by simp [clean])] at junk ⊢
    dsimp only at junk ⊢
    cases now : (uploading.sendRaw limits hpack c raw octets).1.reading.junk with
    | false => exact List.mem_append_right _ (ih _ now junk)
    | true =>
      refine List.mem_append_left _ ?_
      unfold Uploading.sendRaw at now ⊢
      dsimp only at now ⊢
      rw [now]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)

theorem Uploading.junk_of_step {c : Conn} {uploading : Uploading hpack.Table} {e : NetEvent}
    (clean : uploading.reading.junk = false)
    (junk : (uploading.step limits hpack c e).1.reading.junk = true) :
    .stream (.whole (.junk ⟨c, 0⟩)) ∈ (uploading.step limits hpack c e).2 := by
  cases e with
  | accept other => cases clean.symm.trans junk
  | close other => cases clean.symm.trans junk
  | recv other data =>
    unfold Uploading.step at junk
    dsimp only at junk
    rw [Reading.receive_junk, clean] at junk
    cases junk
  | send other data =>
    unfold Uploading.step at junk ⊢
    dsimp only at junk ⊢
    rw [ite_eq_right (by simp [clean])] at junk ⊢
    exact Uploading.junk_of_sendFrames _ _ clean junk

end H2

/-! ## The whole server -/

/-- Before the preface of the client is complete, nothing is read of the connection. -/
theorem run_undecided (unique : hpack.Unique) {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own)
    (undecided : versionOf (received c own) = .undecided) :
    (H2.Uploading.initial hpack).run limits hpack c own =
      ({ reading := { H2.Reading.initial hpack with received := received c own } }, []) := by
  have state : ∀ own : List NetEvent, (∀ e ∈ own, e.carries c = true) →
      (∀ data, .send c data ∉ own) → versionOf (received c own) = .undecided →
      ((H2.Uploading.initial hpack).run limits hpack c own).1 =
        { reading := { H2.Reading.initial hpack with received := received c own } } :=
    fun own single silent undecided => by
      obtain ⟨isReading, isEmpty⟩ := readingsAfter_undecided (limits := limits) (hpack := hpack) own
        single silent undecided
      rw [(H2.Uploading.run_of_right unique own single (by rw [isEmpty]; exact nofun)).1, isReading]
  refine Prod.ext (state own single silent undecided) ?_
  induction own using snocInduction with
  | nil => rfl
  | snoc own e ih =>
    have before : ∀ x ∈ own, x.carries c = true := fun x mem => single x (List.mem_append_left _ mem)
    have silentBefore : ∀ data, .send c data ∉ own := fun data mem =>
      silent data (List.mem_append_left _ mem)
    have wasUndecided : versionOf (received c own) = .undecided := by
      obtain ⟨more, grown⟩ := received_snoc c own e
      rw [grown] at undecided
      cases version : versionOf (received c own) with
      | undecided => rfl
      | http1 => rw [versionOf_http1 more version] at undecided; cases undecided
      | http2 => rw [versionOf_http2 more version] at undecided; cases undecided
    have here := single e (List.mem_append_right _ (List.mem_singleton.2 rfl))
    have after := state (own ++ [e]) single silent undecided
    rw [H2.Uploading.run_snoc] at after ⊢
    dsimp only at after ⊢
    rw [ih before silentBefore wasUndecided, List.nil_append]
    cases e with
    | accept other => cases here
    | close other => cases here
    | send other data =>
      cases NetEvent.conn_of_carries here
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)
    | recv other data =>
      generalize ((H2.Uploading.initial hpack).run limits hpack c own).1 = uploading at after ⊢
      have notPrefaced : (uploading.reading.receive limits hpack data).1.prefaced = false :=
        congrArg (fun u : H2.Uploading hpack.Table => u.reading.prefaced) after
      unfold H2.Uploading.step H2.Reading.receiveUploads
      dsimp only
      unfold H2.Reading.receive at notPrefaced
      split
      · rfl
      · next notFailed =>
        rw [ite_eq_right notFailed] at notPrefaced
        dsimp only at notPrefaced
        split
        · rfl
        · next ready =>
          rw [ite_eq_right ready] at notPrefaced
          rw [(H2.receiveFrames_same _ _).prefaced] at notPrefaced
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at ready
          exact Bool.noConfusion (ready.2.symm.trans notPrefaced)

/-- What a network event adds to the history with arriving requests is about its connection. -/
theorem versionUploadsAt_conn {own : List NetEvent} {e : NetEvent}
    (single : ∀ x ∈ own, x.conn = e.conn) :
    ∀ ev ∈ versionUploadsAt limits hpack own e, ev.conn = e.conn := by
  have all : ∀ x ∈ own ++ [e], x.conn = e.conn := fun x mem => by
    rcases List.mem_append.1 mem with old | now
    · exact single x old
    · cases List.mem_singleton.1 now; rfl
  intro ev mem
  unfold versionUploadsAt at mem
  split at mem
  · exact uploadsAt_conn own e ev mem
  · exact H2.Uploading.step_conn _ e ev mem
  · exact uploadsOf_conn _ all ev mem
  · exact H2.Uploading.run_conn _ _ ev mem
  · split at mem
    · cases List.mem_singleton.1 mem; rfl
    · cases mem

/-- On a connection that does not speak HTTP/1.1, a network event that is no mistake of the server
adds the events of its step, also if it completes the preface of the client. -/
theorem versionUploadsAt_eq_step (unique : hpack.Unique) {c : Conn} {own : List NetEvent}
    {e : NetEvent} (single : ∀ x ∈ own ++ [e], x.carries c = true)
    (silent : versionOf (received c own) = .undecided → ∀ data, .send c data ∉ own)
    (noJunk : ∀ i, .stream (.whole (.junk i)) ∉ versionUploadsAt limits hpack own e)
    (version : versionOf (received c (own ++ [e])) ≠ .http1) :
    versionUploadsAt limits hpack own e =
        (((H2.Uploading.initial hpack).run limits hpack c own).1.step limits hpack c e).2 ∧
      (versionOf (received c (own ++ [e])) = .undecided → ∀ data, .send c data ∉ own ++ [e]) := by
  have isConn : e.conn = c :=
    NetEvent.conn_of_carries (single e (List.mem_append_right _ (List.mem_singleton.2 rfl)))
  obtain ⟨more, grown⟩ := received_snoc c own e
  have wasNot : versionOf (received c own) ≠ .http1 := fun was =>
    version (by rw [grown]; exact versionOf_http1 more was)
  cases was : versionOf (received c own) with
  | http1 => exact absurd was wasNot
  | http2 =>
    refine ⟨by unfold versionUploadsAt; rw [isConn, was], fun isNow => ?_⟩
    rw [grown, versionOf_http2 more was] at isNow; cases isNow
  | undecided =>
    have before := run_undecided (limits := limits) unique own
      (fun x mem => single x (List.mem_append_left _ mem)) (silent was) was
    have notSent : ∀ data, e ≠ .send c data := by
      intro data same
      subst same
      have isNow : received c (own ++ [.send c data]) = received c own := by
        simp [received_append, received]
      refine noJunk ⟨c, 0⟩ ?_
      unfold versionUploadsAt
      dsimp only [NetEvent.conn]
      rw [isNow, was]
      exact List.mem_singleton.2 rfl
    have silentAll : ∀ data, .send c data ∉ own ++ [e] := fun data mem => by
      rcases List.mem_append.1 mem with old | now
      · exact silent was data old
      · exact notSent data (List.mem_singleton.1 now).symm
    refine ⟨?_, fun _ => silentAll⟩
    unfold versionUploadsAt
    rw [isConn, was]
    cases isNow : versionOf (received c (own ++ [e])) with
    | http1 => exact absurd isNow version
    | http2 => dsimp only; rw [H2.Uploading.run_snoc, before]; rfl
    | undecided =>
      have all := run_undecided (limits := limits) unique (own ++ [e]) single silentAll isNow
      rw [H2.Uploading.run_snoc, before] at all
      have nothing := congrArg Prod.snd all
      dsimp only [List.nil_append] at nothing
      rw [before]
      dsimp only
      rw [nothing]
      cases e with
      | send other data => cases isConn; exact absurd rfl (notSent data)
      | _ => rfl

/-- **The state of a connection knows the history.** If the server has made no mistake, then on every
connection that does not speak HTTP/1.1, the state knows what has arrived of each request, and which
parts of each response have left. -/
theorem knows_uploadsAllOf (unique : hpack.Unique) (h : List NetEvent)
    (wf : Wf (wholeOf (streamIn (uploadsAllOf limits hpack h)))) (c : Conn)
    (version : versionOf (received c (octetsOn c h)) ≠ .http1) :
    (((H2.Uploading.initial hpack).run limits hpack c (octetsOn c h)).1.Knows limits c
        (uploadsAllOf limits hpack h) ∧
      ((H2.Uploading.initial hpack).run limits hpack c (octetsOn c h)).1.reading.junk = false) ∧
      (versionOf (received c (octetsOn c h)) = .undecided →
        ∀ data, .send c data ∉ octetsOn c h) := by
  induction h using snocInduction with
  | nil => exact ⟨⟨H2.Uploading.knows_initial hpack c, rfl⟩, fun _ _ mem => by cases mem⟩
  | snoc h e ih =>
    rw [uploadsAllOf_snoc, streamIn_append, wholeOf_append] at wf
    rw [uploadsAllOf_snoc]
    obtain ⟨wfBefore, wfNow⟩ := (wf_append _ _).1 wf
    rw [octetsOn_snoc] at version ⊢
    by_cases carries : e.carries c = true
    · rw [ite_eq_left carries] at version ⊢
      have isConn : e.conn = c := NetEvent.conn_of_carries carries
      rw [isConn] at wfNow ⊢
      have single : ∀ x ∈ octetsOn c h ++ [e], x.carries c = true := fun x mem => by
        rcases List.mem_append.1 mem with old | now
        · exact mem_octetsOn old
        · cases List.mem_singleton.1 now; exact carries
      generalize octetsOn c h = own at ih version wfNow single ⊢
      obtain ⟨more, grown⟩ := received_snoc c own e
      have wasNot : versionOf (received c own) ≠ .http1 := fun was =>
        version (by rw [grown]; exact versionOf_http1 more was)
      obtain ⟨⟨knows, clean⟩, silent⟩ := ih wfBefore wasNot
      have noJunk : ∀ i, .stream (.whole (.junk i)) ∉ versionUploadsAt limits hpack own e :=
        fun i mem => by
          have isMem : Event.junk i ∈ wholeOf (streamIn (versionUploadsAt limits hpack own e)) :=
            List.mem_filterMap.2 ⟨_, List.mem_filterMap.2 ⟨_, mem, rfl⟩, rfl⟩
          exact not_junk_of_wf ((wf_append _ _).2 ⟨wfBefore, wfNow⟩) i
            (List.mem_append_right _ isMem)
      have events := versionUploadsAt_eq_step unique single silent noJunk version
      have cleanAfter : (((H2.Uploading.initial hpack).run limits hpack c own).1.step limits hpack c
          e).1.reading.junk = false := by
        cases isJunk : (((H2.Uploading.initial hpack).run limits hpack c own).1.step limits hpack c
          e).1.reading.junk with
        | false => rfl
        | true =>
          exact absurd (events.1 ▸ H2.Uploading.junk_of_step clean isJunk) (noJunk ⟨c, 0⟩)
      rw [H2.Uploading.run_snoc, events.1]
      exact ⟨⟨knows.step e cleanAfter, cleanAfter⟩, events.2⟩
    · rw [ite_eq_right carries] at version ⊢
      obtain ⟨⟨knows, clean⟩, silent⟩ := ih wfBefore version
      refine ⟨⟨?_, clean⟩, silent⟩
      by_cases isConn : e.conn = c
      · have quiet : ∀ c', e.carries c' = false := by
          cases e with
          | recv other data =>
            exact absurd (by simp [NetEvent.carries]; exact isConn) carries
          | send other data =>
            exact absurd (by simp [NetEvent.carries]; exact isConn) carries
          | _ => exact fun _ => rfl
        rw [versionUploadsAt_quiet quiet, List.append_nil]
        exact knows
      · exact knows.other isConn (versionUploadsAt_conn fun x mem =>
          NetEvent.conn_of_carries (mem_octetsOn mem))

/-- The events of a connection that does not speak HTTP/1.1 are those of its own run. -/
theorem uploadsAllOf_filter (unique : hpack.Unique) (h : List NetEvent)
    (wf : Wf (wholeOf (streamIn (uploadsAllOf limits hpack h)))) (c : Conn)
    (version : versionOf (received c (octetsOn c h)) ≠ .http1) :
    (uploadsAllOf limits hpack h).filter (fun e => e.conn = c) =
      ((H2.Uploading.initial hpack).run limits hpack c (octetsOn c h)).2 := by
  induction h using snocInduction with
  | nil => rfl
  | snoc h e ih =>
    have all := wf
    rw [uploadsAllOf_snoc, streamIn_append, wholeOf_append] at wf
    obtain ⟨wfBefore, -⟩ := (wf_append _ _).1 wf
    rw [uploadsAllOf_snoc, List.filter_append]
    have ofConn : ∀ ev ∈ versionUploadsAt limits hpack (octetsOn e.conn h) e, ev.conn = e.conn :=
      versionUploadsAt_conn fun x mem => NetEvent.conn_of_carries (mem_octetsOn mem)
    rw [octetsOn_snoc] at version ⊢
    by_cases carries : e.carries c = true
    · rw [ite_eq_left carries] at version ⊢
      have isConn : e.conn = c := NetEvent.conn_of_carries carries
      rw [isConn] at ofConn wf ⊢
      have single : ∀ x ∈ octetsOn c h ++ [e], x.carries c = true := fun x mem => by
        rcases List.mem_append.1 mem with old | now
        · exact mem_octetsOn old
        · cases List.mem_singleton.1 now; exact carries
      obtain ⟨more, grown⟩ := received_snoc c (octetsOn c h) e
      have wasNot : versionOf (received c (octetsOn c h)) ≠ .http1 := fun was =>
        version (by rw [grown]; exact versionOf_http1 more was)
      have events := versionUploadsAt_eq_step (limits := limits) unique single
        (knows_uploadsAllOf unique h wfBefore c wasNot).2 (fun i mem => by
          have isMem : Event.junk i ∈
              wholeOf (streamIn (versionUploadsAt limits hpack (octetsOn c h) e)) :=
            List.mem_filterMap.2 ⟨_, List.mem_filterMap.2 ⟨_, mem, rfl⟩, rfl⟩
          exact not_junk_of_wf wf i (List.mem_append_right _ isMem)) version
      rw [H2.Uploading.run_snoc, ih wfBefore wasNot, ← events.1]
      congr 1
      exact List.filter_eq_self.2 fun ev mem => decide_eq_true (ofConn ev mem)
    · rw [ite_eq_right carries] at version ⊢
      rw [ih wfBefore version]
      have nothing : (versionUploadsAt limits hpack (octetsOn e.conn h) e).filter
          (fun e => e.conn = c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ev mem isEv
        have isConn : e.conn = c := (ofConn ev mem).symm.trans (of_decide_eq_true isEv)
        have quiet : ∀ c', e.carries c' = false := by
          cases e with
          | recv other data =>
            exact absurd (by simp [NetEvent.carries]; exact isConn) carries
          | send other data =>
            exact absurd (by simp [NetEvent.carries]; exact isConn) carries
          | _ => exact fun _ => rfl
        rw [versionUploadsAt_quiet quiet] at mem
        cases mem
      rw [nothing, List.append_nil]

theorem mem_filter_conn {uploads : List UploadEvent} {c : Conn} {e : UploadEvent}
    (isConn : e.conn = c) : e ∈ uploads.filter (fun e => e.conn = c) ↔ e ∈ uploads := by
  rw [List.mem_filter]
  exact ⟨And.left, fun mem => ⟨mem, decide_eq_true isConn⟩⟩

theorem arrivedIn_filter (uploads : List UploadEvent) (c : Conn) (stream : Nat) :
    arrivedIn (uploads.filter (fun e => e.conn = c)) ⟨c, stream⟩ = arrivedIn uploads ⟨c, stream⟩ := by
  induction uploads using snocInduction with
  | nil => rfl
  | snoc uploads e ih =>
    rw [List.filter_append, arrivedIn_append, arrivedIn_append, ih]
    congr 1
    by_cases isConn : e.conn = c
    · simp [isConn]
    · rw [show [e].filter (fun e => e.conn = c) = [] by simp [isConn]]
      refine Eq.symm (arrivedIn_conn (c' := e.conn) isConn (fun x mem => ?_) stream)
      cases List.mem_singleton.1 mem; rfl

end Wandler
