/-
Facts about the history with arriving requests of both versions
(`Wandler/Http/VersionsUploads.lean`).

* `streamIn_uploadsAllOf`: if the server answers only complete requests, as the servers of `ServeAll`
  do, it is `streamAllOf`, and the requests that were arriving.
-/
module

public import Wandler.Http.H2.UploadsFacts
public import Wandler.Http.VersionsStepsH2
public import Wandler.Http.VersionsStreamFacts
public import Wandler.Http.VersionsUploads

@[expose] public section

namespace Wandler.H2

variable {limits : Limits} {hpack : Compression}

/-- If the server has sent nothing that it may not send to a request that is complete, the state is
that of the history of complete requests. -/
theorem Uploading.run_of_right (unique : hpack.Unique) {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true)
    (right : ∀ i, Event.junk i ∉ h2Of limits hpack own) :
    ((Uploading.initial hpack).run limits hpack c own).1 =
        { reading := readingsAfter limits hpack own c } ∧
      (readingsAfter limits hpack own c).state.Sound ∧
      (readingsAfter limits hpack own c).junk = false := by
  induction own using snocInduction with
  | nil => exact ⟨rfl, Nat.le_refl _, rfl⟩
  | snoc own e ih =>
    obtain ⟨same, sound, notJunk⟩ := ih (fun x mem => single x (List.mem_append_left _ mem))
      fun i mem => right i (by rw [h2Of_snoc]; exact List.mem_append_left _ mem)
    have here := single e (List.mem_append_right _ (List.mem_singleton.2 rfl))
    rw [Uploading.run_snoc, same]
    dsimp only
    cases e with
    | accept other => cases here
    | close other => cases here
    | recv other octets =>
      obtain rfl : other = c := NetEvent.conn_of_carries here
      obtain ⟨next, -, sound⟩ := Uploading.step_of_right (limits := limits) unique
        (connection := other) sound (.recv other octets) fun _ _ same => by cases same
      rw [next] at sound ⊢
      rw [readingsAfter_recv]
      refine ⟨rfl, sound, ?_⟩
      rw [Reading.receive_junk]; exact notJunk
    | send other octets =>
      obtain rfl : other = c := NetEvent.conn_of_carries here
      have clean : ((readingsAfter limits hpack own other).send hpack other octets).1.junk =
          false := by
        cases isJunk : ((readingsAfter limits hpack own other).send hpack other octets).1.junk with
        | false => rfl
        | true =>
          exact absurd (junk_of_send notJunk isJunk) fun mem => right _ (by
            rw [h2Of_send]; exact List.mem_append_right _ mem)
      obtain ⟨next, -, sound⟩ := Uploading.step_of_right (limits := limits) unique
        (connection := other) sound (.send other octets) fun _ _ same => by cases same; exact clean
      rw [next] at sound ⊢
      rw [readingsAfter_send]
      exact ⟨rfl, sound, clean⟩

end Wandler.H2

namespace Wandler

variable {limits : Limits} {hpack : H2.Compression}

/-! ## More events -/

theorem uploadsAllFrom_append (past h later : List NetEvent) :
    uploadsAllFrom limits hpack past (h ++ later) =
      uploadsAllFrom limits hpack past h ++ uploadsAllFrom limits hpack (past ++ h) later := by
  induction h generalizing past with
  | nil => simp [uploadsAllFrom]
  | cons e h ih => simp [uploadsAllFrom, ih]

/-- What one more network event adds to the history. -/
theorem uploadsAllOf_snoc (h : List NetEvent) (e : NetEvent) :
    uploadsAllOf limits hpack (h ++ [e]) =
      uploadsAllOf limits hpack h ++ versionUploadsAt limits hpack (octetsOn e.conn h) e := by
  simp [uploadsAllOf, uploadsAllFrom_append, uploadsAllFrom]

/-! ## The same history -/

/-- Before the server sends, the history with parts has whole requests only. -/
theorem streamOf_of_no_send {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own) :
    streamOf limits own = (httpOf limits own).map .whole := by
  induction own using snocInduction with
  | nil => rfl
  | snoc own e ih =>
    have here := single e (List.mem_append_right _ (List.mem_singleton.2 rfl))
    rw [streamOf_snoc, httpOf_snoc, List.map_append,
      ih (fun x mem => single x (List.mem_append_left _ mem))
        fun data mem => silent data (List.mem_append_left _ mem)]
    cases e with
    | accept other => cases here
    | close other => cases here
    | recv other data => rfl
    | send other data =>
      cases NetEvent.conn_of_carries here
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)

/-- Before the server sends, a connection of HTTP/2 adds whole requests, and requests that are
arriving. -/
theorem H2.streamIn_run_of_no_send (unique : hpack.Unique) {c : Conn} (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own)
    (right : ∀ i, Event.junk i ∉ h2Of limits hpack own) :
    streamIn ((H2.Uploading.initial hpack).run limits hpack c own).2 =
      (h2Of limits hpack own).map .whole := by
  induction own using snocInduction with
  | nil => rfl
  | snoc own e ih =>
    have here := single e (List.mem_append_right _ (List.mem_singleton.2 rfl))
    have rightBefore : ∀ i, Event.junk i ∉ h2Of limits hpack own := fun i mem => right i (by
      rw [h2Of_snoc]; exact List.mem_append_left _ mem)
    have singleBefore : ∀ x ∈ own, x.carries c = true :=
      fun x mem => single x (List.mem_append_left _ mem)
    obtain ⟨same, sound, -⟩ := Uploading.run_of_right unique own singleBefore rightBefore
    rw [Uploading.run_snoc, same, streamIn_append,
      ih singleBefore (fun data mem => silent data (List.mem_append_left _ mem)) rightBefore]
    cases e with
    | accept other => cases here
    | close other => cases here
    | recv other data =>
      obtain rfl : other = c := NetEvent.conn_of_carries here
      rw [(Uploading.step_of_right unique sound (.recv other data)
        fun _ _ same => by cases same).2.1, h2Of_recv, List.map_append]
    | send other data =>
      cases NetEvent.conn_of_carries here
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)

/-- What one network event adds, if the server answers only complete requests. -/
theorem streamIn_versionUploadsAt (unique : hpack.Unique) {c : Conn} {own : List NetEvent}
    {e : NetEvent} (single : ∀ x ∈ own ++ [e], x.carries c = true)
    (wf : Wf (historyOf limits hpack (own ++ [e]))) :
    streamIn (versionUploadsAt limits hpack own e) = versionStreamAt limits hpack own e := by
  have isConn : e.conn = c := NetEvent.conn_of_carries (single e (by simp))
  have before : ∀ x ∈ own, x.carries c = true := fun x mem => single x (List.mem_append_left _ mem)
  have after := (wf_historyOf_single (limits := limits) (hpack := hpack) _ single).1 wf
  obtain ⟨more, grown⟩ := received_snoc c own e
  have wfBefore : Wf (historyOf limits hpack own) := ((wf_historyOf_snoc own e).1 wf).1
  unfold versionUploadsAt versionStreamAt
  rw [isConn]
  cases version : versionOf (received c own) with
  | http1 =>
    have wf1 := after.2
    rw [grown, versionOf_http1 more version] at wf1
    have all := streamIn_uploadsOf_of_wf wf1
    rw [uploadsOf_snoc, streamOf_snoc, streamIn_append,
      streamIn_uploadsOf_of_wf ((wf_append _ _).1 (httpOf_snoc own e ▸ wf1)).1] at all
    exact List.append_cancel_left all
  | http2 =>
    have wf2 := after.2
    rw [grown, versionOf_http2 more version] at wf2
    have right := not_junk_of_wf wf2
    obtain ⟨same, sound, notJunk⟩ := H2.Uploading.run_of_right unique own before fun i mem =>
      right i (by rw [H2.h2Of_snoc]; exact List.mem_append_left _ mem)
    rw [same]
    cases e with
    | accept other => cases single _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
    | close other => cases single _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
    | recv other data =>
      obtain rfl : other = c := isConn
      dsimp only
      rw [(H2.Uploading.step_of_right unique sound (.recv other data)
          fun _ _ same => by cases same).2.1,
        versionEventsAt_http2 (e := .recv other data) version, H2.h2From_recv]
    | send other data =>
      obtain rfl : other = c := isConn
      refine (H2.Uploading.step_of_right unique sound (.send other data)
        fun _ _ same => ?_).2.1
      cases same
      cases isJunk : ((H2.readingsAfter limits hpack own other).send hpack other data).1.junk with
      | false => rfl
      | true =>
        exact absurd (H2.junk_of_send notJunk isJunk) fun mem => right _ (by
          rw [H2.h2Of_send]; exact List.mem_append_right _ mem)
  | undecided =>
    have silent := no_send_of_undecided (not_sentEarly_of_wf wfBefore) version
    have notSent : ∀ data, e ≠ .send c data := fun data same =>
      after.1 ⟨own, data, [], by rw [same], version⟩
    have silentAll : ∀ data, .send c data ∉ own ++ [e] := fun data mem => by
      rcases List.mem_append.1 mem with old | now
      · exact silent data old
      · exact notSent data (List.mem_singleton.1 now).symm
    have wfAll := after.2
    dsimp only
    unfold versionEventsAt
    rw [isConn, version]
    cases now : versionOf (received c (own ++ [e])) with
    | http1 =>
      rw [now] at wfAll
      dsimp only
      rw [streamIn_uploadsOf_of_wf wfAll, streamOf_of_no_send _ single silentAll]
    | http2 =>
      rw [now] at wfAll
      dsimp only
      rw [H2.streamIn_run_of_no_send unique _ single silentAll (not_junk_of_wf wfAll)]
    | undecided =>
      cases e with
      | send other data => cases isConn; exact absurd rfl (notSent data)
      | _ => rfl

theorem versionUploadsAt_quiet {own : List NetEvent} {e : NetEvent}
    (quiet : ∀ c, e.carries c = false) : versionUploadsAt limits hpack own e = [] := by
  cases e with
  | recv c data => simp [NetEvent.carries] at quiet
  | send c data => simp [NetEvent.carries] at quiet
  | accept c =>
    unfold versionUploadsAt
    have same : received c (own ++ [.accept c]) = received c own := by
      simp [received_append, received]
    dsimp only [NetEvent.conn]
    rw [same]
    cases versionOf (received c own) <;> rfl
  | close c =>
    unfold versionUploadsAt
    have same : received c (own ++ [.close c]) = received c own := by
      simp [received_append, received]
    dsimp only [NetEvent.conn]
    rw [same]
    cases versionOf (received c own) <;> rfl

/-- Accepting a connection adds nothing to the history. -/
theorem uploadsAllOf_accept (h : List NetEvent) (c : Conn) :
    uploadsAllOf limits hpack (h ++ [.accept c]) = uploadsAllOf limits hpack h := by
  rw [uploadsAllOf_snoc, versionUploadsAt_quiet fun _ => rfl, List.append_nil]

/-- Closing a connection adds nothing to the history. -/
theorem uploadsAllOf_close (h : List NetEvent) (c : Conn) :
    uploadsAllOf limits hpack (h ++ [.close c]) = uploadsAllOf limits hpack h := by
  rw [uploadsAllOf_snoc, versionUploadsAt_quiet fun _ => rfl, List.append_nil]

/-- **The same history.** If the server answers only complete requests, `uploadsAllOf` has the
events of `streamAllOf`, and the requests that were arriving. -/
theorem streamIn_uploadsAllOf (unique : hpack.Unique) {h : List NetEvent}
    (wf : Wf (historyOf limits hpack h)) :
    streamIn (uploadsAllOf limits hpack h) = streamAllOf limits hpack h := by
  induction h using snocInduction with
  | nil => rfl
  | snoc h e ih =>
    obtain ⟨before, now⟩ := (wf_historyOf_snoc h e).1 wf
    cases e with
    | accept c => rw [uploadsAllOf_accept, streamAllOf_accept, ih before]
    | close c => rw [uploadsAllOf_close, streamAllOf_close, ih before]
    | recv c data | send c data =>
      rw [uploadsAllOf_snoc, streamAllOf_snoc, streamIn_append, ih before,
        streamIn_versionUploadsAt unique (c := c) (fun x mem => ?_) now]
      rcases List.mem_append.1 mem with old | here
      · exact mem_octetsOn old
      · cases List.mem_singleton.1 here; simp [NetEvent.carries]

end Wandler
