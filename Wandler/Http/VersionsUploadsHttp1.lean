/-
The connections of HTTP/1.1 in the history of a server of HTTP/1.1 and HTTP/2 whose handlers read the
body of a request while it arrives (`uploadsAllOf`).

* `uploadsAllOf_filter_http1`: the events of such a connection are those of `uploadsOf`, as if the
  server had no other connection.
* `mayArriveAll_http1`: what the client adds to the history may be added to it.
-/
module

public import Wandler.Http.VersionsUploadsKnown
public import Wandler.Http.UploadsSteps
public import Wandler.Http.MayLeave
public import Wandler.Http.VersionsSteps

@[expose] public section

namespace Wandler

variable {limits : Limits} {hpack : H2.Compression}

/-! ## The events of one connection -/

theorem streamIn_filter (uploads : List UploadEvent) (c : Conn) :
    wholeOf (streamIn (uploads.filter (fun e => e.conn = c))) =
      (wholeOf (streamIn uploads)).filter (fun e => e.conn = c) := by
  induction uploads with
  | nil => rfl
  | cons e uploads ih =>
    rw [← List.singleton_append, List.filter_append, streamIn_append, wholeOf_append,
      streamIn_append, wholeOf_append, List.filter_append, ih]
    congr 1
    cases e with
    | stream event =>
      cases event with
      | whole event =>
        by_cases isConn : event.conn = c <;>
          simp [UploadEvent.conn, streamIn, wholeOf, isConn]
      | head i h =>
        by_cases isConn : i.conn = c <;> simp [UploadEvent.conn, streamIn, wholeOf, isConn]
      | data i h =>
        by_cases isConn : i.conn = c <;> simp [UploadEvent.conn, streamIn, wholeOf, isConn]
    | arriving i r =>
      by_cases isConn : i.conn = c <;> simp [UploadEvent.conn, streamIn, wholeOf, isConn]
    | early i r =>
      by_cases isConn : i.conn = c <;> simp [UploadEvent.conn, streamIn, wholeOf, isConn]

theorem mem_wholeOf_filter {uploads : List UploadEvent} {c : Conn} {e : Event} (isConn : e.conn = c) :
    e ∈ wholeOf (streamIn (uploads.filter (fun e => e.conn = c))) ↔
      e ∈ wholeOf (streamIn uploads) := by
  rw [streamIn_filter, List.mem_filter]
  exact ⟨And.left, fun mem => ⟨mem, decide_eq_true isConn⟩⟩

theorem arrivedOn_filter (uploads : List UploadEvent) (i : ReqId) :
    Arrived (wholeOf (streamIn (uploads.filter (fun e => e.conn = i.conn)))) i ↔
      Arrived (wholeOf (streamIn uploads)) i := by
  unfold Arrived
  constructor
  · rintro (⟨r, mem⟩ | ⟨why, mem⟩)
    · exact .inl ⟨r, (mem_wholeOf_filter rfl).1 mem⟩
    · exact .inr ⟨why, (mem_wholeOf_filter rfl).1 mem⟩
  · rintro (⟨r, mem⟩ | ⟨why, mem⟩)
    · exact .inl ⟨r, (mem_wholeOf_filter rfl).2 mem⟩
    · exact .inr ⟨why, (mem_wholeOf_filter rfl).2 mem⟩

theorem parts_filter (uploads : List UploadEvent) (c : Conn) (k : Nat) :
    SameParts (streamIn (uploads.filter (fun e => e.conn = c))) (streamIn uploads) ⟨c, k⟩ := by
  induction uploads using snocInduction with
  | nil => exact ⟨rfl, rfl⟩
  | snoc uploads e ih =>
    rw [List.filter_append, streamIn_append, streamIn_append]
    refine ih.append ?_
    by_cases isConn : e.conn = c
    · rw [show [e].filter (fun e => e.conn = c) = [e] by simp [isConn]]; exact ⟨rfl, rfl⟩
    · rw [show [e].filter (fun e => e.conn = c) = [] by simp [isConn]]
      obtain ⟨head, shown⟩ := parts_conn (c := c) (c' := e.conn) isConn
        (streamIn_conn (more := [e]) fun x mem => by cases List.mem_singleton.1 mem; rfl) k
      exact ⟨head.symm, shown.symm⟩

/-- Whether events of a connection may arrive depends on the events of this connection. -/
theorem mayArriveAll_filter {c : Conn} (new : List UploadEvent) :
    ∀ uploads : List UploadEvent, (∀ e ∈ new, e.conn = c) →
      MayArriveAll (uploads.filter (fun e => e.conn = c)) new → MayArriveAll uploads new := by
  induction new with
  | nil => exact fun _ _ _ => trivial
  | cons e new ih =>
    intro uploads all may
    have isConn := all e List.mem_cons_self
    refine ⟨?_, ih _ (fun x mem => all x (List.mem_cons_of_mem _ mem)) (by
      rw [List.filter_append, show [e].filter (fun e => e.conn = c) = [e] by simp [isConn]]
      exact may.2)⟩
    have first := may.1
    subst isConn
    unfold MayArrive at first ⊢
    split at first
    · next i r =>
      exact ⟨fun yes => first.1 ((arrivedOn_filter uploads i).2 yes),
        fun before had => first.2 before ((arrivedIn_filter uploads i.conn i.seq).trans had)⟩
    · next i r =>
      exact ⟨fun yes => first.1 ((arrivedOn_filter uploads i).2 yes),
        fun before had => first.2 before ((arrivedIn_filter uploads i.conn i.seq).trans had)⟩
    · next i why => exact fun yes => first ((arrivedOn_filter uploads i).2 yes)
    · exact first

/-! ## A connection of HTTP/1.1 -/

theorem versionUploadsAt_http1 {own : List NetEvent} {e : NetEvent}
    (version : versionOf (received e.conn own) = .http1) :
    versionUploadsAt limits hpack own e = uploadsAt limits own e := by
  unfold versionUploadsAt; rw [version]

/-- The events of a connection of HTTP/1.1 are those that the server would have on it alone. -/
theorem uploadsAllOf_filter_http1 (unique : hpack.Unique) (h : List NetEvent)
    (wf : Wf (wholeOf (streamIn (uploadsAllOf limits hpack h)))) (c : Conn)
    (version : versionOf (received c (octetsOn c h)) = .http1) :
    (uploadsAllOf limits hpack h).filter (fun e => e.conn = c) = uploadsOf limits (octetsOn c h) := by
  induction h using snocInduction with
  | nil => cases version
  | snoc h e ih =>
    rw [uploadsAllOf_snoc, streamIn_append, wholeOf_append] at wf
    obtain ⟨wfBefore, -⟩ := (wf_append _ _).1 wf
    rw [uploadsAllOf_snoc, List.filter_append]
    have ofConn : ∀ ev ∈ versionUploadsAt limits hpack (octetsOn e.conn h) e, ev.conn = e.conn :=
      versionUploadsAt_conn fun x mem => NetEvent.conn_of_carries (mem_octetsOn mem)
    rw [octetsOn_snoc] at version ⊢
    by_cases carries : e.carries c = true
    · rw [ite_eq_left carries] at version ⊢
      have isConn : e.conn = c := NetEvent.conn_of_carries carries
      rw [isConn] at ofConn ⊢
      have all : (versionUploadsAt limits hpack (octetsOn c h) e).filter (fun e => e.conn = c) =
          versionUploadsAt limits hpack (octetsOn c h) e :=
        List.filter_eq_self.2 fun ev mem => decide_eq_true (ofConn ev mem)
      rw [all]
      obtain ⟨more, grown⟩ := received_snoc c (octetsOn c h) e
      cases was : versionOf (received c (octetsOn c h)) with
      | http1 =>
        rw [ih wfBefore was, versionUploadsAt_http1 (by rw [isConn]; exact was), uploadsOf_snoc]
      | http2 =>
        rw [grown, versionOf_http2 more was] at version
        cases version
      | undecided =>
        have notHttp1 : versionOf (received c (octetsOn c h)) ≠ .http1 := by rw [was]; decide
        rw [uploadsAllOf_filter unique h wfBefore c notHttp1,
          run_undecided unique _ (fun x mem => mem_octetsOn mem)
            ((knows_uploadsAllOf unique h wfBefore c notHttp1).2 was) was, List.nil_append]
        unfold versionUploadsAt
        rw [isConn, was, version]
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

/-! ## What arrives -/

/-- New requests with the next numbers may arrive. Of the first one, a beginning may have arrived. -/
theorem mayArriveAll_requests (c : Conn) (new : List (Except Refusal Request)) :
    ∀ (uploads : List UploadEvent) (n : Nat),
      (∀ k, n ≤ k → ¬ Arrived (wholeOf (streamIn uploads)) ⟨c, k⟩) →
      (∀ r, new[0]? = some (.ok r) → ∀ before, arrivedIn uploads ⟨c, n⟩ = some before →
        before.Begins r) →
      (∀ k, n < k → arrivedIn uploads ⟨c, k⟩ = none) →
      MayArriveAll uploads ((new.mapIdx fun k m => inEvent c (n + k) m).map fun e =>
        .stream (.whole e)) := by
  induction new with
  | nil => exact fun _ _ _ _ _ => trivial
  | cons m new ih =>
    intro uploads n notYet begins nothing
    rw [List.mapIdx_cons, List.map_cons, Nat.add_zero]
    have same : arrivedIn [UploadEvent.stream (.whole (inEvent c n m))] = fun _ => none := by
      funext i; rfl
    refine ⟨?_, ?_⟩
    · cases m with
      | ok r => exact ⟨notYet n (Nat.le_refl _), fun before had => begins r rfl before had⟩
      | error why => exact notYet n (Nat.le_refl _)
    · have := ih (uploads ++ [.stream (.whole (inEvent c n m))]) (n + 1) (fun k le => ?_)
        (fun r _ before had => by
          rw [arrivedIn_append, same, Option.none_or, nothing (n + 1) (Nat.lt_succ_self n)] at had
          cases had)
        (fun k lt => by rw [arrivedIn_append, same, Option.none_or]; exact nothing k (by omega))
      · simpa [Nat.add_assoc, Nat.add_comm 1] using this
      · rw [streamIn_append, wholeOf_append]
        have other : (∀ r, inEvent c n m ≠ .req ⟨c, k⟩ r) ∧
            ∀ why, inEvent c n m ≠ .bad ⟨c, k⟩ why := by
          constructor <;> intro x <;> cases m <;> simp [inEvent] <;> omega
        rintro (⟨r, mem⟩ | ⟨why, mem⟩)
        · rcases List.mem_append.1 mem with mem | mem
          · exact notYet k (by omega) (.inl ⟨r, mem⟩)
          · exact other.1 r (List.mem_singleton.1 (by simpa [streamIn, wholeOf] using mem)).symm
        · rcases List.mem_append.1 mem with mem | mem
          · exact notYet k (by omega) (.inr ⟨why, mem⟩)
          · exact other.2 why
              (List.mem_singleton.1 (by simpa [streamIn, wholeOf] using mem)).symm

/-- The messages that are complete when `d` has arrived. -/
theorem requests_afterMessages (bs d : Bytes)
    (more : parseRequest limits (afterMessages limits bs) = .more) :
    requests limits (bs ++ d) =
      requests limits bs ++ requests limits (afterMessages limits bs ++ d) := by
  generalize hn : bs.length = n
  induction n using Nat.strongRecOn generalizing bs with
  | _ n ih =>
    cases hp : parseRequest limits bs with
    | more => rw [afterMessages_more hp, requests, requests, messages_more parseRequest_stable hp]; rfl
    | bad why => rw [afterMessages_bad hp, hp] at more; cases more
    | done r rest =>
      rw [afterMessages_done hp] at more ⊢
      have := ih _ (hn ▸ parseRequest_stable.lt hp) rest more rfl
      unfold requests at this ⊢
      rw [messages_done parseRequest_stable hp,
        messages_done parseRequest_stable (parseRequest_stable.done d hp), this]
      rfl

/-- On a connection of HTTP/1.1 on which the server has answered only complete requests, what the
client sends adds new requests, and then the one that is arriving. -/
theorem mayArriveAll_http1 {own own₀ : List NetEvent} {c : Conn} (settled : Settled limits own own₀)
    (all : none ∉ responsesOn limits c own) (d : Bytes) :
    MayArriveAll (uploadsOf limits own) (uploadsAt limits own (.recv c d)) := by
  have hr := settled.arrived c
  have countIs : requestsOn limits c own₀ = requestsOn limits c own := by
    unfold requestsOn; rw [hr]
  have notYet : ∀ k, (requestsOn limits c own).length ≤ k →
      ¬ Arrived (wholeOf (streamIn (uploadsOf limits own))) ⟨c, k⟩ := by
    intro k le
    rw [settled.stream, wholeOf_streamOf, arrived_iff (inOrder_httpOf limits own₀),
      (asked_httpOf limits c own₀).1, countIs]
    exact Nat.not_lt.2 le
  obtain ⟨arrivedNow, arrivedLater⟩ := arrivedIn_uploadsOf limits own c
  rw [uploadsAt_recv, mayArriveAll_append]
  have new : (streamAt limits own (.recv c d)).map UploadEvent.stream =
      ((newRequests limits (received c own) d).mapIdx fun k m =>
        inEvent c ((requestsOn limits c own).length + k) m).map fun e => .stream (.whole e) := by
    rw [← eventsAt_of_httpOf (httpOf_recv limits own c d)]
    show ((eventsAt limits own (.recv c d)).map StreamEvent.whole).map UploadEvent.stream = _
    rw [List.map_map]; rfl
  refine ⟨?_, ?_⟩
  · rw [new]
    refine mayArriveAll_requests c _ _ _ notYet (fun r first before had => ?_) arrivedLater
    rw [arrivedNow] at had
    have more := (arriving_some had).1
    have isNew : newRequests limits (received c own) d =
        requests limits (afterMessages limits (received c own) ++ d) := by
      show (requests limits (received c own ++ d)).drop (requests limits (received c own)).length = _
      rw [requests_afterMessages _ d more, List.drop_left]
    rw [isNew] at first
    cases hp : parseRequest limits (afterMessages limits (received c own) ++ d) with
    | more => rw [requests, messages_more parseRequest_stable hp] at first; cases first
    | bad why => rw [requests, messages_bad parseRequest_stable hp] at first; cases first
    | done r' rest =>
      rw [requests, messages_done parseRequest_stable hp] at first
      cases first
      exact arriving_done had hp
  · cases found : arrivingOn limits c (own ++ [.recv c d]) with
    | none => exact trivial
    | some next =>
      obtain ⟨i, r⟩ := next
      have isNext : i = ⟨c, (requestsOn limits c (own₀ ++ [.recv c d])).length⟩ := by
        unfold arrivingOn at found
        obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.1 found
        cases same
        unfold requestsOn
        rw [show received c (own₀ ++ [.recv c d]) = received c (own ++ [.recv c d]) by
          simp [received_append, received, hr]]
      obtain ⟨hs, junk⟩ := settled.same c all
      have whole : wholeOf (streamIn (uploadsOf limits own ++
          (streamAt limits own (.recv c d)).map .stream)) = httpOf limits (own₀ ++ [.recv c d]) := by
        rw [streamIn_append, streamIn_stream, wholeOf_append, settled.stream, wholeOf_streamOf,
          httpOf_snoc, ← (streamAt_congr hr hs (not_sentJunk_of_wf c own₀ settled.wf) junk d).2]
        congr 1
        exact wholeOf_whole _
      refine ⟨⟨by rw [whole, isNext]; exact not_arrived _ _, fun before had => ?_⟩, trivial⟩
      have had : arrivedIn (uploadsOf limits own ++
          (streamAt limits own (.recv c d)).map .stream) i = some before := had
      rw [arrivedIn_append, arrivedIn_stream, Option.none_or] at had
      exact arrivedIn_grows found before had

/-- On a connection on which the server has sent nothing, the history is that of a server that answers
only complete requests. -/
theorem settled_silent {own : List NetEvent} {c : Conn} (single : ∀ e ∈ own, e.carries c = true)
    (silent : ∀ data, .send c data ∉ own) : Settled limits own own := by
  induction own using snocInduction with
  | nil => exact settled_nil
  | snoc own e ih =>
    have before := ih (fun x mem => single x (List.mem_append_left _ mem))
      fun data mem => silent data (List.mem_append_left _ mem)
    have carries := single e (by simp)
    have isConn := NetEvent.conn_of_carries carries
    cases e with
    | accept c' => cases carries
    | close c' => cases carries
    | send c' data =>
      cases isConn
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)
    | recv c' data =>
      cases isConn
      refine before.recv ?_ data
      unfold responsesOn
      rw [show sent c' own = [] from sent_of_no_send
        (fun data mem => silent data (List.mem_append_left _ mem)), responses_nil]
      simp

end Wandler
