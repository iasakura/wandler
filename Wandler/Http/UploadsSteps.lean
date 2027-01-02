/-
What a network event adds to `uploadsOf`, in the form that the proof of a server uses.

A server that answers early has sent `junk` in the sense of `httpOf`, so the theorems about `httpOf`
and `streamOf` do not apply to its history of bytes `h`. They apply to `h` without the bytes of the
early answers: `Settled limits h h₀` says that `h₀` is such a history. The server answers early on
a connection only as the last thing. So on any other connection `h₀` has the same bytes as `h`
(`Settled.same`), and the theorems of `Wandler/Http/Progress.lean` and `Wandler/Http/Parts.lean`
about `h₀` are used as they are.

`SentForUploads` is `Sent` for the responses as `uploadsOf` reads them, and `uploadsAt_send_early` is the
step for a piece of an early answer.
-/
module

public import Wandler.Http.InOrder
public import Wandler.Http.UploadsFacts

@[expose] public section

namespace Wandler

variable {limits : Limits}

/-- `h₀` is `h` without the early answers. It is well-formed, and has the events of `uploadsOf` that
are not about requests that are not complete. The same bytes were received, and where the server has
answered only complete requests, the same bytes were sent. -/
structure Settled (limits : Limits) (h h₀ : List NetEvent) : Prop where
  wf : Wf (httpOf limits h₀)
  stream : streamIn (uploadsOf limits h) = streamOf limits h₀
  arrived : ∀ c, received c h₀ = received c h
  same : ∀ c, none ∉ responsesOn limits c h → sent c h₀ = sent c h ∧ ¬ SentJunk limits c h
  /-- On a connection on which the last thing that the server sent is right, all was. -/
  right : ∀ c, none ∉ answersOn limits c h → ¬ SentWrong limits c h

theorem settled_nil : Settled limits [] [] where
  wf := wf_nil
  stream := rfl
  arrived _ := rfl
  same c _ := ⟨rfl, by
    rintro ⟨n, _, junk⟩
    rw [List.take_nil, responsesOn_nil] at junk
    cases junk⟩
  right c _ := by
    rintro ⟨n, _, wrong⟩
    rw [List.take_nil] at wrong
    unfold answersOn at wrong
    rw [show sent c [] = [] from rfl, responses_nil] at wrong
    cases wrong

/-- What is read of the responses on a connection depends on its bytes alone. -/
theorem responsesOn_congr {c : Conn} {h h' : List NetEvent} (hr : received c h = received c h')
    (hs : sent c h = sent c h') : responsesOn limits c h = responsesOn limits c h' := by
  unfold responsesOn; rw [hr, hs]

theorem answersOn_congr {c : Conn} {h h' : List NetEvent} (hr : received c h = received c h')
    (hs : sent c h = sent c h') : answersOn limits c h = answersOn limits c h' := by
  unfold answersOn; rw [hr, hs]

theorem streamAt_congr {c : Conn} {h h' : List NetEvent} (hr : received c h = received c h')
    (hs : sent c h = sent c h') (right : ¬ SentJunk limits c h) (right' : ¬ SentJunk limits c h')
    (d : Bytes) : streamAt limits h (.send c d) = streamAt limits h' (.send c d) ∧
      streamAt limits h (.recv c d) = streamAt limits h' (.recv c d) := by
  simp only [streamAt, eventsAt, requestsOn, responsesOn, seenOn, received_append, sent_append, hr,
    hs, right, right', ite_false, and_self]

/-- An event that is not about the connection `c`. -/
theorem other_conn {c : Conn} (h : List NetEvent) {e : NetEvent}
    (hr : received c (h ++ [e]) = received c h) (hs : sent c (h ++ [e]) = sent c h) :
    (none ∈ responsesOn limits c (h ++ [e]) ↔ none ∈ responsesOn limits c h) ∧
      (none ∈ answersOn limits c (h ++ [e]) ↔ none ∈ answersOn limits c h) ∧
      ((none ∉ responsesOn limits c h → ¬ SentJunk limits c h) →
        none ∉ responsesOn limits c h → ¬ SentJunk limits c (h ++ [e])) ∧
      ((none ∉ answersOn limits c h → ¬ SentWrong limits c h) →
        none ∉ answersOn limits c h → ¬ SentWrong limits c (h ++ [e])) := by
  rw [sentJunk_snoc, sentWrong_snoc, responsesOn_congr hr hs, answersOn_congr hr hs]
  exact ⟨.rfl, .rfl, fun before all => not_or.2 ⟨before all, all⟩,
    fun before all => not_or.2 ⟨before all, all⟩⟩

namespace Settled
variable {h h₀ : List NetEvent}

/-- A connection is accepted, or closed. -/
theorem quiet (settled : Settled limits h h₀) {e : NetEvent}
    (hr : ∀ c, received c (h ++ [e]) = received c h) (hs : ∀ c, sent c (h ++ [e]) = sent c h)
    (none : uploadsAt limits h e = []) : Settled limits (h ++ [e]) h₀ where
  wf := settled.wf
  stream := by rw [uploadsOf_snoc, none, List.append_nil]; exact settled.stream
  arrived c := (settled.arrived c).trans (hr c).symm
  same c all := by
    obtain ⟨same, -, junk, -⟩ := other_conn (limits := limits) h (hr c) (hs c)
    have all := fun found => all (same.2 found)
    exact ⟨(settled.same c all).1.trans (hs c).symm,
      junk (fun all => (settled.same c all).2) all⟩
  right c all := by
    obtain ⟨-, same, -, wrong⟩ := other_conn (limits := limits) h (hr c) (hs c)
    exact wrong (settled.right c) fun found => all (same.2 found)

/-- Bytes are received on a connection on which the server has answered only complete requests. -/
theorem recv (settled : Settled limits h h₀) {c : Conn} (all : none ∉ responsesOn limits c h)
    (d : Bytes) : Settled limits (h ++ [.recv c d]) (h₀ ++ [.recv c d]) := by
  have hr := settled.arrived c
  obtain ⟨hs, junk⟩ := settled.same c all
  have junk₀ := not_sentJunk_of_wf c h₀ settled.wf
  refine ⟨wf_recv c d settled.wf, ?_,
    fun c' => by rw [received_append, received_append, settled.arrived],
    fun c' all' => ?_, fun c' all' => ?_⟩
  · rw [uploadsOf_snoc, streamOf_snoc, streamIn_append, settled.stream, uploadsAt_recv,
      streamIn_append, streamIn_stream, (streamAt_congr hr hs junk₀ junk d).2]
    cases arrivingOn limits c (h ++ [.recv c d]) <;> simp [streamIn]
  · by_cases here : c = c'
    · subst here
      refine ⟨by simp [sent_append, sent, hs], ?_⟩
      rw [sentJunk_snoc]
      exact not_or.2 ⟨junk, all'⟩
    · have hr' : received c' (h ++ [.recv c d]) = received c' h := by
        simp [received_append, received, here]
      have hs' : sent c' (h ++ [.recv c d]) = sent c' h := by simp [sent_append, sent]
      obtain ⟨same, -, junk', -⟩ := other_conn (limits := limits) h hr' hs'
      have all' := fun found => all' (same.2 found)
      refine ⟨?_, junk' (fun all => (settled.same c' all).2) all'⟩
      rw [hs', ← (settled.same c' all').1]; simp [sent_append, sent]
  · by_cases here : c = c'
    · subst here
      rw [sentWrong_snoc]
      exact not_or.2 ⟨not_sentWrong junk, all'⟩
    · obtain ⟨-, same, -, wrong⟩ := other_conn (limits := limits) (c := c') h
        (e := .recv c d) (by simp [received_append, received, here]) (by simp [sent_append, sent])
      exact wrong (settled.right c') fun found => all' (same.2 found)

/-- What the server sends on `c` does not matter to other connections. -/
theorem send_others (settled : Settled limits h h₀) (c : Conn) (d : Bytes) {h₁ : List NetEvent}
    (isNext : h₁ = h₀ ∨ h₁ = h₀ ++ [.send c d]) {c' : Conn} (ne : c ≠ c') :
    (none ∉ responsesOn limits c' (h ++ [.send c d]) →
      sent c' h₁ = sent c' (h ++ [.send c d]) ∧ ¬ SentJunk limits c' (h ++ [.send c d])) ∧
      (none ∉ answersOn limits c' (h ++ [.send c d]) →
        ¬ SentWrong limits c' (h ++ [.send c d])) := by
  have hr (h : List NetEvent) : received c' (h ++ [.send c d]) = received c' h := by
    simp [received_append, received]
  have hs (h : List NetEvent) : sent c' (h ++ [.send c d]) = sent c' h := by
    simp [sent_append, sent, ne]
  obtain ⟨same, same', junk, wrong⟩ := other_conn (limits := limits) h (hr h) (hs h)
  refine ⟨fun all => ?_, fun all => wrong (settled.right c') fun found => all (same'.2 found)⟩
  have all := fun found => all (same.2 found)
  have s := (settled.same c' all).1
  refine ⟨?_, junk (fun all => (settled.same c' all).2) all⟩
  rcases isNext with rfl | rfl
  · rw [hs, s]
  · rw [hs, hs, s]

/-- Bytes that answer complete requests, or say `100 Continue`, are in `h₀` too. -/
theorem send (settled : Settled limits h h₀) {c : Conn} {d : Bytes}
    (all : none ∉ responsesOn limits c (h ++ [.send c d]))
    (wf : Wf (httpOf limits (h₀ ++ [.send c d]))) :
    Settled limits (h ++ [.send c d]) (h₀ ++ [.send c d]) ∧
      uploadsAt limits h (.send c d) = (streamAt limits h₀ (.send c d)).map .stream := by
  obtain ⟨more, hmore⟩ := responsesOn_send limits c h d
  have before : none ∉ responsesOn limits c h := fun found =>
    all (by rw [hmore]; exact List.mem_append_left _ found)
  have hr := settled.arrived c
  obtain ⟨hs, junk⟩ := settled.same c before
  have junk₀ := not_sentJunk_of_wf c h₀ settled.wf
  have junk' : ¬ SentJunk limits c (h ++ [.send c d]) := by
    rw [sentJunk_snoc]; exact not_or.2 ⟨junk, all⟩
  have added : uploadsAt limits h (.send c d) = (streamAt limits h₀ (.send c d)).map .stream := by
    rw [uploadsAt_send junk', (streamAt_congr hr hs junk₀ junk d).1]
  refine ⟨⟨wf, ?_, fun c' => by rw [received_append, received_append, settled.arrived],
    fun c' all' => ?_, fun c' all' => ?_⟩, added⟩
  · rw [uploadsOf_snoc, streamOf_snoc, streamIn_append, settled.stream, added, streamIn_stream]
  · by_cases here : c = c'
    · subst here
      exact ⟨by simp [sent_append, sent, hs], junk'⟩
    · exact (settled.send_others c d (.inr rfl) here).1 all'
  · by_cases here : c = c'
    · subst here; exact not_sentWrong junk'
    · exact (settled.send_others c d (.inr rfl) here).2 all'

/-- A piece of an early answer. It completes no response to a complete request, so the history of
these does not change. -/
theorem send_early (settled : Settled limits h h₀) {c : Conn} {d : Bytes}
    (known : none ∉ answersOn limits c (h ++ [.send c d]))
    (count : (requestsOn limits c h).length ≤ (answersOn limits c h).length)
    (none : streamIn (uploadsAt limits h (.send c d)) = []) :
    ∃ h₁, Settled limits (h ++ [.send c d]) h₁ := by
  have before : Option.none ∉ answersOn limits c h := by
    intro found
    obtain ⟨more, hmore, -⟩ :=
      responses_append (earlyTurns limits (received c h)) (sent c h) d
    refine known ?_
    unfold answersOn at found ⊢
    rw [show received c (h ++ [.send c d]) = received c h by simp [received_append, received],
      show sent c (h ++ [.send c d]) = sent c h ++ d by simp [sent_append, sent], hmore]
    exact List.mem_append_left _ found
  have wrong : ¬ SentWrong limits c (h ++ [.send c d]) := by
    rw [sentWrong_snoc]; exact not_or.2 ⟨settled.right c before, known⟩
  by_cases all : Option.none ∈ responsesOn limits c (h ++ [.send c d])
  · refine ⟨h₀, settled.wf, ?_, fun c' => by
      rw [settled.arrived]; simp [received_append, received],
      fun c' all' => ?_, fun c' all' => ?_⟩
    · rw [uploadsOf_snoc, streamIn_append, none, List.append_nil]; exact settled.stream
    · by_cases here : c = c'
      · subst here; exact absurd all all'
      · exact (settled.send_others c d (.inl rfl) here).1 all'
    · by_cases here : c = c'
      · subst here; exact wrong
      · exact (settled.send_others c d (.inl rfl) here).2 all'
  · refine ⟨h₀ ++ [.send c d], (settled.send all ?_).1⟩
    -- no response is completed
    obtain ⟨more, hmore⟩ := responsesOn_send limits c h d
    have all' : Option.none ∉ responsesOn limits c h := fun found =>
      all (by rw [hmore]; exact List.mem_append_left _ found)
    have hr := settled.arrived c
    have hs := (settled.same c all').1
    have le : (responsesOn limits c (h ++ [.send c d])).length ≤ (requestsOn limits c h).length := by
      rw [← requestsOn_send c c h d]; exact responses_length_le all
    rw [(answersOn_eq all').1] at count
    have nothing : more = [] := by
      rw [hmore, List.length_append] at le
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst nothing
    have same : responsesOn limits c (h₀ ++ [.send c d]) = responsesOn limits c h₀ := by
      rw [responsesOn_congr (h' := h ++ [.send c d])
        (by simp [received_append, received, hr]) (by simp [sent_append, sent, hs]), hmore,
        List.append_nil]
      exact (responsesOn_congr hr hs).symm
    rw [httpOf_snoc]
    simp only [eventsAt, same, newEvents, List.drop_length, List.mapIdx_nil, ite_self,
      List.append_nil]
    exact settled.wf

end Settled

/-! ## What has arrived -/

/-- The request that is arriving has the next number. So it is not in the history of the complete
ones. -/
theorem not_arrived (h : List NetEvent) (c : Conn) :
    ¬ Arrived (httpOf limits h) ⟨c, (requestsOn limits c h).length⟩ := by
  rw [arrived_iff (inOrder_httpOf limits h), (asked_httpOf limits c h).1]
  exact Nat.lt_irrefl _

/-- When more arrives of a request, what had arrived before is the beginning of it. -/
theorem arrivedIn_grows {h : List NetEvent} {c : Conn} {d : Bytes} {i : ReqId} {r : Request}
    (found : arrivingOn limits c (h ++ [.recv c d]) = some (i, r)) :
    ∀ before, arrivedIn (uploadsOf limits h) i = some before → before.Begins r := by
  intro before had
  unfold arrivingOn at found
  obtain ⟨r', now, same⟩ := Option.map_eq_some_iff.1 found
  cases same
  have bytes : received c (h ++ [.recv c d]) = received c h ++ d := by
    simp [received_append, received]
  obtain ⟨more, hmore, -⟩ := requestsOn_append limits c h [.recv c d]
  have le : (requestsOn limits c h).length ≤ (requestsOn limits c (h ++ [.recv c d])).length := by
    rw [hmore]; simp
  obtain ⟨here, later⟩ := arrivedIn_uploadsOf limits h c
  rcases Nat.lt_or_eq_of_le le with lt | same
  · rw [later _ lt] at had; cases had
  rw [← same, here] at had
  have joined := afterMessages_append (limits := limits) (received c h) d (by
    rw [← bytes]; exact same.symm)
  rw [bytes, joined] at now
  obtain ⟨_, now', begins⟩ := arriving_append had d (arriving_some now).1
  cases now.symm.trans now'
  exact begins

/-! ## What has been sent -/

/-- `Sent`, for the responses as `uploadsOf` reads them. -/
structure SentForUploads (limits : Limits) (rs buf ss : Bytes) (n : Nat) (told : Bool) : Prop where
  read : ∃ read : List Response, read.length = n ∧
    (∀ later x, responses (earlyTurns limits (rs ++ later)) (ss ++ x) =
      read.map some ++ responses (earlyTurns limits (buf ++ later)) (interim told ++ x)) ∧
    ∀ later x, seenAll (earlyTurns limits (rs ++ later)) (ss ++ x) =
      read.map .complete ++ seenAll (earlyTurns limits (buf ++ later)) (interim told ++ x)
  may : told = true → expectsContinue limits buf = true

theorem sentForUploads_nil : SentForUploads limits [] [] [] 0 false :=
  ⟨⟨[], rfl, fun _ _ => rfl, fun _ _ => rfl⟩, by simp⟩

/-- More bytes are received. -/
theorem SentForUploads.recv {rs buf ss : Bytes} {n : Nat} {told : Bool}
    (h : SentForUploads limits rs buf ss n told) (d : Bytes) :
    SentForUploads limits (rs ++ d) (buf ++ d) ss n told := by
  obtain ⟨⟨read, hn, h, parts⟩, may⟩ := h
  exact ⟨⟨read, hn, fun later x => by rw [List.append_assoc, List.append_assoc, h],
      fun later x => by rw [List.append_assoc, List.append_assoc, parts]⟩,
    fun t => expectsContinue_append d (may t)⟩

/-- A whole response is sent. -/
theorem SentForUploads.next {rs buf rest ss : Bytes} {n : Nat} {told : Bool} {r : Request} {v : Response}
    {bytes : Bytes} (h : SentForUploads limits rs buf ss n told)
    (hbuf : parseRequest limits buf = .done r rest)
    (hr : Renders (questionOf (.ok r)) v bytes) :
    SentForUploads limits rs rest (ss ++ bytes) (n + 1) false := by
  obtain ⟨⟨read, hn, h, parts⟩, may⟩ := h
  refine ⟨⟨read ++ [v], by simp [hn], fun later x => ?_, fun later x => ?_⟩, by simp⟩
  · rw [List.append_assoc, h, earlyTurns_done (parseRequest_stable.done later hbuf),
      expectsContinue_decided later (by rw [hbuf]; simp), responses,
      hr.answer may x]
    simp [interim]
  · rw [List.append_assoc, parts, earlyTurns_done (parseRequest_stable.done later hbuf),
      expectsContinue_decided later (by rw [hbuf]; simp), seenAll,
      hr.answer may x]
    simp [interim]

/-- `continueResponse` is sent. -/
theorem SentForUploads.tell {rs buf ss : Bytes} {n : Nat} (h : SentForUploads limits rs buf ss n false)
    (expects : expectsContinue limits buf = true) :
    SentForUploads limits rs buf (ss ++ continueResponse) n true := by
  obtain ⟨⟨read, hn, h, parts⟩, -⟩ := h
  exact ⟨⟨read, hn, fun later x => by rw [List.append_assoc, h]; rfl,
    fun later x => by rw [List.append_assoc, parts]; rfl⟩, fun _ => expects⟩

/-- `left` has left of the response `v`. -/
def Seen.LeftOf (left : Seen) (v : Response) : Prop :=
  left.head = v.head ∧ left.content <+: v.body ∧ (left.ended = true → left = .complete v)

/-- The piece `d` of an early answer `v`, of which `a` was sent and `b` is still to be sent. `r` is
what has arrived of the request, after `n` complete ones. The history may get the event that says
how much has left, and it gets it after the last piece. -/
theorem uploadsAt_send_early {h : List NetEvent} {c : Conn} {rs buf ss a d b : Bytes} {n : Nat}
    {told : Bool} {r : Request} {v : Response} (hrs : received c h = rs) (hs : sent c h = ss ++ a)
    (hsent : SentForUploads limits rs buf ss n told) (count : (requests limits rs).length = n)
    (found : arriving limits buf = some r)
    (hr : Renders (questionOf (.ok r)) v (a ++ d ++ b)) (hd : d ≠ [])
    (right : ¬ SentWrong limits c h) :
    ∃ left : Option Seen,
      uploadsAt limits h (.send c d) = left.toList.map (.early ⟨c, n⟩) ∧
      (∀ seen, left = some seen → seen.LeftOf v ∧ (b ≠ [] → seen.ended = false)) ∧
      (b = [] → left = some (.complete v)) ∧
      none ∉ answersOn limits c (h ++ [.send c d]) ∧ (answersOn limits c h).length = n := by
  subst hrs
  obtain ⟨⟨read, hn, answers, parts⟩, may⟩ := hsent
  have turnsAre := earlyTurns_more (arriving_some found).1
  rw [found] at turnsAre
  have answers (x : Bytes) := answers [] x
  have parts (x : Bytes) := parts [] x
  simp only [List.append_nil, turnsAre, responses, seenAll] at answers parts
  have hs' : sent c (h ++ [.send c d]) = ss ++ (a ++ d) := by simp [sent_append, sent, hs]
  have hr' : received c (h ++ [.send c d]) = received c h := by simp [received_append, received]
  -- before the piece
  have moreBefore := Renders.part (b := d ++ b) (by simpa using hr) (by simp [hd]) may
  have answersBefore : answersOn limits c h = read.map some := by
    unfold answersOn; rw [hs, answers, moreBefore, List.append_nil]
  obtain ⟨old, hold, seenBefore, notEnded⟩ : ∃ old : Option Seen,
      seenOf (questionOf (.ok r)) (afterContinue (expectsContinue limits buf) (interim told ++ a)) =
        old ∧ seenAnswersOn limits c h = read.map .complete ++ old.toList ∧
      ∀ seen, old = some seen → seen.ended = false :=
    ⟨_, rfl, by unfold seenAnswersOn; rw [hs, parts, moreBefore], fun seen h => seenOf_ended h⟩
  -- after it
  have readAll := hr.answer may []
  rw [List.append_nil] at readAll
  obtain ⟨new, seenAfter, answersAfter, begins, last⟩ : ∃ new : Option Seen,
      seenAnswersOn limits c (h ++ [.send c d]) = read.map .complete ++ new.toList ∧
      (∃ l, answersOn limits c (h ++ [.send c d]) = read.map some ++ l ∧ none ∉ l) ∧
      (∀ seen, new = some seen → seen.LeftOf v ∧ (b ≠ [] → seen.ended = false)) ∧
      (b = [] → new = some (.complete v)) := by
    unfold seenAnswersOn answersOn
    rw [hr', hs', parts, answers]
    by_cases hb : b = []
    · subst hb
      rw [List.append_nil] at readAll
      rw [readAll]
      refine ⟨some (.complete v), by simp, ⟨[some v], by simp, by simp⟩, ?_,
        fun _ => rfl⟩
      rintro seen ⟨⟩
      exact ⟨⟨rfl, List.prefix_refl _, fun _ => rfl⟩, fun more => absurd rfl more⟩
    · have more := hr.part hb may
      rw [more]
      refine ⟨_, rfl, ⟨[], rfl, by simp⟩, fun seen found => ?_, fun last => absurd last hb⟩
      obtain ⟨sameHead, begins⟩ := seenOf_done_answer (more := b) (rest := []) found
        (by rw [List.append_assoc]; exact readAll)
      have ended := seenOf_ended found
      exact ⟨⟨sameHead.symm, begins, fun h => by rw [ended] at h; cases h⟩, fun _ => ended⟩
  obtain ⟨l, answersAfter, noJunk⟩ := answersAfter
  have known : none ∉ answersOn limits c (h ++ [.send c d]) := by
    rw [answersAfter]; simp [noJunk]
  -- the event
  have event : uploadsAt limits h (.send c d) =
      (if new = old then none else new).toList.map (.early ⟨c, n⟩) := by
    have noEvent : (newEvents (outEvent c) (answersOn limits c h)
        (answersOn limits c (h ++ [.send c d]))).filter Event.isJunk = [] := by
      rw [answersBefore, answersAfter, newEvents, List.drop_left]
      refine List.filter_eq_nil_iff.2 fun event mem => ?_
      obtain ⟨k, lt, rfl⟩ := List.mem_mapIdx.1 mem
      cases hk : l[k] with
      | none => exact absurd (hk ▸ List.getElem_mem lt) noJunk
      | some v => simp [outEvent, Event.isJunk]
    have noParts : newParts c (read.map .complete ++ old.toList) (read.map .complete) = [] := by
      have := newPartsFrom_same c 0 (read.map .complete) old.toList []
      rw [List.append_nil] at this
      rw [newParts_eq, this]
      cases old <;> rfl
    have len : (requestsOn limits c h).length = (read.map Seen.complete).length := by
      rw [List.length_map, hn]; exact count
    simp only [uploadsAt]
    rw [ite_eq_right right, noEvent, seenBefore, seenAfter, newAnswers, len, List.take_left,
      noParts, List.getElem?_append_right (Nat.le_refl _),
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.length_map, hn]
    cases new with
    | none => cases old <;> simp
    | some seen =>
      cases old with
      | none => simp
      | some before => by_cases same : before = seen <;> simp [same, Ne.symm]
  refine ⟨if new = old then none else new, event, fun seen isLeft => ?_, fun hb => ?_, known,
    by rw [answersBefore, List.length_map, hn]⟩
  · split at isLeft
    · cases isLeft
    · exact begins seen isLeft
  · rw [last hb, ite_eq_right]
    intro same
    have := notEnded _ same.symm
    cases this

end Wandler
