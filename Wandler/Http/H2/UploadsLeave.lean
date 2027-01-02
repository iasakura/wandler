/-
What leaves of a server of HTTP/2 that answers requests before they are complete.

* `Uploading.Knows.step`: after any network event that is no mistake of the server, the state of the
  connection knows what the event shows (`Uploading.Knows`).
* `Uploading.Knows.leaves`: the parts of a write are the next ones of a response. They are events of
  the history of complete requests (`MayLeave`), or each says how much has left of an early answer.
-/
module

public import Wandler.Http.H2.UploadsKnown

@[expose] public section

namespace Wandler.H2

variable {Table : Type} {limits : Limits} {hpack : Compression}

/-! ## The parts of one response -/

/-- The events of parts of another stream show nothing of this one. -/
theorem parts_elsewhere {connection : Conn} {stream other : Nat} {parts : List (Nat × Part)}
    (all : ∀ part ∈ parts, part.1 = stream) (ne : other ≠ stream) :
    headOf (parts.map (partEvent connection)) ⟨connection, other⟩ = none ∧
      shownOf (parts.map (partEvent connection)) ⟨connection, other⟩ = [] := by
  induction parts with
  | nil => exact ⟨rfl, rfl⟩
  | cons part parts ih =>
    obtain ⟨its, part⟩ := part
    obtain rfl : its = stream := all _ List.mem_cons_self
    obtain ⟨head, shown⟩ := ih fun part mem => all part (List.mem_cons_of_mem _ mem)
    rw [List.map_cons, ← List.singleton_append, headOf_append, shownOf_append, head, shown]
    cases part <;> simp [partEvent, headOf, shownOf, Ne.symm ne]

/-- `TracksParts.sends`, for one stream. -/
theorem Shows.sends {connection : Conn} {state : State hpack.Table} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)} {events : List StreamEvent}
    {stream : Nat} (old : Shows events ⟨connection, stream⟩ (state.server.responses stream))
    (sends : Sends hpack state piece server parts) :
    Shows (events ++ parts.map (partEvent connection)) ⟨connection, stream⟩
      (server.responses stream) := by
  have silent : Shows (events ++ [].map (partEvent connection)) ⟨connection, stream⟩
      (state.server.responses stream) := by rwa [List.map_nil, List.append_nil]
  have others : ∀ {its : Nat} {parts : List (Nat × Part)} {after : ResponseState},
      (∀ part ∈ parts, part.1 = its) → stream ≠ its →
      Shows (events ++ parts.map (partEvent connection)) ⟨connection, stream⟩
        (if stream = its then after else state.server.responses stream) := by
    intro its parts after all ne
    obtain ⟨head, shown⟩ := parts_elsewhere (connection := connection) all ne
    rw [ite_eq_right ne]
    unfold Shows at old ⊢
    rw [headOf_append, shownOf_append, head, shown, Option.or_none, List.append_nil]
    exact old
  have ofData : ∀ {its : Nat} {data : Bytes}, ∀ part ∈ dataPart its data, part.1 = its :=
    fun {its data} part mem => by
      unfold dataPart at mem
      split at mem
      · cases mem
      · cases List.mem_singleton.1 mem; rfl
  cases sends with
  | @responseHead its method block fields encoder content response _ _ isNone _ _ isResponse =>
    by_cases is : stream = its
    · subst is
      rw [isNone] at old
      refine (show Shows _ _ (if stream = stream then _ else _) from ?_)
      rw [ite_eq_left rfl]
      refine ⟨by rw [shownOf_append, old.2]; simp [partEvent, shownOf], response.head, ?_,
        fun method' content' response' isResponse' => isResponse'.same_head isResponse⟩
      rw [headOf_append, old.1]; simp [partEvent, headOf, Response.head]
    · exact others (fun part mem => by cases List.mem_singleton.1 mem; rfl) is
  | @responseWithoutContent its =>
    by_cases is : stream = its
    · subst is
      refine (show Shows _ _ (if stream = stream then _ else _) from ?_)
      rw [ite_eq_left rfl]; trivial
    · refine others (fun part mem => ?_) is
      rcases List.mem_cons.1 mem with same | mem
      · cases same; rfl
      · cases List.mem_singleton.1 mem; rfl
  | @content its method data padding fields content more response _ _ isOpen =>
    by_cases is : stream = its
    · subst is
      rw [isOpen] at old
      obtain ⟨shown, head, isHead, unique⟩ := old
      refine (show Shows _ _ (if stream = stream then _ else _) from ?_)
      rw [ite_eq_left rfl]
      refine ⟨?_, head, by rw [headOf_append, isHead]; rfl, unique⟩
      rw [shownOf_append, shown]
      unfold dataPart
      split
      · next nothing => simp [shownOf, nothing]
      · simp [partEvent, shownOf]
    · exact others ofData is
  | @lastContent its =>
    by_cases is : stream = its
    · subst is
      refine (show Shows _ _ (if stream = stream then _ else _) from ?_)
      rw [ite_eq_left rfl]; trivial
    · refine others (fun part mem => ?_) is
      rcases List.mem_append.1 mem with mem | mem
      · exact ofData part mem
      · cases List.mem_singleton.1 mem; rfl
  | _ => exact silent

/-- A piece changes only the response that it shows. -/
theorem Sends.responses_other {state : State hpack.Table} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (sends : Sends hpack state piece server parts) {stream : Nat}
    (other : piece.responds ≠ some stream) :
    server.responses stream = state.server.responses stream := by
  cases sends with
  | responseHead => exact ite_eq_right fun is => other (congrArg some is.symm)
  | responseWithoutContent => exact ite_eq_right fun is => other (congrArg some is.symm)
  | content => exact ite_eq_right fun is => other (congrArg some is.symm)
  | lastContent => exact ite_eq_right fun is => other (congrArg some is.symm)
  | _ => rfl

/-- What has left of an early answer, after a piece. -/
theorem LeftAs.sends {connection : Conn} {state : State hpack.Table} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)} {client : ClientSide Table}
    {early : Nat → Option Seen} {stream : Nat}
    (old : LeftAs (early stream) (state.server.responses stream))
    (hidden : client.isArriving stream = true ∨ early stream ≠ none)
    (sends : Sends hpack state piece server parts) (responds : piece.responds = some stream) :
    LeftAs ((partEvents connection client early parts).1 stream) (server.responses stream) := by
  have goes : (client.isArriving stream || (early stream).isSome) = true := by
    rcases hidden with arriving | isEarly
    · rw [arriving]; rfl
    · rw [Option.isSome_iff_ne_none.2 isEarly, Bool.or_true]
  cases sends with
  | @responseHead _ method block fields encoder content response _ _ isNone _ _ isResponse =>
    cases responds
    refine (show LeftAs _ (if stream = stream then _ else _) from ?_)
    rw [ite_eq_left rfl, partEvents_early _ _ _ goes]
    refine ⟨response.head, ?_, fun _ _ _ isResponse' => isResponse'.same_head isResponse⟩
    exact ite_eq_left rfl
  | responseWithoutContent =>
    cases responds
    refine (show LeftAs _ (if stream = stream then _ else _) from ?_)
    rw [ite_eq_left rfl]; trivial
  | @content _ method data padding fields content more response _ _ isOpen =>
    cases responds
    rw [isOpen] at old
    obtain ⟨head, isLeft, unique⟩ := old
    refine (show LeftAs _ (if stream = stream then _ else _) from ?_)
    rw [ite_eq_left rfl]
    refine ⟨head, ?_, unique⟩
    unfold dataPart
    split
    · next nothing => rw [nothing, List.append_nil]; exact isLeft
    · rw [partEvents_early _ _ _ goes]
      refine (show (if stream = stream then _ else _) = _ from ?_)
      rw [ite_eq_left rfl, isLeft]
      rfl
  | lastContent =>
    cases responds
    refine (show LeftAs _ (if stream = stream then _ else _) from ?_)
    rw [ite_eq_left rfl]; trivial
  | interim => cases responds; exact old
  | _ => cases responds

/-- Parts that leave are no requests that arrive. -/
theorem arrivedIn_partEvents (connection : Conn) (client : ClientSide Table)
    (parts : List (Nat × Part)) (i : ReqId) :
    ∀ early, arrivedIn (partEvents connection client early parts).2 i = none := by
  induction parts with
  | nil => exact fun _ => rfl
  | cons part parts ih =>
    intro early
    obtain ⟨stream, part⟩ := part
    by_cases goes : (client.isArriving stream || (early stream).isSome) = true
    · rw [partEvents_early _ _ _ goes, arrivedIn_append, ih]
      cases seenWith (early stream) part <;> rfl
    · rw [partEvents_whole _ _ _ goes, ← List.singleton_append, arrivedIn_append, ih]
      rfl

theorem ClientSide.answering_started {client : ClientSide Table} {streams : List Nat} {stream : Nat}
    {fields : List Field} {content : Bytes}
    (isStarted : (client.answering limits streams).requests stream =
      some (.started fields content)) :
    client.requests stream = some (.started fields content) := by
  unfold ClientSide.answering ClientSide.completed at isStarted
  dsimp only at isStarted
  split at isStarted
  · split at isStarted
    · next isRequest =>
      split at isStarted
      · cases isStarted
      · rw [isRequest]; exact isStarted
    · exact isStarted
  · exact isStarted

theorem ClientSide.answering_none {client : ClientSide Table} {streams : List Nat} {stream : Nat}
    (isNone : (client.answering limits streams).requests stream = none) :
    client.requests stream = none := by
  unfold ClientSide.answering ClientSide.completed at isNone
  dsimp only at isNone
  split at isNone
  · split at isNone
    · split at isNone <;> cases isNone
    · exact isNone
  · exact isNone

/-! ## What the state knows after the server has sent -/

/-- After a piece that the server may send, if the requests that are arriving are taken for
complete. -/
theorem Uploading.Knows.sends {connection : Conn} {uploading : Uploading hpack.Table}
    {uploads : List UploadEvent} (old : uploading.Knows limits connection uploads) {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (sends : Sends hpack (uploading.answerable limits).state piece server parts) :
    Uploading.Knows limits connection
      { reading := { uploading.reading with
          state :=
            { client := uploading.reading.state.client.answering limits (parts.map (·.1))
              server } }
        early := (partEvents connection uploading.reading.state.client uploading.early parts).1 }
      (uploads ++
        (partEvents connection uploading.reading.state.client uploading.early parts).2) := by
  obtain ⟨tracks, -⟩ := old.tracks.sends sends
  have arrivals : ∀ stream, arrivedIn (uploads ++
      (partEvents connection uploading.reading.state.client uploading.early parts).2)
      ⟨connection, stream⟩ = arrivedIn uploads ⟨connection, stream⟩ := fun stream => by
    rw [arrivedIn_append, arrivedIn_partEvents, Option.none_or]
  have begun : uploading.Begun := fun stream some => (old.tracks.begun stream some).2
  refine ⟨by rw [streamIn_append, wholeOf_append]; exact tracks,
    fun stream fields content isStarted => ?_, fun stream isNone => ?_, fun stream notEarly => ?_,
    fun stream isEarly => ?_⟩
  · rw [arrivals]; exact old.arriving _ _ _ (ClientSide.answering_started isStarted)
  · rw [arrivals]; exact old.fresh _ (ClientSide.answering_none isNone)
  all_goals dsimp only at *
  · by_cases one : parts = []
    · subst one
      have shows := Shows.sends (state := (uploading.answerable limits).state) (old.parts stream notEarly) sends
      rw [List.map_nil, List.append_nil] at shows
      rw [show uploads ++ (partEvents connection uploading.reading.state.client uploading.early
        []).2 = uploads from List.append_nil _]
      exact shows
    · obtain ⟨its, method, responds, answers, all, start⟩ := sends.parts_of one
      by_cases isHidden : uploading.reading.state.client.isArriving its = true ∨
          uploading.early its ≠ none
      · obtain ⟨quiet, others, stays⟩ := partEvents_hidden connection
          uploading.reading.state.client parts uploading.early all isHidden
          (start.imp (fun some => isHidden.resolve_left fun arriving => by
            rw [begun.not_arriving some] at arriving; cases arriving) id)
        have ne : stream ≠ its := fun is => stays (is ▸ notEarly)
        rw [others stream ne] at notEarly
        have shows := Shows.sends (state := (uploading.answerable limits).state) (old.parts stream notEarly) sends
        obtain ⟨head, shown⟩ := parts_elsewhere (connection := connection) all ne
        rw [streamIn_append, quiet, List.append_nil]
        unfold Shows at shows ⊢
        rw [headOf_append, shownOf_append, head, shown, Option.or_none, List.append_nil] at shows
        exact shows
      · have notArriving : uploading.reading.state.client.isArriving its = false := by
          cases arriving : uploading.reading.state.client.isArriving its with
          | false => rfl
          | true => exact absurd (.inl arriving) isHidden
        have itsEarly : uploading.early its = none := by
          cases isEarly : uploading.early its with
          | none => rfl
          | some left => exact absurd (.inr (by rw [isEarly]; exact nofun)) isHidden
        rw [partEvents_shown connection uploading.reading.state.client uploading.early parts all
          notArriving itsEarly] at notEarly ⊢
        have shows := Shows.sends (state := (uploading.answerable limits).state) (old.parts stream notEarly) sends
        rw [streamIn_append, streamIn_stream]
        simpa [sentParts] using shows
  · by_cases responds : piece.responds = some stream
    · by_cases isHidden : uploading.reading.state.client.isArriving stream = true ∨
          uploading.early stream ≠ none
      · refine LeftAs.sends (state := (uploading.answerable limits).state)
          (client := uploading.reading.state.client) ?_ isHidden sends responds
        by_cases wasEarly : uploading.early stream = none
        · have arriving := isHidden.resolve_right fun h => h wasEarly
          have isNone : uploading.reading.state.server.responses stream = .none :=
            Classical.byContradiction fun some => by
              rw [begun.not_arriving some] at arriving; cases arriving
          rw [wasEarly]
          refine (show LeftAs none (uploading.reading.state.server.responses stream) from ?_)
          rw [isNone]
          exact rfl
        · exact old.early stream wasEarly
      · refine absurd ?_ isEarly
        have itsEarly : uploading.early stream = none :=
          Classical.byContradiction fun h => isHidden (.inr h)
        have notArriving : uploading.reading.state.client.isArriving stream = false := by
          cases arriving : uploading.reading.state.client.isArriving stream with
          | false => rfl
          | true => exact absurd (.inl arriving) isHidden
        have all : ∀ part ∈ parts, part.1 = stream := by
          by_cases one : parts = []
          · rw [one]; exact nofun
          · obtain ⟨its, _, isIts, _, all, -⟩ := sends.parts_of one
            cases isIts.symm.trans responds
            exact all
        rw [partEvents_shown connection uploading.reading.state.client uploading.early parts all
          notArriving itsEarly]
        exact itsEarly
    · rw [sends.responses_other responds]
      have same : (partEvents connection uploading.reading.state.client uploading.early parts).1
          stream = uploading.early stream := by
        by_cases one : parts = []
        · rw [one]; rfl
        · obtain ⟨its, _, isIts, _, all, start⟩ := sends.parts_of one
          have ne : stream ≠ its := fun is => responds (is ▸ isIts)
          by_cases isHidden : uploading.reading.state.client.isArriving its = true ∨
              uploading.early its ≠ none
          · exact (partEvents_hidden connection uploading.reading.state.client parts
              uploading.early all isHidden
              (start.imp (fun some => isHidden.resolve_left fun arriving => by
                rw [begun.not_arriving some] at arriving; cases arriving) id)).2.1 stream ne
          · rw [partEvents_shown connection uploading.reading.state.client uploading.early parts all
              (by
                cases arriving : uploading.reading.state.client.isArriving its with
                | false => rfl
                | true => exact absurd (.inl arriving) isHidden)
              (Classical.byContradiction fun h => isHidden (.inr h))]
      rw [same] at isEarly ⊢
      exact old.early stream isEarly

/-- After a frame that the server may send. -/
theorem Uploading.Knows.sendRaw {connection : Conn} {uploading : Uploading hpack.Table}
    {uploads : List UploadEvent} (old : uploading.Knows limits connection uploads) {raw : RawFrame}
    {octets : Bytes}
    (clean : (uploading.sendRaw limits hpack connection raw octets).1.reading.junk = false) :
    (uploading.sendRaw limits hpack connection raw octets).1.Knows limits connection
      (uploads ++ (uploading.sendRaw limits hpack connection raw octets).2) := by
  have quiet : ∀ (sending : Option Unfinished) (junk : Bool),
      Uploading.Knows limits connection
        { reading := { uploading.reading with
            state := { uploading.reading.state with
              client := uploading.reading.state.client.answering limits [] }
            sending, junk }
          early := uploading.early } (uploads ++ []) := fun sending junk => by
    rw [List.append_nil]
    exact ⟨⟨old.tracks.begun, old.tracks.hides⟩, old.arriving, old.fresh, old.parts, old.early⟩
  unfold Uploading.sendRaw at clean ⊢
  dsimp only at clean ⊢
  generalize result : H2.sendRaw hpack
    { uploading.reading with
      state := { uploading.reading.state with
        client := uploading.reading.state.client.completed limits } } raw octets = step
    at clean ⊢
  unfold H2.sendRaw at result
  split at result
  · subst result; cases clean
  · split at result
    · split at result
      · subst result; cases clean
      · subst result
        dsimp only at clean ⊢
        rw [clean]
        exact quiet _ false
      · split at result
        · subst result; cases clean
        · next isSend =>
          subst result
          dsimp only at clean ⊢
          rw [clean]
          have next := old.sends (sends_of_send isSend)
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          exact ⟨⟨next.tracks.begun, next.tracks.hides⟩, next.arriving, next.fresh, next.parts,
            next.early⟩
    · subst result; cases clean

theorem Uploading.Knows.sendFrames {connection : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ {uploading : Uploading hpack.Table} {uploads : List UploadEvent},
      uploading.Knows limits connection uploads →
      (uploading.sendFrames limits hpack connection frames).1.reading.junk = false →
      (uploading.sendFrames limits hpack connection frames).1.Knows limits connection
        (uploads ++ (uploading.sendFrames limits hpack connection frames).2) := by
  induction frames with
  | nil => exact fun old _ => (List.append_nil _).symm ▸ old
  | cons frame frames ih =>
    intro uploading uploads old clean
    obtain ⟨raw, octets⟩ := frame
    unfold Uploading.sendFrames at clean ⊢
    split at clean
    · next junk => rw [junk] at clean; cases clean
    · next notJunk =>
      rw [ite_eq_right notJunk]
      dsimp only at clean ⊢
      have now : (uploading.sendRaw limits hpack connection raw octets).1.reading.junk = false := by
        cases isJunk : (uploading.sendRaw limits hpack connection raw octets).1.reading.junk with
        | false => rfl
        | true => rw [Uploading.sendFrames_junk isJunk, isJunk] at clean; cases clean
      rw [← List.append_assoc]
      exact ih (old.sendRaw now) clean

/-- After any network event that is no mistake of the server, the state knows what it shows. -/
theorem Uploading.Knows.step {connection : Conn} {uploading : Uploading hpack.Table}
    {uploads : List UploadEvent} (old : uploading.Knows limits connection uploads) (e : NetEvent)
    (clean : (uploading.step limits hpack connection e).1.reading.junk = false) :
    (uploading.step limits hpack connection e).1.Knows limits connection
      (uploads ++ (uploading.step limits hpack connection e).2) := by
  cases e with
  | recv c octets => exact (old.receive c octets).1
  | accept c => exact (List.append_nil _).symm ▸ old
  | close c => exact (List.append_nil _).symm ▸ old
  | send c octets =>
    unfold Uploading.step at clean ⊢
    dsimp only at clean ⊢
    split at clean
    · next junk => rw [junk] at clean; cases clean
    · next notJunk =>
      rw [ite_eq_right notJunk]
      exact Uploading.Knows.sendFrames _ ⟨⟨old.tracks.begun, old.tracks.hides⟩, old.arriving,
        old.fresh, old.parts, old.early⟩ clean

/-- Events of other connections change nothing of what the state knows. -/
theorem Uploading.Knows.elsewhere {connection : Conn} {uploading : Uploading Table}
    {uploads more : List UploadEvent} (old : uploading.Knows limits connection uploads)
    (arrivals : ∀ stream, arrivedIn more ⟨connection, stream⟩ = none)
    (arrived : ∀ stream, ¬ Arrived (wholeOf (streamIn more)) ⟨connection, stream⟩)
    (responded : ∀ stream, ¬ Responded (wholeOf (streamIn more)) ⟨connection, stream⟩)
    (parts : ∀ stream, headOf (streamIn more) ⟨connection, stream⟩ = none ∧
      shownOf (streamIn more) ⟨connection, stream⟩ = []) :
    uploading.Knows limits connection (uploads ++ more) := by
  have same : ∀ stream, arrivedIn (uploads ++ more) ⟨connection, stream⟩ =
      arrivedIn uploads ⟨connection, stream⟩ := fun stream => by
    rw [arrivedIn_append, arrivals, Option.none_or]
  refine ⟨⟨old.tracks.begun, ?_⟩, fun stream fields content h => ?_, fun stream h => ?_,
    fun stream h => ?_, old.early⟩
  · obtain ⟨full, tracks, hides⟩ := old.tracks.hides
    rw [streamIn_append, wholeOf_append]
    refine ⟨full, tracks, fun stream h => ?_, fun stream h => ?_, hides.isFull, fun stream h => ?_⟩
    · rw [arrived_append, hides.arrived stream h]
      exact ⟨.inl, fun h => h.resolve_right (arrived stream)⟩
    · rw [responded_append, hides.responded stream h]
      exact ⟨.inl, fun h => h.resolve_right (responded stream)⟩
    · rw [arrived_append, responded_append]
      exact ⟨fun some => some.elim (hides.absent stream h).1 (arrived stream),
        fun some => some.elim (hides.absent stream h).2 (responded stream)⟩
  · rw [same]; exact old.arriving _ _ _ h
  · rw [same]; exact old.fresh _ h
  · have shows := old.parts stream h
    rw [streamIn_append]
    unfold Shows at shows ⊢
    rw [headOf_append, shownOf_append, (parts stream).1, (parts stream).2, Option.or_none,
      List.append_nil]
    exact shows

/-! ## A response that leaves -/

/-- The parts of an early answer `response` may leave next, and each event says how much has left. If
one says that it is complete, it is the last. -/
def MayLeaveEarly (response : Response) : List Seen → Prop
  | [] => True
  | left :: lefts => left.LeftOf response ∧ (left.ended = true → lefts = []) ∧
      MayLeaveEarly response lefts

theorem mayLeaveEarly_append {response : Response} {first second : List Seen}
    (leave : MayLeaveEarly response (first ++ second)) :
    MayLeaveEarly response first ∧ MayLeaveEarly response second ∧
      ∀ left ∈ first, left.ended = true → second = [] := by
  induction first with
  | nil => exact ⟨trivial, leave, nofun⟩
  | cons left first ih =>
    obtain ⟨isLeft, last, rest⟩ := leave
    obtain ⟨all, more, final⟩ := ih rest
    refine ⟨⟨isLeft, fun ended => (List.append_eq_nil_iff.1 (last ended)).1, all⟩, more,
      fun other mem ended => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact (List.append_eq_nil_iff.1 (last ended)).2
    · exact final other mem ended

/-- What has left of an early answer, as events of a history of complete requests. -/
def asParts (i : ReqId) : Option Seen → List StreamEvent
  | none => []
  | some left => [.head i left.head, .data i left.content]

theorem LeftAs.shows {left : Option Seen} {state : ResponseState} (h : LeftAs left state)
    (i : ReqId) : Shows (asParts i left) i state := by
  cases state with
  | none =>
    obtain rfl : left = none := h
    exact ⟨rfl, rfl⟩
  | started fields content =>
    obtain ⟨head, rfl, unique⟩ := h
    exact ⟨by simp [asParts, shownOf], head, by simp [asParts, headOf], unique⟩
  | ended => trivial

/-- The parts of an early answer may leave, if they may leave of a response to a complete request. -/
theorem mayLeaveEarly_of {connection : Conn} {client : ClientSide Table} {stream : Nat}
    {response : Response} (parts : List (Nat × Part)) :
    ∀ {early : Nat → Option Seen}, (∀ part ∈ parts, part.1 = stream) →
      client.isArriving stream = true ∨ early stream ≠ none →
      (∀ left, early stream = some left → left.ended = false) →
      MayLeave (asParts ⟨connection, stream⟩ (early stream)) ⟨connection, stream⟩ response
        (parts.map (partEvent connection)) →
      ∃ lefts, (partEvents connection client early parts).2 =
          lefts.map (.early ⟨connection, stream⟩) ∧ MayLeaveEarly response lefts ∧
        ((∃ left ∈ lefts, left.ended = true) ↔ (stream, .ended response) ∈ parts) := by
  induction parts with
  | nil => exact fun _ _ _ _ => ⟨[], rfl, trivial, by simp⟩
  | cons part parts ih =>
    intro early all hidden going leave
    obtain ⟨its, part⟩ := part
    obtain rfl : its = stream := all _ List.mem_cons_self
    have goes : (client.isArriving its || (early its).isSome) = true := by
      rcases hidden with arriving | isEarly
      · rw [arriving]; rfl
      · rw [Option.isSome_iff_ne_none.2 isEarly, Bool.or_true]
    rw [partEvents_early _ _ _ goes]
    rw [List.map_cons] at leave
    have rest := fun part mem => all part (List.mem_cons_of_mem _ mem)
    -- A part after which the answer goes on.
    have goesOn : ∀ left : Seen, seenWith (early its) part = some left → left.ended = false →
        left.LeftOf response → (∀ v, part ≠ .ended v) →
        MayLeave (asParts ⟨connection, its⟩ (some left)) ⟨connection, its⟩ response
          (parts.map (partEvent connection)) →
        ∃ lefts, (seenWith (early its) part).toList.map (.early ⟨connection, its⟩) ++
            (partEvents connection client (fun other =>
              if other = its then seenWith (early its) part else early other) parts).2 =
              lefts.map (.early ⟨connection, its⟩) ∧ MayLeaveEarly response lefts ∧
            ((∃ left ∈ lefts, left.ended = true) ↔
              (its, .ended response) ∈ (its, part) :: parts) := by
      intro left isLeft going isLeftOf notEnded more
      obtain ⟨lefts, events, may, last⟩ := ih (early := fun other =>
          if other = its then seenWith (early its) part else early other) rest
        (.inr (by rw [ite_eq_left rfl, isLeft]; exact nofun))
        (fun other h => by rw [ite_eq_left rfl, isLeft] at h; cases h; exact going)
        (by rw [ite_eq_left rfl, isLeft]; exact more)
      refine ⟨left :: lefts, by rw [events, isLeft]; rfl,
        ⟨isLeftOf, fun h => (by rw [going] at h; cases h), may⟩, ?_⟩
      rw [List.mem_cons, ← last]
      constructor
      · rintro ⟨other, mem, ended⟩
        rcases List.mem_cons.1 mem with rfl | mem
        · rw [going] at ended; cases ended
        · exact .inr ⟨other, mem, ended⟩
      · rintro (same | ⟨other, mem, ended⟩)
        · cases same; exact absurd rfl (notEnded response)
        · exact ⟨other, List.mem_cons_of_mem _ mem, ended⟩
    cases part with
    | head status fields =>
      obtain ⟨next, more⟩ := leave
      generalize isPart : partEvent connection (its, .head status fields) = event at next more
      cases next with
      | data content => cases isPart
      | head isNone =>
        cases isPart
        have wasNone : early its = none := by
          cases isEarly : early its with
          | none => rfl
          | some left => rw [isEarly] at isNone; simp [asParts, headOf] at isNone
        refine goesOn _ rfl rfl ⟨rfl, List.nil_prefix, nofun⟩ nofun (more.congr ?_)
        rw [wasNone]
        constructor <;> simp [asParts, headOf, shownOf, Response.head]
    | data content =>
      obtain ⟨next, more⟩ := leave
      generalize isPart : partEvent connection (its, .data content) = event at next more
      cases next with
      | head isNone => cases isPart
      | data _ notNil isHead begins =>
        cases isPart
        cases isEarly : early its with
        | none => rw [isEarly] at isHead; cases isHead
        | some left =>
          have going := going left isEarly
          rw [isEarly] at isHead begins more
          have isHead : left.head = response.head := by simpa [asParts, headOf] using isHead
          have begins : left.content ++ content <+: response.body := by
            simpa [asParts, shownOf] using begins
          rw [← isEarly]
          refine goesOn { left with content := left.content ++ content } (by rw [isEarly]; rfl) going
            ⟨isHead, begins, fun h => ?_⟩ nofun (more.congr ?_)
          · rw [show ({ left with content := left.content ++ content } : Seen).ended = left.ended
              from rfl, going] at h
            cases h
          · constructor <;> simp [asParts, headOf, shownOf]
    | ended v =>
      obtain ⟨same, -, none⟩ := leave
      cases same
      obtain rfl : parts = [] := List.map_eq_nil_iff.1 none
      exact ⟨[.complete response], rfl, ⟨⟨rfl, List.prefix_rfl, fun _ => rfl⟩, fun _ => rfl, trivial⟩,
        by simp [Seen.complete]⟩

/-- The stream has an early answer, or it has one if the server answers now. -/
def Uploading.AnswersEarly (uploading : Uploading Table) (stream : Nat) : Prop :=
  uploading.reading.state.client.isArriving stream = true ∨ uploading.early stream ≠ none

/-- A write shows the parts `parts`, which are the next ones of the response `response` on the
stream `stream`. If the request was complete when the response began, they are events of the history
of complete requests, and they may leave next. Otherwise each event says how much has left of the
early answer. -/
theorem Uploading.Knows.leaves {connection : Conn} {uploading : Uploading Table}
    {uploads : List UploadEvent} (knows : uploading.Knows limits connection uploads) {stream : Nat}
    {response : Response} {parts : List (Nat × Part)} (all : ∀ part ∈ parts, part.1 = stream)
    (notEnded : uploading.reading.state.server.responses stream ≠ .ended)
    (leave : MayLeaveAfter connection stream (uploading.reading.state.server.responses stream)
      response parts) :
    (¬ uploading.AnswersEarly stream →
      (partEvents connection uploading.reading.state.client uploading.early parts).2 =
          (parts.map (partEvent connection)).map .stream ∧
        MayLeave (streamIn uploads) ⟨connection, stream⟩ response
          (parts.map (partEvent connection))) ∧
      (uploading.AnswersEarly stream → ∃ lefts,
        (partEvents connection uploading.reading.state.client uploading.early parts).2 =
            lefts.map (.early ⟨connection, stream⟩) ∧ MayLeaveEarly response lefts ∧
          ((∃ left ∈ lefts, left.ended = true) ↔ (stream, .ended response) ∈ parts)) := by
  constructor
  · intro whole
    have notEarly : uploading.early stream = none :=
      Classical.byContradiction fun h => whole (.inr h)
    have notArriving : uploading.reading.state.client.isArriving stream = false := by
      cases arriving : uploading.reading.state.client.isArriving stream with
      | false => rfl
      | true => exact absurd (.inl arriving) whole
    rw [partEvents_shown connection uploading.reading.state.client uploading.early parts all
      notArriving notEarly]
    exact ⟨by simp [sentParts], leave _ (knows.parts stream notEarly)⟩
  · intro isEarly
    have known : LeftAs (uploading.early stream)
        (uploading.reading.state.server.responses stream) := by
      by_cases wasEarly : uploading.early stream = none
      · have arriving := isEarly.resolve_right fun h => h wasEarly
        have isNone : uploading.reading.state.server.responses stream = .none :=
          Classical.byContradiction fun some => by
            obtain ⟨-, request, isRequest, arrived⟩ := knows.tracks.begun stream some
            unfold ClientSide.isArriving at arriving
            rw [isRequest] at arriving
            cases request with
            | started => exact arrived
            | _ => cases arriving
        rw [wasEarly, isNone]
        rfl
      · exact knows.early stream wasEarly
    refine mayLeaveEarly_of parts all isEarly (fun left isLeft => ?_) (leave _ (known.shows _))
    rw [isLeft] at known
    generalize uploading.reading.state.server.responses stream = state at known notEnded
    cases state with
    | none => cases known
    | started fields content => obtain ⟨head, same, -⟩ := known; cases same; rfl
    | ended => exact absurd rfl notEnded

end Wandler.H2
