/-
The first octets of a connection whose client chooses the version, for a server whose handlers read
bodies while they arrive.

The server reads, and sends nothing, until the octets say the version (`versionOf`). Until then the
history has nothing of the connection (`uploadsAllOf_filter_undecided`). Whatever octets arrive then,
  what they
add may arrive (`mayArriveAll_undecided`).

* They say HTTP/1.1: they add what `uploadsOf` has of them.
* They say HTTP/2: they add what the octets after the preface bring (`uploading_start`). The server has
  read nothing of them.
-/
module

public import Wandler.Http.VersionsUploadsHttp1
public import Wandler.Http.VersionsStepsH2
public import Wandler.Http.H2.UploadsHeard

@[expose] public section

namespace Wandler

variable {limits : Limits} {hpack : H2.Compression}

/-- If the octets that `c` has received do not say the version, the history has nothing of `c`. -/
theorem uploadsAllOf_filter_undecided (unique : hpack.Unique) {h own : List NetEvent} {c : Conn}
    (isOwn : octetsOn c h = own)
    (wf : Wf (wholeOf (streamIn (uploadsAllOf limits hpack h))))
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own)
    (undecided : versionOf (received c own) = .undecided) :
    (uploadsAllOf limits hpack h).filter (fun e => e.conn = c) = [] := by
  subst isOwn
  rw [uploadsAllOf_filter unique h wf c (by rw [undecided]; exact nofun),
    run_undecided unique _ single silent undecided]

/-- On a connection of HTTP/1.1 on which the server has sent nothing, all that the client has sent could
arrive. -/
theorem mayArriveAll_silent {own : List NetEvent} {c : Conn} (single : ∀ e ∈ own, e.carries c = true)
    (silent : ∀ data, .send c data ∉ own) : MayArriveAll [] (uploadsOf limits own) := by
  induction own using snocInduction with
  | nil => trivial
  | snoc own e ih =>
    have before : ∀ x ∈ own, x.carries c = true := fun x mem => single x (List.mem_append_left _ mem)
    have silentBefore : ∀ data, .send c data ∉ own := fun data mem =>
      silent data (List.mem_append_left _ mem)
    have carries := single e (by simp)
    rw [uploadsOf_snoc, mayArriveAll_append, List.nil_append]
    refine ⟨ih before silentBefore, ?_⟩
    cases e with
    | accept c' => cases carries
    | close c' => cases carries
    | send c' data =>
      cases NetEvent.conn_of_carries carries
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)
    | recv c' data =>
      cases NetEvent.conn_of_carries carries
      refine mayArriveAll_http1 (settled_silent before silentBefore) ?_ data
      have nothing : sent c' own = [] := sent_of_no_send silentBefore
      unfold responsesOn
      show none ∉ responses _ (sent c' own)
      rw [nothing, responses_nil]
      simp

/-- On a connection on which the server has sent nothing, the octets that arrive add nothing that may
  not
arrive. -/
theorem mayArriveAll_undecided (unique : hpack.Unique) {h own : List NetEvent} {c : Conn}
    (isOwn : octetsOn c h = own)
    (wf : Wf (wholeOf (streamIn (uploadsAllOf limits hpack h))))
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own)
    (undecided : versionOf (received c own) = .undecided) (data : Bytes) :
    MayArriveAll (uploadsAllOf limits hpack h) (versionUploadsAt limits hpack own (.recv c data)) := by
  have all : ∀ e ∈ own ++ [.recv c data], e.carries c = true := fun e mem => by
    rcases List.mem_append.1 mem with old | new
    · exact single e old
    · rw [List.mem_singleton.1 new]; simp [NetEvent.carries]
  have silentAll : ∀ sent, .send c sent ∉ own ++ [.recv c data] := fun sent mem => by
    rcases List.mem_append.1 mem with old | new
    · exact silent sent old
    · cases List.mem_singleton.1 new
  refine mayArriveAll_filter (c := c) _ _ (versionUploadsAt_conn fun e mem =>
    NetEvent.conn_of_carries (single e mem)) ?_
  rw [uploadsAllOf_filter_undecided unique isOwn wf single silent undecided]
  unfold versionUploadsAt
  dsimp only [NetEvent.conn]
  rw [undecided]
  cases version : versionOf (received c (own ++ [.recv c data])) with
  | http1 => exact mayArriveAll_silent all silentAll
  | undecided => trivial
  | http2 =>
    dsimp only
    rw [H2.Uploading.run_snoc, run_undecided unique own single silent undecided]
    have known : ({ reading := { H2.Reading.initial hpack with received := received c own } } :
        H2.Uploading hpack.Table).Knows limits c [] := by
      obtain ⟨tracks, arriving, fresh, parts, early⟩ := H2.Uploading.knows_initial (limits := limits)
        hpack c
      exact ⟨⟨tracks.begun, tracks.hides⟩, arriving, fresh, parts, early⟩
    exact (known.receive c data).2

/-- The octets `data` complete the preface of the client. The octets after the preface have arrived,
  and the
server has not read them (`behind_start`). It has handed nothing to handlers, and has heard of
  nothing. -/
theorem uploading_start (unique : hpack.Unique) {c : Conn} {own : List NetEvent} {data : Bytes}
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ sent, .send c sent ∉ own)
    (before : versionOf (received c own) = .undecided)
    (after : versionOf (received c own ++ data) = .http2)
    {uploading : H2.Uploading hpack.Table} {uploads : List UploadEvent}
    (run : (H2.Uploading.initial hpack).run limits hpack c (own ++ [.recv c data]) =
      (uploading, uploads)) :
    (uploading.Behind limits hpack (fun _ => none) (H2.Reading.start hpack) (H2.Reading.start hpack)
        ((received c own ++ data).drop H2.clientPreface.length) ∧
      uploading.Hears limits hpack c (fun _ => none) uploads (H2.Reading.start hpack)
        ((received c own ++ data).drop H2.clientPreface.length) (fun _ => none) []) ∧
      streamIn uploads = (((H2.Reading.start hpack).waiting limits hpack
        ((received c own ++ data).drop H2.clientPreface.length)).map (H2.arrivedEvent c)).map .whole ∧
      uploading.Knows limits c uploads ∧ uploading.reading.junk = false ∧
      versionUploadsAt limits hpack own (.recv c data) = uploads := by
  have all : ∀ e ∈ own ++ [.recv c data], e.carries c = true := fun e mem => by
    rcases List.mem_append.1 mem with old | new
    · exact single e old
    · rw [List.mem_singleton.1 new]; simp [NetEvent.carries]
  have silentAll : ∀ sent, .send c sent ∉ own ++ [.recv c data] := fun sent mem => by
    rcases List.mem_append.1 mem with old | new
    · exact silent sent old
    · cases List.mem_singleton.1 new
  have grown : received c (own ++ [.recv c data]) = received c own ++ data := by
    simp [received_append, received]
  obtain ⟨behind, events, -⟩ := behind_start (limits := limits) (hpack := hpack) single silent before
    after
  have right : ∀ i, Event.junk i ∉ H2.h2Of limits hpack (own ++ [.recv c data]) := fun i mem => by
    rw [events] at mem
    obtain ⟨⟨_, message⟩, -, same⟩ := List.mem_map.1 mem
    cases message <;> cases same
  obtain ⟨isReading, -, clean⟩ := H2.Uploading.run_of_right unique _ all right
  have stream := H2.streamIn_run_of_no_send unique _ all silentAll right
  have known : uploading.Knows limits c uploads := by
    have step := run
    rw [H2.Uploading.run_snoc, run_undecided unique own single silent before] at step
    have known : ({ reading := { H2.Reading.initial hpack with received := received c own } } :
        H2.Uploading hpack.Table).Knows limits c [] := by
      obtain ⟨tracks, arriving, fresh, parts, early⟩ :=
        H2.Uploading.knows_initial (limits := limits) hpack c
      exact ⟨⟨tracks.begun, tracks.hides⟩, arriving, fresh, parts, early⟩
    have next := (known.receive c data).1
    cases step
    exact next
  have adds : versionUploadsAt limits hpack own (.recv c data) = uploads := by
    unfold versionUploadsAt
    dsimp only [NetEvent.conn]
    rw [before, grown, after]
    dsimp only
    rw [run]
  rw [run] at isReading stream
  dsimp only at isReading stream
  subst isReading
  rw [events] at stream
  refine ⟨⟨?_, ?_⟩, stream, known, clean, adds⟩
  · exact
      { behind := behind
        isHanded := ⟨rfl, .refl _⟩
        begun := fun _ begun => absurd rfl begun
        ended := fun _ _ isHanded => by cases isHanded }
  · exact
      { waiting := fun message mem => by
          rw [stream]
          rw [wholeOf_whole]; exact List.mem_map_of_mem mem
        refused := fun _ _ mem => by cases mem
        complete := fun _ _ mem => by cases mem
        holds := fun _ _ mem => by cases mem }

end Wandler
