/-
A server that hands a request to a handler before the request is complete, and that is behind.

There are three readings of a connection:

* `uploading.reading`: what the history has, with all octets that have arrived.
* `before`: what the server has read. Some octets have arrived after it (`Behind` in
  `Wandler/Http/H2/Behind.lean`).
* `seen`: the same, but the server takes the requests that it has handed to handlers for complete
  (`Handed` in `Wandler/Http/H2/UploadsSteps.lean`).

`Uploading.Behind` says how they go together, and these theorems say that it stays so

* when more octets arrive (`Uploading.Behind.receive`),
* when the server reads the next frame (`Uploading.Behind.step`),
* when the server hands a request to a handler, or takes it back (`Uploading.Behind.hand`,
  `Uploading.Behind.takeBack`), and
* when the server sends what it may send by `seen` (`Uploading.Behind.send`).
-/
module

public import Wandler.Http.H2.UploadsSend

@[expose] public section

namespace Wandler.H2

variable {Table : Type} {limits : Limits} {hpack : Compression} {handed : Nat → Option Bytes}

/-- The server has read what the client has sent up to `before`, and `octets` have arrived after it.
It has handed the requests `handed` to handlers, and takes them for complete in `seen`. -/
structure Uploading.Behind (limits : Limits) (hpack : Compression) (handed : Nat → Option Bytes)
    (uploading : Uploading hpack.Table) (before seen : Reading hpack.Table) (octets : Bytes) :
    Prop where
  behind : H2.Behind limits hpack uploading.reading before octets
  isHanded : before.Handed limits handed seen
  /-- The server has begun to answer only requests that are over. -/
  begun : ∀ stream, before.state.server.responses stream ≠ .none →
    ¬ before.state.client.Idle stream ∧
      ∃ request, before.state.client.requests stream = some request ∧ request.Arrived
  /-- If it has begun to answer a request that it has handed to a handler, the request counts as
  complete from then on. -/
  ended : ∀ stream method, handed stream = some method →
    before.state.server.responses stream ≠ .none →
      before.state.client.requests stream = some (.ended method)

theorem Behind.server {now seen : Reading hpack.Table} {octets : Bytes}
    (behind : Behind limits hpack now seen octets) : now.state.server = seen.state.server := by
  obtain ⟨received, isNow, -⟩ := behind.reads
  rw [isNow]
  exact (Reading.readAll_same seen octets).server

theorem Behind.grows {now seen : Reading hpack.Table} {octets : Bytes}
    (behind : Behind limits hpack now seen octets) :
    seen.state.client.Grows now.state.client := by
  obtain ⟨received, isNow, -⟩ := behind.reads
  rw [isNow]
  exact Reading.readAll_grows seen octets

/-- Octets of the client do the same to the history and to the view of the server. -/
theorem Reading.Handed.readAll {now seen : Reading hpack.Table} (h : now.Handed limits handed seen)
    (octets : Bytes) :
    (now.readAll limits hpack octets).1.Handed limits handed (seen.readAll limits hpack octets).1 ∧
      (seen.readAll limits hpack octets).2 =
        (now.readAll limits hpack octets).2.filter fun message => (handed message.1).isNone := by
  refine receiveFrames_handed _ ⟨?_, h.client⟩
  conv => lhs; rw [h.same]

variable {uploading : Uploading hpack.Table} {before seen : Reading hpack.Table} {octets : Bytes}

theorem Uploading.Behind.isBegun (h : uploading.Behind limits hpack handed before seen octets) :
    uploading.Begun := fun stream some => by
  rw [h.behind.server] at some
  obtain ⟨opened, request, isRequest, arrived⟩ := h.begun stream some
  exact ⟨request, h.behind.grows.requests stream request opened isRequest arrived, arrived⟩

/-- More octets arrive. -/
theorem Uploading.Behind.receive (h : uploading.Behind limits hpack handed before seen octets)
    (connection c : Conn) (more : Bytes) :
    (uploading.step limits hpack connection (.recv c more)).1.Behind limits hpack handed before seen
      (octets ++ more) where
  behind := (h.behind.receive more).1
  isHanded := h.isHanded
  begun := h.begun
  ended := h.ended

/-- What the server reads lets the client's side grow. -/
theorem Reading.afterStep_grows {reading next : Reading hpack.Table} (maxBlock : Nat)
    {octets rest : Bytes} {arrived : Option (Nat × Except Refusal Request)}
    (step : reading.afterStep limits hpack octets (nextStep maxBlock reading.receiving octets) =
      some (next, rest, arrived)) : reading.state.client.Grows next.state.client := by
  unfold Reading.afterStep at step
  cases isNext : nextStep maxBlock reading.receiving octets with
  | more => rw [isNext] at step; cases step; exact .refl _
  | part receiving rest' => rw [isNext] at step; cases step; exact .refl _
  | piece piece rest' =>
    rw [isNext] at step
    have receives := receive_receives limits reading.state (nextStep_proper isNext)
    dsimp only at step
    cases received : H2.receive limits hpack reading.state piece with
    | error code => rw [received] at step; cases step
    | next client arrived' =>
      rw [received] at step receives
      cases step
      exact receives.grows
  | streamError stream code rest' =>
    rw [isNext] at step; cases step; exact reading.streamError_grows stream
  | connectionError code => rw [isNext] at step; cases step

/-- The server reads the next frame. What the frame does by its view, it does to the history. -/
theorem Uploading.Behind.step (h : uploading.Behind limits hpack handed before seen octets)
    (maxBlock : Nat) {next : Reading hpack.Table} {rest : Bytes}
    {arrived : Option (Nat × Except Refusal Request)}
    (step : seen.afterStep limits hpack octets (nextStep maxBlock seen.receiving octets) =
      some (next, rest, arrived)) :
    ∃ after message, before.afterStep limits hpack octets
          (nextStep maxBlock before.receiving octets) = some (after, rest, message) ∧
      arrived = notHanded handed message ∧
      uploading.Behind limits hpack handed after next rest ∧
      before.waiting limits hpack octets = message.toList ++ after.waiting limits hpack rest := by
  have receiving : seen.receiving = before.receiving := by rw [h.isHanded.same]
  rw [receiving] at step
  have same : ∃ after message, before.afterStep limits hpack octets
        (nextStep maxBlock before.receiving octets) = some (after, rest, message) ∧
      arrived = notHanded handed message ∧ after.Handed limits handed next := by
    have isHanded := h.isHanded
    unfold Reading.afterStep at step ⊢
    cases isNext : nextStep maxBlock before.receiving octets with
    | more => rw [isNext] at step; cases step; exact ⟨_, _, rfl, rfl, isHanded⟩
    | part receiving rest' =>
      rw [isNext] at step
      cases step
      refine ⟨_, _, rfl, rfl, ?_, isHanded.client⟩
      conv => lhs; rw [isHanded.same]
    | piece piece rest' =>
      rw [isNext] at step
      dsimp only at step ⊢
      have isState : seen.state = { before.state with client := seen.state.client } := by
        conv => lhs; rw [isHanded.same]
      have outcome := receive_handed (hpack := hpack) isHanded.client before.state.server piece
      change SameOutcome limits handed (H2.receive limits hpack before.state piece) _ at outcome
      rw [isState] at step
      cases one : H2.receive limits hpack before.state piece <;>
        cases two : H2.receive limits hpack
          { client := seen.state.client, server := before.state.server } piece <;>
        rw [one, two] at outcome <;> rw [two] at step
      · cases step
        refine ⟨_, _, rfl, outcome.2, ?_, outcome.1⟩
        conv => lhs; rw [isHanded.same]
      · exact absurd outcome id
      · exact absurd outcome id
      · cases step
    | streamError stream code rest' =>
      rw [isNext] at step
      cases step
      exact ⟨_, _, rfl, rfl, isHanded.streamError stream⟩
    | connectionError code => rw [isNext] at step; cases step
  obtain ⟨after, message, isStep, isArrived, isHanded⟩ := same
  obtain ⟨behind, waiting⟩ := h.behind.step maxBlock isStep
  have server : after.state.server = before.state.server := by
    rw [← behind.server, h.behind.server]
  have grows := Reading.afterStep_grows maxBlock isStep
  refine ⟨after, message, isStep, isArrived, ⟨behind, isHanded, fun stream some => ?_,
    fun stream method isMethod some => ?_⟩, waiting⟩
  · rw [server] at some
    obtain ⟨opened, request, isRequest, hasArrived⟩ := h.begun stream some
    exact ⟨grows.not_idle opened, request, grows.requests stream request opened isRequest hasArrived,
      hasArrived⟩
  · rw [server] at some
    exact grows.requests stream _ (h.begun stream some).1 (h.ended stream method isMethod some)
      trivial

/-- The server hands a request to a handler. -/
theorem Uploading.Behind.hand (h : uploading.Behind limits hpack handed before seen octets)
    {stream : Nat} {fields : List Field} {content : Bytes} {r : Request}
    (opened : ¬ before.state.client.Idle stream)
    (isStarted : before.state.client.requests stream = some (.started fields content))
    (begins : Begins limits fields content r) :
    uploading.Behind limits hpack
      (fun other => if other = stream then some r.method else handed other) before
      { seen with state := { seen.state with
        client := seen.state.client.setRequest stream (.ended r.method) } } octets where
  behind := h.behind
  isHanded := by
    refine ⟨?_, h.isHanded.client.hand opened isStarted begins⟩
    conv => lhs; rw [h.isHanded.same]
  begun := h.begun
  ended other method isSome some := by
    by_cases is : other = stream
    · obtain ⟨-, request, isRequest, arrived⟩ := h.begun other some
      rw [is, isStarted] at isRequest
      cases isRequest
      exact absurd arrived id
    · rw [ite_eq_right is] at isSome
      exact h.ended other method isSome some

/-- The server takes back a request that it has handed to a handler, and that it has not begun to
answer: it goes by what has arrived. -/
theorem Uploading.Behind.takeBack (h : uploading.Behind limits hpack handed before seen octets)
    {stream : Nat} {request : RequestState}
    (isRequest : before.state.client.requests stream = some request) :
    uploading.Behind limits hpack (fun other => if other = stream then none else handed other) before
      { seen with state := { seen.state with
        client := seen.state.client.setRequest stream request } } octets where
  behind := h.behind
  isHanded := by
    have client := h.isHanded.client
    refine ⟨?_, ?_, client.early, fun other isNone => ?_, fun other method isSome => ?_,
      fun other method isSome => ?_, fun other method isSome => ?_⟩
    · conv => lhs; rw [h.isHanded.same]
    · unfold ClientSide.setRequest
      conv => lhs; rw [client.same]
    · by_cases is : other = stream
      · rw [is, requests_setRequest, isRequest]
      · rw [ite_eq_right is] at isNone
        rw [requests_setRequest_ne _ _ is]; exact client.others other isNone
    all_goals
      have is : other ≠ stream := fun is => by rw [ite_eq_left is] at isSome; cases isSome
      rw [ite_eq_right is] at isSome
    · exact client.opened other method isSome
    · rw [requests_setRequest_ne _ _ is]; exact client.ended other method isSome
    · exact client.goes other method isSome
  begun := h.begun
  ended other method isSome := by
    have is : other ≠ stream := fun is => by rw [ite_eq_left is] at isSome; cases isSome
    rw [ite_eq_right is] at isSome
    exact h.ended other method isSome

/-! ## What the server sends -/

/-- The parts that the server sends are of responses to requests that have arrived. -/
theorem MaySendAll.parts_arrived {state : State hpack.Table} {out : Bytes}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack state out server parts) :
    ∀ stream ∈ parts.map (·.1), ¬ state.client.Idle stream ∧
      ∃ request, state.client.requests stream = some request ∧ request.Arrived := by
  induction maySend with
  | nothing => exact fun _ mem => by cases mem
  | @piece state piece octets more server last parts others encodes sends rest ih =>
    intro stream mem
    rw [List.map_append] at mem
    rcases List.mem_append.1 mem with now | later
    · obtain ⟨part, isPart, rfl⟩ := List.mem_map.1 now
      obtain ⟨its, method, -, answers, all, -⟩ := sends.parts_of (List.ne_nil_of_mem isPart)
      rw [all part isPart]
      obtain ⟨request, isRequest, arrived, -⟩ := answers.arrived
      exact ⟨answers.opened, request, isRequest, arrived⟩
    · exact ih stream later

theorem MaySendAll.begins_part {state : State hpack.Table} {out : Bytes}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack state out server parts) (stream : Nat) :
    server.responses stream ≠ .none →
      state.server.responses stream ≠ .none ∨ stream ∈ parts.map (·.1) := by
  induction maySend with
  | nothing => exact .inl
  | @piece state piece octets more server last parts others encodes sends rest ih =>
    intro some
    rw [List.map_append]
    rcases ih some with begun | later
    · exact (sends.begins_part stream begun).imp id (List.mem_append_left _)
    · exact .inr (List.mem_append_right _ later)

theorem ClientSide.answering_same {client : ClientSide Table} {streams : List Nat}
    (over : ∀ stream ∈ streams, ∃ request, client.requests stream = some request ∧
      request.Arrived) : client.answering limits streams = client := by
  have each : ∀ stream, (client.answering limits streams).requests stream =
      client.requests stream := fun stream => by
    unfold ClientSide.answering
    dsimp only
    split
    · next mem =>
      obtain ⟨request, isRequest, arrived⟩ := over stream mem
      rw [isRequest, ClientSide.completed_arrived isRequest arrived]
    · rfl
  have same : client.answering limits streams =
      { client with requests := (client.answering limits streams).requests } := rfl
  rw [same, funext each]

theorem ClientSide.answering_of_mem {client : ClientSide Table} {streams : List Nat} {stream : Nat}
    (mem : stream ∈ streams) :
    (client.answering limits streams).requests stream =
      (client.completed limits).requests stream := ite_eq_left mem

/-- Octets without a whole frame do nothing yet. -/
theorem Reading.readAll_of_none (reading : Reading hpack.Table) {octets : Bytes}
    (none : (rawFrames octets).1 = []) :
    reading.readAll limits hpack octets =
      ({ reading with received := (rawFrames octets).2 }, []) := by
  unfold Reading.readAll
  rw [none]
  rfl

/-- What the server has read, after it has sent frames that show `parts`: the requests that it
answers are over. -/
noncomputable def Reading.answered (limits : Limits) (reading : Reading Table)
    (server : ServerSide Table) (parts : List (Nat × Part)) : Reading Table :=
  { reading with
    state := { client := reading.state.client.answering limits (parts.map (·.1)), server } }

/-- The server sends octets that it may send by its view. They do to the history what `Sends` says,
and the parts that they show become the events that `partEvents` says. If this begins an answer to a
request that the server has handed to a handler, the server has read all whole frames that have
arrived, and the request can still be answered. -/
theorem Uploading.Behind.send (unique : hpack.Unique)
    (h : uploading.Behind limits hpack handed before seen octets) {out : Bytes}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack seen.state out server parts)
    (able : ∀ stream method, handed stream = some method → stream ∈ parts.map (·.1) →
      before.state.server.responses stream = .none →
      (rawFrames octets).1 = [] ∧
        ∀ request, before.state.client.requests stream = some request → request.Answerable)
    (connection c : Conn) :
    uploading.step limits hpack connection (.send c out) =
        uploading.shown limits connection (uploading.reading.withServer server) parts ∧
      (uploading.shown limits connection (uploading.reading.withServer server) parts).1.Behind
        limits hpack handed (before.answered limits server parts) (seen.withServer server) octets ∧
      ((before.answered limits server parts).waiting limits hpack octets).Sublist
        (before.waiting limits hpack octets) := by
  obtain ⟨received, isNow, left⟩ := h.behind.reads
  have isClient : uploading.reading.state.client =
      (before.readAll limits hpack octets).1.state.client := by rw [isNow]
  have sameServer : seen.state.server = before.state.server := by rw [h.isHanded.same]
  have nowServer : uploading.reading.state.server = seen.state.server :=
    h.behind.server.trans sameServer.symm
  have sound : seen.state.Sound := by
    have sound := h.behind.sound
    unfold State.Sound at sound ⊢
    rw [sameServer, h.isHanded.client.same]
    exact sound
  -- What has become of the requests that the server answers.
  have over : ∀ stream method, handed stream = some method →
      before.state.server.responses stream ≠ .none ∨ stream ∈ parts.map (·.1) →
      (before.state.server.responses stream ≠ .none ∧
          before.state.client.requests stream = some (.ended method)) ∨
        (rawFrames octets).1 = [] ∧
          ∀ request, before.state.client.requests stream = some request → request.Answerable := by
    intro stream method isHanded some
    by_cases begun : before.state.server.responses stream = .none
    · exact .inr (able stream method isHanded (some.resolve_left fun h => h begun) begun)
    · exact .inl ⟨begun, h.ended stream method isHanded begun⟩
  have endedAfter : ∀ stream method, handed stream = some method →
      before.state.server.responses stream ≠ .none ∨ stream ∈ parts.map (·.1) →
      (before.state.client.completed limits).requests stream = some (.ended method) := by
    intro stream method isHanded some
    rcases over stream method isHanded some with ⟨-, isEnded⟩ | ⟨-, answerable⟩
    · exact ClientSide.completed_arrived isEnded trivial
    · obtain ⟨request, isRequest, goes⟩ := h.isHanded.client.goes stream method isHanded
      have answerable := answerable request isRequest
      unfold ClientSide.completed
      dsimp only
      rw [isRequest]
      cases request with
      | started fields content =>
        obtain ⟨r, begins, isMethod⟩ := goes
        dsimp only
        rw [beginning_iff.2 begins]
        exact congrArg (fun m => Option.some (RequestState.ended m)) isMethod
      | ended its => exact congrArg (fun m => Option.some (RequestState.ended m)) goes
      | refused => exact absurd answerable id
      | failed => exact absurd answerable id
  have arrivedAfter : ∀ stream ∈ parts.map (·.1),
      ∃ request, (before.state.client.completed limits).requests stream = some request ∧
        request.Arrived := by
    intro stream mem
    cases isHanded : handed stream with
    | some method => exact ⟨_, endedAfter stream method isHanded (.inr mem), trivial⟩
    | none =>
      obtain ⟨-, request, isRequest, arrived⟩ := maySend.parts_arrived stream mem
      rw [h.isHanded.client.others stream isHanded] at isRequest
      exact ⟨request, ClientSide.completed_arrived isRequest arrived, arrived⟩
  -- The server may send the octets, by the history.
  have onNow : MaySendAll hpack (uploading.answerable limits).state out server parts := by
    obtain ⟨isHandedNow, -⟩ := h.isHanded.readAll octets
    have all := (maySend.of_grows sound (Reading.readAll_grows (limits := limits) seen octets)).handed
      (now := uploading.reading.state.client) (by rw [isClient]; exact isHandedNow.client) rfl
      fun stream method isHanded some request isRequest => by
        dsimp only at some
        rw [sameServer] at some
        rcases over stream method isHanded some with ⟨begun, isEnded⟩ | ⟨none, answerable⟩
        · have kept := h.behind.grows.requests stream _ (h.begun stream begun).1 isEnded trivial
          rw [kept] at isRequest
          cases isRequest
          exact trivial
        · rw [isClient, before.readAll_of_none none] at isRequest
          exact answerable request isRequest
    have isState : (uploading.answerable limits).state =
        { seen.state with client := uploading.reading.state.client.completed limits } := by
      unfold Uploading.answerable
      dsimp only
      rw [nowServer]
    rw [isState]
    exact all
  have nowSound : uploading.reading.state.Sound := by
    have sound := h.behind.sound.grows h.behind.grows
    unfold State.Sound at sound ⊢
    rw [h.behind.server]
    exact sound
  have between : uploading.reading.sending = none := by
    rw [isNow]
    exact (Reading.readAll_same before octets).sending.trans h.behind.between
  have step := Uploading.send_all unique (connection := connection) h.isBegun h.behind.now_whole
    between h.behind.now_clean nowSound onNow c
  obtain ⟨-, soundAfter, ignores⟩ := maySend.send unique (connection := connection) (now := seen)
    (by rw [h.isHanded.same]; exact h.behind.whole)
    (by rw [h.isHanded.same]; exact h.behind.between)
    (by rw [h.isHanded.same]; exact h.behind.clean) sound (.refl _) rfl
  -- The server is as far behind as before.
  have reads : uploading.reading.state.client.answering limits (parts.map (·.1)) =
        ((before.answered limits server parts).readAll limits hpack octets).1.state.client ∧
      ((before.answered limits server parts).readAll limits hpack octets).1 =
        { (before.readAll limits hpack octets).1 with
          state := State.mk
            ((before.answered limits server parts).readAll limits hpack octets).1.state.client
            server } ∧
      ((before.answered limits server parts).readAll limits hpack octets).2.Sublist
        (before.readAll limits hpack octets).2 := by
    by_cases none : (rawFrames octets).1 = []
    · rw [isClient, Reading.readAll_of_none _ none, Reading.readAll_of_none _ none]
      exact ⟨rfl, rfl, List.Sublist.refl _⟩
    · have already : ∀ stream ∈ parts.map (·.1), ∃ request,
          before.state.client.requests stream = some request ∧ request.Arrived := by
        intro stream mem
        cases isHanded : handed stream with
        | some method =>
          rcases over stream method isHanded (.inr mem) with ⟨-, isEnded⟩ | ⟨nil, -⟩
          · exact ⟨_, isEnded, trivial⟩
          · exact absurd nil none
        | none =>
          obtain ⟨-, request, isRequest, arrived⟩ := maySend.parts_arrived stream mem
          rw [h.isHanded.client.others stream isHanded] at isRequest
          exact ⟨request, isRequest, arrived⟩
      have alreadyNow : ∀ stream ∈ parts.map (·.1), ∃ request,
          uploading.reading.state.client.requests stream = some request ∧ request.Arrived := by
        intro stream mem
        obtain ⟨request, isRequest, arrived⟩ := already stream mem
        have opened := (maySend.parts_arrived stream mem).1
        rw [h.isHanded.client.same] at opened
        exact ⟨request, h.behind.grows.requests stream request opened isRequest arrived, arrived⟩
      have same : before.answered limits server parts = before.withServer server := by
        unfold Reading.answered Reading.withServer
        rw [ClientSide.answering_same already]
      obtain ⟨all, waiting⟩ := Reading.readAll_server (limits := limits) unique before server
        (fun stream ignored => ignores stream (by rw [sameServer]; exact ignored)) octets
      rw [same, ClientSide.answering_same alreadyNow, all, isClient]
      exact ⟨rfl, rfl, waiting⟩
  refine ⟨step, ⟨⟨⟨received, ?_, fun alive => ?_⟩, h.behind.prefaced, h.behind.alive,
    h.behind.whole, h.behind.between, h.behind.clean, ?_⟩, ⟨?_, ?_⟩, fun stream goesOn => ?_,
    fun stream method isHanded goesOn => ?_⟩, reads.2.2⟩
  · rw [reads.2.1, ← reads.1]
    unfold Uploading.shown Reading.withServer
    dsimp only
    rw [isNow]
  · rw [reads.2.1]
    refine left ?_
    exact alive
  · unfold State.Sound at soundAfter ⊢
    rw [h.isHanded.client.same] at soundAfter
    exact soundAfter
  · unfold Reading.withServer Reading.answered
    conv => lhs; rw [h.isHanded.same]
  · exact h.isHanded.client.answered _ fun stream mem => (maySend.parts_arrived stream mem).2
  · have whole : ∃ request, (before.state.client.completed limits).requests stream = some request ∧
        request.Arrived ∧ (stream ∉ parts.map (·.1) →
          before.state.client.requests stream = some request) ∧
        ¬ before.state.client.Idle stream := by
      rcases maySend.begins_part stream goesOn with begun | mem
      · rw [sameServer] at begun
        obtain ⟨opened, request, isRequest, arrived⟩ := h.begun stream begun
        exact ⟨request, ClientSide.completed_arrived isRequest arrived, arrived, fun _ => isRequest,
          opened⟩
      · obtain ⟨request, isRequest, arrived⟩ := arrivedAfter stream mem
        have opened := (maySend.parts_arrived stream mem).1
        rw [h.isHanded.client.same] at opened
        exact ⟨request, isRequest, arrived, fun notMem => absurd mem notMem, opened⟩
    obtain ⟨request, isRequest, arrived, others, opened⟩ := whole
    refine ⟨opened, request, ?_, arrived⟩
    by_cases mem : stream ∈ parts.map (·.1)
    · exact (ClientSide.answering_of_mem mem).trans isRequest
    · exact (ite_eq_right mem).trans (others mem)
  · have begun := maySend.begins_part stream goesOn
    rw [sameServer] at begun
    have isEnded := endedAfter stream method isHanded begun
    by_cases mem : stream ∈ parts.map (·.1)
    · exact (ClientSide.answering_of_mem mem).trans isEnded
    · exact (ite_eq_right mem).trans (h.ended stream method isHanded (begun.resolve_right mem))

end Wandler.H2
