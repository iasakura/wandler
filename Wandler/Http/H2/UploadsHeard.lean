/-
What a server of HTTP/2 has heard of requests whose bodies its handlers read while they arrive.

The proofs of a connection keep a list `heard` of the messages that the server may answer. A request that
is complete is in it as it is. A request that the server has handed to a handler before its body had
arrived is in it as a stand-in, `standIn`, which has only the method and the number of the stream.
`Uploading.Hears` says what is known of both.
-/
module

public import Wandler.Http.H2.UploadsBehind
public import Wandler.Http.H2.UploadsLeave
public import Wandler.Http.H2.Answer

@[expose] public section

namespace Wandler.H2

variable {Table : Type} {limits : Limits} {hpack : Compression} {handed : Nat → Option Bytes}

/-! ## Stand-ins -/

/-- What the proofs write for a request on the stream `stream` whose handler is called before its body has
arrived. `tag` says where the server keeps the body. No request that arrives is like this: `proto` is never
empty then. -/
def standIn (stream : Nat) (method : Bytes) (tag : Nat) : Request :=
  { method, target := List.replicate tag 0, fields := [], body := List.replicate stream 0, proto := [] }

def _root_.Wandler.Request.IsStandIn (request : Request) : Prop := request.proto = []

instance (request : Request) : Decidable request.IsStandIn := by
  unfold Request.IsStandIn; infer_instance

theorem standIn_isStandIn (stream : Nat) (method : Bytes) (tag : Nat) :
    (standIn stream method tag).IsStandIn := rfl

theorem standIn_inj {stream other tag mark : Nat} {method its : Bytes}
    (same : standIn stream method tag = standIn other its mark) :
    stream = other ∧ method = its ∧ tag = mark := by
  unfold standIn at same
  injection same with isMethod isTag _ isBody _
  exact ⟨by simpa using congrArg List.length isBody, isMethod, by simpa using congrArg List.length isTag⟩

theorem IsRequest.proto_eq {fields : List Field} {content : Bytes} {request : Request}
    (h : IsRequest fields content request) : request.proto = ascii "HTTP/2.0" := by
  cases h; rfl

theorem Arrives.not_standIn {fields : List Field} {content : Bytes} {request : Request}
    (arrives : Arrives limits fields content (.ok request)) : ¬ request.IsStandIn := by
  unfold Request.IsStandIn
  rw [arrives.1.proto_eq]; decide

/-- The server has heard of a request on `stream` whose handler was called before its body had arrived. -/
def StandsIn (heard : List (Nat × Except Refusal Request)) (stream : Nat) : Prop :=
  ∃ request, (stream, .ok request) ∈ heard ∧ request.IsStandIn

/-- The next frame on `stream` is not about a body that is arriving at a handler: there is none, or the
server has answered, or the whole request has arrived. -/
def Clear (seen : Reading Table) (heard : List (Nat × Except Refusal Request)) (stream : Nat) : Prop :=
  StandsIn heard stream → seen.state.server.responses stream ≠ .none ∨
    ∃ request, (stream, .ok request) ∈ heard ∧ ¬ request.IsStandIn

/-! ## What frames do elsewhere -/

theorem Receives.elsewhere {state : State hpack.Table} {piece : Piece}
    {client : ClientSide hpack.Table} {arrived : Option (Nat × Except Refusal Request)}
    (receives : Receives limits hpack state piece (.next client arrived)) :
    (∀ other, piece.asks ≠ some other →
      client.requests other = state.client.requests other) ∧
      ∀ other message, arrived = some (other, message) →
        (∀ rest, (Step.piece piece rest).fills = some other) ∧
        (∀ request, message = .ok request → ¬ request.IsStandIn ∧
          client.requests other = some (.ended request.method) ∧ ¬ client.Idle other) ∧
        ∀ request, state.client.requests other = some request → ¬ state.client.Idle other →
          ¬ request.Arrived := by
  have set (before : ClientSide hpack.Table) (stream : Nat) (request : RequestState) (other : Nat)
      (ne : some stream ≠ some other) :
      (before.setRequest stream request).requests other = before.requests other :=
    ite_eq_right fun is => ne (by rw [is])
  have here (before : ClientSide hpack.Table) (stream : Nat) (request : RequestState) :
      (before.setRequest stream request).requests stream = some request := ite_eq_left rfl
  have over {stream : Nat} {its : Option RequestState} {fields : List Field} {content : Bytes}
      (is : its = some (.started fields content)) : ∀ request, its = some request →
        ¬ request.Arrived := fun request isRequest => by
    rw [is] at isRequest; cases isRequest; exact id
  have idle {stream : Nat} (client : byClient stream) (above : state.client.lastStream < stream)
      (not : ¬ state.client.Idle stream) : False := not_idle_iff.1 not |>.2 above
  cases receives with
  | opens => exact ⟨fun other ne => set _ _ _ other ne, fun _ _ h => by cases h⟩
  | opensTooLong _ _ client above =>
    refine ⟨fun other ne => set _ _ _ other ne, fun other message h => ?_⟩
    obtain ⟨rfl, rfl⟩ := hears_eq_some h
    exact ⟨fun _ => rfl, nofun, fun _ _ not => (idle client above not).elim⟩
  | opensAndEnds _ _ client above arrives =>
    refine ⟨fun other ne => set _ _ _ other ne, fun other message h => ?_⟩
    obtain ⟨rfl, rfl⟩ := hears_eq_some h
    refine ⟨fun _ => rfl, fun request is => ?_, fun _ _ not => (idle client above not).elim⟩
    subst is
    exact ⟨arrives.not_standIn, here _ _ _, not_idle_iff.2 ⟨client, Nat.lt_irrefl _⟩⟩
  | @trailers _ _ fields trailer content _ request _ _ opened isStarted arrives =>
    refine ⟨fun other ne => set _ _ _ other ne, fun other message h => ?_⟩
    obtain ⟨rfl, isMessage⟩ := hears_eq_some h
    refine ⟨fun _ => rfl, fun r is => ?_, fun r isRequest _ => over (stream := other) isStarted r isRequest⟩
    have isRequest : request = .ok r := by
      rw [isMessage] at is
      unfold withTrailer at is
      split at is
      · cases is
      · split at is
        · exact is
        · cases is
    subst isRequest
    rw [isMessage] at is
    exact ⟨arrives.not_standIn, by rw [here, is]; rfl, opened⟩
  | secondHeaders _ _ _ isStarted =>
    refine ⟨fun other ne => set _ _ _ other ne, fun other message h => ?_⟩
    obtain ⟨rfl, rfl⟩ := hears_eq_some h
    exact ⟨fun _ => rfl, nofun, fun r isRequest _ => over (stream := other) isStarted r isRequest⟩
  | content => exact ⟨fun other ne => set _ _ _ other ne, fun _ _ h => by cases h⟩
  | contentTooLong _ _ isStarted =>
    refine ⟨fun other ne => set _ _ _ other ne, fun other message h => ?_⟩
    obtain ⟨rfl, rfl⟩ := hears_eq_some h
    exact ⟨fun _ => rfl, nofun, fun r isRequest _ => over (stream := other) isStarted r isRequest⟩
  | lastContent _ opened isStarted arrives =>
    refine ⟨fun other ne => set _ _ _ other ne, fun other message h => ?_⟩
    obtain ⟨rfl, rfl⟩ := hears_eq_some h
    refine ⟨fun _ => rfl, fun request is => ?_,
      fun r isRequest _ => over (stream := other) isStarted r isRequest⟩
    subst is
    exact ⟨arrives.not_standIn, here _ _ _, opened⟩
  | resetBeforeEnd => exact ⟨fun other ne => set _ _ _ other ne, fun _ _ h => by cases h⟩
  | _ => exact ⟨fun _ _ => rfl, fun _ _ h => by cases h⟩

/-- What the next step of the server does to the requests of the other streams, and to the one that it is
about. -/
theorem Reading.afterStep_elsewhere {reading next : Reading hpack.Table} (maxBlock : Nat)
    {octets rest : Bytes} {arrived : Option (Nat × Except Refusal Request)}
    (step : reading.afterStep limits hpack octets (nextStep maxBlock reading.receiving octets) =
      some (next, rest, arrived)) :
    (∀ other, (nextStep maxBlock reading.receiving octets).fills ≠ some other →
        (nextStep maxBlock reading.receiving octets).cuts ≠ some other →
        next.state.client.requests other = reading.state.client.requests other) ∧
      ∀ other message, arrived = some (other, message) →
        (nextStep maxBlock reading.receiving octets).fills = some other ∧
        (∀ request, message = .ok request → ¬ request.IsStandIn ∧
          next.state.client.requests other = some (.ended request.method) ∧
          ¬ next.state.client.Idle other) ∧
        ∀ request, reading.state.client.requests other = some request →
          ¬ reading.state.client.Idle other → ¬ request.Arrived := by
  generalize isNext : nextStep maxBlock reading.receiving octets = its at step
  cases its with
  | more => cases step; exact ⟨fun _ _ _ => rfl, nofun⟩
  | part => cases step; exact ⟨fun _ _ _ => rfl, nofun⟩
  | connectionError => cases step
  | streamError stream code rest' =>
    cases step
    refine ⟨fun other _ ne => ?_, nofun⟩
    have ne : other ≠ stream := fun is => ne (by rw [is]; rfl)
    unfold Reading.streamError
    split
    · rfl
    · dsimp only
      unfold ClientSide.failStream
      split
      · exact ite_eq_right ne
      · rfl
  | piece piece rest' =>
    have proper := nextStep_proper isNext
    have receives := receive_receives limits reading.state proper
    unfold Reading.afterStep at step
    dsimp only at step
    split at step
    · next client arrived' isOutcome =>
      cases step
      rw [isOutcome] at receives
      obtain ⟨others, arrival⟩ := receives.elsewhere
      refine ⟨fun other notFills notCuts => others other fun asks => ?_, fun other message is => ?_⟩
      · unfold Piece.asks at asks
        split at asks
        · exact notFills asks
        · exact notFills asks
        · exact notCuts asks
        · cases asks
      · obtain ⟨fills, rest⟩ := arrival other message is
        exact ⟨fills _, rest⟩
    · cases step

/-! ## What is known of what the server has heard -/

/-- A request that the server has handed to a handler before its body had arrived: the request as it was
then, what has come of the body, whether that is all of it, and where the server keeps it. -/
structure UploadBody where
  request : Request
  tag : Nat
  arrived : Bytes := []
  whole : Bool := false

/-- The request with as much of the body as the server has read. -/
def UploadBody.far (body : UploadBody) : Request := { body.request with body := body.arrived }

/-- What stands for it in `heard`. -/
def UploadBody.standIn (body : UploadBody) (stream : Nat) : Request :=
  H2.standIn stream body.request.method body.tag

/-- What is known of a handed request that the server may answer. `before` is what the client has sent up
to where the server has read. -/
structure Uploading.Holds (limits : Limits) (c : Conn) (uploading : Uploading Table)
    (uploads : List UploadEvent) (before : Reading Table) (stream : Nat) (body : UploadBody) : Prop where
  whole : body.whole = true →
    (∃ method, before.state.client.requests stream = some (.ended method)) ∧
      arrivedEvent c (stream, .ok body.far) ∈ wholeOf (streamIn uploads)
  arriving : body.whole = false → before.state.server.responses stream = .none →
    ∃ fields, before.state.client.requests stream = some (.started fields body.arrived) ∧
      Begins limits fields body.arrived body.far
  /-- The server has begun to answer it, and it was not complete then. -/
  answered : body.whole = false → before.state.server.responses stream ≠ .none →
    uploading.early stream ≠ none ∧
      ∃ request, arrivedIn uploads ⟨c, stream⟩ = some request ∧ body.far.Begins request

/-- What is known of the messages `heard`. The history of the connection is `uploads`. -/
structure Uploading.Hears (limits : Limits) (hpack : Compression) (c : Conn)
    (handed : Nat → Option Bytes) (uploading : Uploading hpack.Table) (uploads : List UploadEvent)
    (before : Reading hpack.Table) (octets : Bytes) (bodies : Nat → Option UploadBody)
    (heard : List (Nat × Except Refusal Request)) : Prop where
  waiting : ∀ message ∈ before.waiting limits hpack octets,
    arrivedEvent c message ∈ wholeOf (streamIn uploads)
  refused : ∀ stream why, (stream, .error why) ∈ heard → handed stream = none ∧
    arrivedEvent c (stream, .error why) ∈ wholeOf (streamIn uploads)
  complete : ∀ stream request, (stream, .ok request) ∈ heard → ¬ request.IsStandIn →
    arrivedEvent c (stream, .ok request) ∈ wholeOf (streamIn uploads) ∧
      (∃ method, before.state.client.requests stream = some (.ended method)) ∧
      ¬ before.state.client.Idle stream
  holds : ∀ stream request, (stream, .ok request) ∈ heard → request.IsStandIn →
    ∃ body, bodies stream = some body ∧ request = body.standIn stream ∧
      handed stream = some body.request.method ∧
      uploading.Holds limits c uploads before stream body

variable {c : Conn} {uploading : Uploading hpack.Table} {uploads : List UploadEvent}
  {before seen : Reading hpack.Table} {octets : Bytes} {bodies : Nat → Option UploadBody}
  {heard : List (Nat × Except Refusal Request)}

/-- The server may forget of what it has heard. -/
theorem Uploading.Hears.forget
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard)
    {less : List (Nat × Except Refusal Request)} (sub : ∀ message ∈ less, message ∈ heard) :
    uploading.Hears limits hpack c handed uploads before octets bodies less where
  waiting := h.waiting
  refused stream why mem := h.refused stream why (sub _ mem)
  complete stream request mem := h.complete stream request (sub _ mem)
  holds stream request mem := h.holds stream request (sub _ mem)

/-- What is kept of one stream changes, and the server has heard nothing of it that counts. -/
theorem Uploading.Hears.elsewhere
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard) {stream : Nat}
    (absent : ∀ message ∈ heard, message.1 ≠ stream) {handed' : Nat → Option Bytes}
    {bodies' : Nat → Option UploadBody} (same : ∀ other, other ≠ stream → handed' other = handed other)
    (same' : ∀ other, other ≠ stream → bodies' other = bodies other) :
    uploading.Hears limits hpack c handed' uploads before octets bodies' heard where
  waiting := h.waiting
  refused other why mem := by rw [same other (absent _ mem)]; exact h.refused other why mem
  complete := h.complete
  holds other request mem isStandIn := by
    rw [same other (absent _ mem), same' other (absent _ mem)]
    exact h.holds other request mem isStandIn

/-- The server hands a request to a handler, or has read more of its body. -/
theorem Uploading.Hears.hold
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard) {stream : Nat}
    {body : UploadBody} (isBody : bodies stream = some body)
    (isHanded : handed stream = some body.request.method)
    (holds : uploading.Holds limits c uploads before stream body) :
    uploading.Hears limits hpack c handed uploads before octets bodies
      ((stream, .ok (body.standIn stream)) :: heard) where
  waiting := h.waiting
  refused other why mem := by
    rcases List.mem_cons.1 mem with is | mem
    · cases is
    · exact h.refused other why mem
  complete other request mem notStandIn := by
    rcases List.mem_cons.1 mem with is | mem
    · cases is; exact absurd (standIn_isStandIn _ _ _) notStandIn
    · exact h.complete other request mem notStandIn
  holds other request mem isStandIn := by
    rcases List.mem_cons.1 mem with is | mem
    · cases is; exact ⟨body, isBody, rfl, isHanded, holds⟩
    · exact h.holds other request mem isStandIn

/-- The server hears of a message that is complete. -/
theorem Uploading.Hears.hear
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard)
    {message : Nat × Except Refusal Request}
    (event : arrivedEvent c message ∈ wholeOf (streamIn uploads))
    (notHanded : ∀ why, message.2 = .error why → handed message.1 = none)
    (ended : ∀ request, message.2 = .ok request → ¬ request.IsStandIn ∧
      (∃ method, before.state.client.requests message.1 = some (.ended method)) ∧
      ¬ before.state.client.Idle message.1) :
    uploading.Hears limits hpack c handed uploads before octets bodies (message :: heard) where
  waiting := h.waiting
  refused other why mem := by
    rcases List.mem_cons.1 mem with is | mem
    · subst is; exact ⟨notHanded why rfl, event⟩
    · exact h.refused other why mem
  complete other request mem notStandIn := by
    rcases List.mem_cons.1 mem with is | mem
    · subst is; exact ⟨event, (ended request rfl).2⟩
    · exact h.complete other request mem notStandIn
  holds other request mem isStandIn := by
    rcases List.mem_cons.1 mem with is | mem
    · subst is; exact absurd isStandIn (ended request rfl).1
    · exact h.holds other request mem isStandIn

/-- The server reads the next frame. It may still answer the messages `heard'`. If the frame goes on with
a request, and that is one of them, no body of it is arriving at a handler (`Clear`). -/
theorem Uploading.Hears.step
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard)
    (behind : uploading.Behind limits hpack handed before seen octets) (maxBlock : Nat)
    {next : Reading hpack.Table} {rest : Bytes} {arrived : Option (Nat × Except Refusal Request)}
    (step : seen.afterStep limits hpack octets (nextStep maxBlock seen.receiving octets) =
      some (next, rest, arrived)) {heard' : List (Nat × Except Refusal Request)}
    (sub : ∀ message ∈ heard', message ∈ arrived.toList ∨
      message ∈ (nextStep maxBlock seen.receiving octets).still heard ∧
        ((nextStep maxBlock seen.receiving octets).fills = some message.1 →
          Clear seen heard message.1)) :
    ∃ after message, before.afterStep limits hpack octets
          (nextStep maxBlock before.receiving octets) = some (after, rest, message) ∧
      arrived = notHanded handed message ∧
      uploading.Behind limits hpack handed after next rest ∧
      before.waiting limits hpack octets = message.toList ++ after.waiting limits hpack rest ∧
      uploading.Hears limits hpack c handed uploads after rest bodies heard' := by
  obtain ⟨after, message, isStep, isArrived, behind', waiting⟩ := behind.step maxBlock step
  have grows := Reading.afterStep_grows maxBlock isStep
  obtain ⟨others, arrival⟩ := Reading.afterStep_elsewhere maxBlock isStep
  have sameReceiving : before.receiving = seen.receiving := by rw [behind.isHanded.same]
  rw [sameReceiving] at others arrival
  have serverAfter : after.state.server = before.state.server := by
    rw [← behind'.behind.server, behind.behind.server]
  have serverSeen : seen.state.server = before.state.server := by rw [behind.isHanded.same]
  -- A message that the server hears of now.
  have isNow : ∀ one ∈ arrived.toList, message = some one ∧ handed one.1 = none := by
    intro one mem
    rw [isArrived] at mem
    unfold notHanded at mem
    rw [Option.mem_toList] at mem
    obtain ⟨isMessage, isNone⟩ := Option.filter_eq_some_iff.1 mem
    exact ⟨isMessage, by simpa using isNone⟩
  have stays : ∀ stream method, before.state.client.requests stream = some (.ended method) →
      ¬ before.state.client.Idle stream →
      after.state.client.requests stream = some (.ended method) :=
    fun stream method isEnded opened => grows.requests stream _ opened isEnded trivial
  refine ⟨after, message, isStep, isArrived, behind', waiting, ⟨fun one mem => h.waiting one ?_,
    fun stream why mem => ?_, fun stream request mem notStandIn => ?_,
    fun stream request mem isStandIn => ?_⟩⟩
  · rw [waiting]; exact List.mem_append_right _ mem
  · rcases sub _ mem with now | ⟨old, -⟩
    · obtain ⟨isMessage, isNone⟩ := isNow _ now
      exact ⟨isNone, h.waiting _ (by rw [waiting, isMessage]; exact List.mem_cons_self)⟩
    · exact h.refused stream why (Step.still_sub _ _ _ old)
  · rcases sub _ mem with now | ⟨old, -⟩
    · obtain ⟨isMessage, -⟩ := isNow _ now
      exact ⟨h.waiting _ (by rw [waiting, isMessage]; exact List.mem_cons_self),
        ⟨_, ((arrival stream _ isMessage).2.1 request rfl).2.1⟩,
        ((arrival stream _ isMessage).2.1 request rfl).2.2⟩
    · obtain ⟨event, ⟨method, isEnded⟩, opened⟩ :=
        h.complete stream request (Step.still_sub _ _ _ old) notStandIn
      exact ⟨event, ⟨method, stays stream method isEnded opened⟩, grows.not_idle opened⟩
  · rcases sub _ mem with now | ⟨old, clear⟩
    · obtain ⟨isMessage, -⟩ := isNow _ now
      exact absurd isStandIn ((arrival stream _ isMessage).2.1 request rfl).1
    · have isHeard := Step.still_sub _ _ _ old
      obtain ⟨body, isBody, isRequest, isHanded, holds⟩ := h.holds stream request isHeard isStandIn
      have opened := behind.isHanded.client.opened stream _ isHanded
      refine ⟨body, isBody, isRequest, isHanded, fun isWhole => ?_, fun notWhole none => ?_,
        fun notWhole some => ?_⟩
      · obtain ⟨⟨method, isEnded⟩, event⟩ := holds.whole isWhole
        exact ⟨⟨method, stays stream method isEnded opened⟩, event⟩
      · rw [serverAfter] at none
        obtain ⟨fields, isStarted, begins⟩ := holds.arriving notWhole none
        refine ⟨fields, ?_, begins⟩
        rw [others stream (fun fills => ?_) fun cuts => ?_]
        · exact isStarted
        · rcases clear fills ⟨request, isHeard, isStandIn⟩ with some | ⟨other, mem', notStandIn⟩
          · rw [serverSeen] at some; exact some none
          · obtain ⟨-, ⟨method, isEnded⟩, -⟩ := h.complete stream other mem' notStandIn
            rw [isStarted] at isEnded; cases isEnded
        · unfold Step.still at old
          rw [cuts] at old
          simpa using (List.mem_filter.1 old).2
      · rw [serverAfter] at some
        exact holds.answered notWhole some

theorem _root_.Wandler.Request.Begins.trans {first second third : Request} (h : first.Begins second)
    (h' : second.Begins third) : first.Begins third := by
  obtain ⟨same, more⟩ := h
  obtain ⟨same', more'⟩ := h'
  refine ⟨?_, more.trans more'⟩
  rw [← same', ← same]

/-- What had arrived of a request is the beginning of what has arrived now. -/
theorem _root_.Wandler.MayArriveAll.arrivedIn {new : List UploadEvent} {i : ReqId} :
    ∀ {uploads : List UploadEvent} {r : Request}, MayArriveAll uploads new →
      Wandler.arrivedIn uploads i = some r →
      ∃ r', Wandler.arrivedIn (uploads ++ new) i = some r' ∧ r.Begins r' := by
  induction new with
  | nil =>
    intro uploads r _ found
    exact ⟨r, by rwa [List.append_nil], rfl, List.prefix_rfl⟩
  | cons e new ih =>
    intro uploads r arrive found
    obtain ⟨first, rest⟩ := arrive
    have one : ∃ r', Wandler.arrivedIn (uploads ++ [e]) i = some r' ∧ r.Begins r' := by
      rw [arrivedIn_append]
      unfold MayArrive at first
      split at first
      · exact ⟨r, by rw [found]; rfl, rfl, List.prefix_rfl⟩
      · next j r' =>
        by_cases is : j = i
        · subst is
          exact ⟨r', by simp [Wandler.arrivedIn], first.2 r found⟩
        · exact ⟨r, by rw [found]; simp [Wandler.arrivedIn, is], rfl, List.prefix_rfl⟩
      · exact ⟨r, by rw [found]; rfl, rfl, List.prefix_rfl⟩
      · exact first.elim
    obtain ⟨r', found', begins⟩ := one
    obtain ⟨last, isLast, begins'⟩ := ih rest found'
    exact ⟨last, by rw [List.append_cons]; exact isLast, begins.trans begins'⟩

/-- Octets of the client arrive, and add the events `new`. -/
theorem Uploading.Hears.receive
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard)
    (behind : uploading.Behind limits hpack handed before seen octets) (c' : Conn) (more : Bytes)
    (arrive : MayArriveAll uploads (uploading.step limits hpack c (.recv c' more)).2) :
    (uploading.step limits hpack c (.recv c' more)).1.Hears limits hpack c handed
        (uploads ++ (uploading.step limits hpack c (.recv c' more)).2) before (octets ++ more) bodies
        heard ∧
      ∃ new, before.waiting limits hpack (octets ++ more) = before.waiting limits hpack octets ++ new ∧
        streamIn (uploading.step limits hpack c (.recv c' more)).2 =
          (new.map (arrivedEvent c)).map .whole := by
  obtain ⟨-, waiting⟩ := behind.behind.receive more
  have events : streamIn (uploading.step limits hpack c (.recv c' more)).2 =
      ((uploading.reading.receive limits hpack more).2.map (arrivedEvent c)).map .whole :=
    streamIn_receiveUploads c uploading.reading more
  have mono : ∀ e ∈ wholeOf (streamIn uploads), e ∈ wholeOf (streamIn
      (uploads ++ (uploading.step limits hpack c (.recv c' more)).2)) := fun e mem => by
    rw [streamIn_append, wholeOf_append]; exact List.mem_append_left _ mem
  refine ⟨⟨fun message mem => ?_, fun stream why mem => ?_, fun stream request mem notStandIn => ?_,
    fun stream request mem isStandIn => ?_⟩, _, waiting, events⟩
  · rw [waiting] at mem
    rcases List.mem_append.1 mem with old | now
    · exact mono _ (h.waiting message old)
    · rw [streamIn_append, wholeOf_append, events]
      refine List.mem_append_right _ ?_
      rw [wholeOf_whole]
      exact List.mem_map_of_mem now
  · exact ⟨(h.refused stream why mem).1, mono _ (h.refused stream why mem).2⟩
  · obtain ⟨event, isEnded⟩ := h.complete stream request mem notStandIn
    exact ⟨mono _ event, isEnded⟩
  · obtain ⟨body, isBody, isRequest, isHanded, holds⟩ := h.holds stream request mem isStandIn
    refine ⟨body, isBody, isRequest, isHanded,
      fun isWhole => ⟨(holds.whole isWhole).1, mono _ (holds.whole isWhole).2⟩, holds.arriving,
      fun notWhole some => ?_⟩
    obtain ⟨isEarly, r, isArrived, begins⟩ := holds.answered notWhole some
    obtain ⟨r', isArrived', begins'⟩ := arrive.arrivedIn isArrived
    exact ⟨isEarly, r', isArrived', begins.trans begins'⟩

/-! ## What a write does -/

/-- The part that begins a response, or ends it. -/
def Part.Opens : Part → Prop
  | .data _ => False
  | _ => True

/-- After a piece of the server, a response that had begun has begun, and so has one of which a part is
shown. If it begins with this piece, the piece shows its head or its end. -/
theorem Sends.begun {state : State hpack.Table} {piece : Piece} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)} (sends : Sends hpack state piece server parts) (stream : Nat) :
    (state.server.responses stream ≠ .none ∨ stream ∈ parts.map (·.1) →
        server.responses stream ≠ .none) ∧
      (server.responses stream ≠ .none → state.server.responses stream ≠ .none ∨
        ∃ part, (stream, part) ∈ parts ∧ part.Opens) := by
  have set : ∀ {other : Nat} {after : ResponseState} {parts : List (Nat × Part)}, after ≠ .none →
      (∀ part ∈ parts, part.1 = other) →
      (state.server.responses other ≠ .none ∨ ∃ part, (other, part) ∈ parts ∧ part.Opens) →
      (state.server.responses stream ≠ .none ∨ stream ∈ parts.map (·.1) →
        (if stream = other then after else state.server.responses stream) ≠ .none) ∧
      ((if stream = other then after else state.server.responses stream) ≠ .none →
        state.server.responses stream ≠ .none ∨ ∃ part, (stream, part) ∈ parts ∧ part.Opens) := by
    intro other after parts some all opens
    by_cases is : stream = other
    · subst is
      exact ⟨fun _ => by rw [ite_eq_left rfl]; exact some, fun _ => opens⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [ite_eq_right is]
        refine h.resolve_right fun mem => is ?_
        obtain ⟨part, isPart, same⟩ := List.mem_map.1 mem
        rw [← same]; exact all part isPart
      · rw [ite_eq_right is] at h; exact .inl h
  cases sends with
  | responseHead =>
    exact set nofun (by simp) (.inr ⟨_, List.mem_cons_self, trivial⟩)
  | responseWithoutContent =>
    exact set nofun (by simp) (.inr ⟨_, List.mem_cons_self, trivial⟩)
  | content _ _ isStarted =>
    exact set nofun (fun part mem => by
      unfold dataPart at mem
      split at mem
      · cases mem
      · cases List.mem_singleton.1 mem; rfl) (.inl (by rw [isStarted]; exact nofun))
  | lastContent =>
    refine set nofun (fun part mem => ?_) (.inr ⟨_, List.mem_append_right _ List.mem_cons_self, trivial⟩)
    rcases List.mem_append.1 mem with mem | mem
    · unfold dataPart at mem
      split at mem
      · cases mem
      · cases List.mem_singleton.1 mem; rfl
    · cases List.mem_singleton.1 mem; rfl
  | _ => exact ⟨fun h => h.resolve_right (by simp), .inl⟩

theorem MaySendAll.begun {state : State hpack.Table} {out : Bytes}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack state out server parts) (stream : Nat) :
    (state.server.responses stream ≠ .none ∨ stream ∈ parts.map (·.1) →
        server.responses stream ≠ .none) ∧
      (server.responses stream ≠ .none → state.server.responses stream ≠ .none ∨
        ∃ part, (stream, part) ∈ parts ∧ part.Opens) := by
  induction maySend with
  | nothing => exact ⟨fun h => h.resolve_right (by simp), .inl⟩
  | @piece state piece octets more server last parts others encodes sends rest ih =>
    obtain ⟨now, opens⟩ := sends.begun stream
    refine ⟨fun h => ih.1 ?_, fun h => ?_⟩
    · rw [List.map_append, List.mem_append] at h
      rcases h with h | h | h
      · exact .inl (now (.inl h))
      · exact .inl (now (.inr h))
      · exact .inr h
    · rcases ih.2 h with h | ⟨part, mem, isOpen⟩
      · rcases opens h with h | ⟨part, mem, isOpen⟩
        · exact .inl h
        · exact .inr ⟨part, List.mem_append_left _ mem, isOpen⟩
      · exact .inr ⟨part, List.mem_append_right _ mem, isOpen⟩

/-- A write that shows nothing of a response keeps a stream clear. -/
theorem Clear.withServer {seen : Reading hpack.Table}
    {heard : List (Nat × Except Refusal Request)} {stream : Nat} (clear : Clear seen heard stream)
    {out : Bytes} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack seen.state out server parts) :
    Clear (seen.withServer server) heard stream := fun standsIn =>
  (clear standsIn).imp (fun begun => (maySend.begun stream).1 (.inl begun)) id

/-- An answer that is early stays early, and it is early if it begins while the request is arriving. -/
theorem partEvents_begins (c : Conn) (client : ClientSide Table) (stream : Nat)
    (parts : List (Nat × Part)) : ∀ early : Nat → Option Seen,
      (early stream ≠ none ∨ client.isArriving stream = true ∧
        ∃ part, (stream, part) ∈ parts ∧ part.Opens) →
      (partEvents c client early parts).1 stream ≠ none := by
  induction parts with
  | nil => exact fun early h => h.elim id fun ⟨_, _, mem, _⟩ => by cases mem
  | cons part parts ih =>
    intro early h
    obtain ⟨its, part⟩ := part
    by_cases goes : (client.isArriving its || (early its).isSome) = true
    · rw [partEvents_early _ _ _ goes]
      refine ih _ ?_
      by_cases is : stream = its
      · subst is
        rw [ite_eq_left rfl]
        rcases h with isEarly | ⟨arriving, its, mem, opens⟩
        · refine .inl ?_
          cases left : early stream with
          | none => exact absurd left isEarly
          | some => cases part <;> exact nofun
        · rcases List.mem_cons.1 mem with same | mem
          · cases same
            cases part with
            | data => exact opens.elim
            | _ => exact .inl nofun
          · exact .inr ⟨arriving, its, mem, opens⟩
      · rw [ite_eq_right is]
        refine h.imp id fun ⟨arriving, other, mem, opens⟩ => ⟨arriving, other, ?_, opens⟩
        exact (List.mem_cons.1 mem).resolve_left fun same => is (by cases same; rfl)
    · rw [partEvents_whole _ _ _ goes]
      refine ih _ (h.imp id fun ⟨arriving, other, mem, opens⟩ => ⟨arriving, other, ?_, opens⟩)
      exact (List.mem_cons.1 mem).resolve_left fun same => goes (by cases same; rw [arriving]; rfl)

/-- The server may begin to answer a message that it has heard of, if it has read all whole frames that
have arrived. This is the condition `able` of `Uploading.Behind.send`. -/
theorem Uploading.Hears.able
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard)
    (sameServer : seen.state.server = before.state.server) {answer : Option Answer}
    {parts : List (Nat × Part)}
    (answers : Answers c heard seen.state.server.responses parts answer)
    (all : ∀ one, answer = some one → ∀ part ∈ parts, part.1 = one.stream)
    (late : Late octets heard seen.state.server.responses answer) :
    ∀ stream method, handed stream = some method → stream ∈ parts.map (·.1) →
      before.state.server.responses stream = .none →
      (rawFrames octets).1 = [] ∧
        ∀ request, before.state.client.requests stream = some request → request.Answerable := by
  intro stream method isHanded mem isNone
  cases answer with
  | none => rw [show parts = [] from answers] at mem; cases mem
  | some one =>
    obtain ⟨part, isPart, rfl⟩ := List.mem_map.1 mem
    obtain ⟨isHeard, -, -, -⟩ := answers
    have isOne := all one rfl part isPart
    rw [← isOne] at isHeard
    refine ⟨?_, fun request isRequest => ?_⟩
    · rcases late one rfl (by rw [sameServer, ← isOne]; exact isNone) with nil | ⟨why, mem⟩
      · exact nil
      · rw [← isOne] at mem
        rw [(h.refused _ why mem).1] at isHanded
        cases isHanded
    · cases isMessage : one.message with
      | error why =>
        rw [isMessage] at isHeard
        rw [(h.refused _ why isHeard).1] at isHanded
        cases isHanded
      | ok r =>
        rw [isMessage] at isHeard
        have ended : ∀ method, before.state.client.requests part.1 = some (.ended method) →
            request.Answerable := fun method isEnded => by
          rw [isEnded] at isRequest; cases isRequest; trivial
        by_cases isStandIn : r.IsStandIn
        · obtain ⟨body, -, -, -, holds⟩ := h.holds _ r isHeard isStandIn
          cases isWhole : body.whole with
          | true => obtain ⟨⟨method, isEnded⟩, -⟩ := holds.whole isWhole; exact ended method isEnded
          | false =>
            obtain ⟨fields, isStarted, -⟩ := holds.arriving isWhole isNone
            rw [isStarted] at isRequest; cases isRequest; trivial
        · obtain ⟨-, ⟨method, isEnded⟩, -⟩ := h.complete _ r isHeard isStandIn
          exact ended method isEnded

/-- The server sends octets, which show `parts`. -/
theorem Uploading.Hears.send
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard)
    (behind : uploading.Behind limits hpack handed before seen octets)
    (knows : uploading.Knows limits c uploads) {out : Bytes} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)} (maySend : MaySendAll hpack seen.state out server parts)
    (able : ∀ stream method, handed stream = some method → stream ∈ parts.map (·.1) →
      before.state.server.responses stream = .none →
      (rawFrames octets).1 = [] ∧
        ∀ request, before.state.client.requests stream = some request → request.Answerable)
    (less : ((before.answered limits server parts).waiting limits hpack octets).Sublist
      (before.waiting limits hpack octets)) :
    (uploading.shown limits c (uploading.reading.withServer server) parts).1.Hears limits hpack c
      handed (uploads ++ (uploading.shown limits c (uploading.reading.withServer server) parts).2)
      (before.answered limits server parts) octets bodies heard := by
  have serverSeen : seen.state.server = before.state.server := by rw [behind.isHanded.same]
  have mono : ∀ e ∈ wholeOf (streamIn uploads), e ∈ wholeOf (streamIn (uploads ++
      (uploading.shown limits c (uploading.reading.withServer server) parts).2)) := fun e mem => by
    rw [streamIn_append, wholeOf_append]; exact List.mem_append_left _ mem
  have stays : ∀ stream method, before.state.client.requests stream = some (.ended method) →
      (before.answered limits server parts).state.client.requests stream = some (.ended method) := by
    intro stream method isEnded
    unfold Reading.answered ClientSide.answering
    dsimp only
    split
    · exact ClientSide.completed_arrived isEnded trivial
    · exact isEnded
  refine ⟨fun message mem => mono _ (h.waiting message (less.subset mem)), fun stream why mem => ?_,
    fun stream request mem notStandIn => ?_, fun stream request mem isStandIn => ?_⟩
  · exact ⟨(h.refused stream why mem).1, mono _ (h.refused stream why mem).2⟩
  · obtain ⟨event, ⟨method, isEnded⟩, opened⟩ := h.complete stream request mem notStandIn
    exact ⟨mono _ event, ⟨method, stays stream method isEnded⟩, opened⟩
  · obtain ⟨body, isBody, isRequest, isHanded, holds⟩ := h.holds stream request mem isStandIn
    have same : arrivedIn (uploads ++ (uploading.shown limits c
        (uploading.reading.withServer server) parts).2) ⟨c, stream⟩ =
          arrivedIn uploads ⟨c, stream⟩ := by
      rw [arrivedIn_append]
      unfold Uploading.shown
      dsimp only
      rw [arrivedIn_partEvents, Option.none_or]
    refine ⟨body, isBody, isRequest, isHanded, fun isWhole => ?_, fun notWhole isNone => ?_,
      fun notWhole goesOn => ?_⟩
    · obtain ⟨⟨method, isEnded⟩, event⟩ := holds.whole isWhole
      exact ⟨⟨method, stays stream method isEnded⟩, mono _ event⟩
    · have isNone : server.responses stream = .none := isNone
      have noPart : ¬ (seen.state.server.responses stream ≠ .none ∨ stream ∈ parts.map (·.1)) :=
        fun goesOn => (maySend.begun stream).1 goesOn isNone
      have wasNone : before.state.server.responses stream = .none := by
        rw [← serverSeen]
        exact Classical.byContradiction fun some => noPart (.inl some)
      obtain ⟨fields, isStarted, begins⟩ := holds.arriving notWhole wasNone
      refine ⟨fields, ?_, begins⟩
      exact (ite_eq_right fun mem => noPart (.inr mem)).trans isStarted
    · rw [same]
      rcases (maySend.begun stream).2 goesOn with begun | ⟨part, isPart, opens⟩
      · rw [serverSeen] at begun
        obtain ⟨isEarly, arrived⟩ := holds.answered notWhole begun
        exact ⟨partEvents_begins c _ stream parts _ (.inl isEarly), arrived⟩
      · by_cases isNone : before.state.server.responses stream = .none
        · obtain ⟨fields, isStarted, begins⟩ := holds.arriving notWhole isNone
          obtain ⟨nil, -⟩ := able stream _ isHanded (List.mem_map.2 ⟨_, isPart, rfl⟩) isNone
          have now : uploading.reading.state.client.requests stream =
              some (.started fields body.arrived) := by
            obtain ⟨received, isNow, -⟩ := behind.behind.reads
            rw [isNow, Reading.readAll_of_none _ nil]
            exact isStarted
          refine ⟨partEvents_begins c _ stream parts _ (.inr ⟨?_, part, isPart, opens⟩), body.far, ?_,
            rfl, List.prefix_rfl⟩
          · unfold ClientSide.isArriving; rw [now]
          · rw [knows.arriving stream fields _ now]; exact beginning_iff.2 begins
        · obtain ⟨isEarly, arrived⟩ := holds.answered notWhole isNone
          exact ⟨partEvents_begins c _ stream parts _ (.inl isEarly), arrived⟩

/-! ## A body that arrives -/

/-- The messages of the other streams. -/
def without (heard : List (Nat × Except Refusal Request)) (stream : Nat) :
    List (Nat × Except Refusal Request) :=
  heard.filter fun message => message.1 ≠ stream

theorem mem_without {heard : List (Nat × Except Refusal Request)} {stream : Nat}
    {message : Nat × Except Refusal Request} :
    message ∈ without heard stream ↔ message ∈ heard ∧ message.1 ≠ stream := by
  unfold without; simp

/-- What is kept of the stream `stream` changes: `handed` and `bodies` there. -/
theorem Uploading.Hears.change
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard) (stream : Nat)
    (method : Option Bytes) (body : Option UploadBody) :
    uploading.Hears limits hpack c (fun other => if other = stream then method else handed other)
      uploads before octets (fun other => if other = stream then body else bodies other)
      (without heard stream) :=
  (h.forget (less := without heard stream) fun message mem => (mem_without.1 mem).1).elsewhere
    (stream := stream) (fun message mem => (mem_without.1 mem).2)
    (fun _ ne => ite_eq_right ne) fun _ ne => ite_eq_right ne

/-- The server hands the request on `stream` to a handler, whose header section is `fields` and of whose
content `content` has arrived. -/
theorem Uploading.Hears.hand
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard)
    (behind : uploading.Behind limits hpack handed before seen octets) {stream : Nat}
    {fields : List Field} {content : Bytes} {r : Request} (opened : ¬ seen.state.client.Idle stream)
    (isStarted : seen.state.client.requests stream = some (.started fields content))
    (begins : Begins limits fields content r) (tag : Nat) :
    uploading.Behind limits hpack (fun other => if other = stream then some r.method else handed other)
        before { seen with state := { seen.state with
          client := seen.state.client.setRequest stream (.ended r.method) } } octets ∧
      uploading.Hears limits hpack c (fun other => if other = stream then some r.method else handed other)
        uploads before octets
        (fun other => if other = stream then some ⟨r, tag, content, false⟩ else bodies other)
        ((stream, .ok (standIn stream r.method tag)) :: without heard stream) := by
  have isNone : handed stream = none := by
    cases is : handed stream with
    | none => rfl
    | some method =>
      rw [behind.isHanded.client.ended stream method is] at isStarted; cases isStarted
  have startedBefore : before.state.client.requests stream = some (.started fields content) := by
    rw [← behind.isHanded.client.others stream isNone]; exact isStarted
  have openedBefore : ¬ before.state.client.Idle stream := by
    intro idle
    refine opened ?_
    rw [behind.isHanded.client.same]; exact idle
  have isBody : r.body = content := by
    obtain ⟨whole, -, rfl⟩ := begins; rfl
  refine ⟨behind.hand openedBefore startedBefore begins, ?_⟩
  refine (h.change stream (some r.method) (some ⟨r, tag, content, false⟩)).hold
    (body := ⟨r, tag, content, false⟩) (ite_eq_left rfl) (ite_eq_left rfl) ⟨nofun, fun _ _ =>
      ⟨fields, startedBefore, ?_⟩, fun _ goesOn => ?_⟩
  · have : UploadBody.far ⟨r, tag, content, false⟩ = r := by
      unfold UploadBody.far; subst isBody; rfl
    rw [this]; exact begins
  · obtain ⟨-, request, isRequest, isArrived⟩ := behind.begun stream goesOn
    rw [startedBefore] at isRequest; cases isRequest; exact isArrived.elim

/-- The server takes the request on `stream` back from its handler. Then it knows of the request what the
client has sent. -/
theorem Uploading.Hears.takeBack
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard)
    (behind : uploading.Behind limits hpack handed before seen octets) {stream : Nat}
    {request : RequestState} (isRequest : before.state.client.requests stream = some request) :
    uploading.Behind limits hpack (fun other => if other = stream then none else handed other)
        before { seen with state := { seen.state with
          client := seen.state.client.setRequest stream request } } octets ∧
      uploading.Hears limits hpack c (fun other => if other = stream then none else handed other)
        uploads before octets (fun other => if other = stream then none else bodies other)
        (without heard stream) :=
  ⟨behind.takeBack isRequest, h.change stream none none⟩

/-- The next frame goes on with the body of the request on `stream`, which a handler reads and to which the
server has not begun to answer. -/
theorem Uploading.Hears.advance
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard)
    (behind : uploading.Behind limits hpack handed before seen octets) (maxBlock : Nat)
    {next : Reading hpack.Table} {rest : Bytes} {arrived : Option (Nat × Except Refusal Request)}
    (step : seen.afterStep limits hpack octets (nextStep maxBlock seen.receiving octets) =
      some (next, rest, arrived)) {stream : Nat}
    (fills : (nextStep maxBlock seen.receiving octets).fills = some stream) {request : Request}
    (isHeard : (stream, .ok request) ∈ heard) (isStandIn : request.IsStandIn) :
    ∃ after message, before.afterStep limits hpack octets
          (nextStep maxBlock before.receiving octets) = some (after, rest, message) ∧
      (∀ one, message = some one → one.1 = stream) ∧
      arrived = none ∧ uploading.Behind limits hpack handed after next rest ∧
      before.waiting limits hpack octets = message.toList ++ after.waiting limits hpack rest ∧
      uploading.Hears limits hpack c handed uploads after rest bodies (without heard stream) := by
  have sameReceiving : before.receiving = seen.receiving := by rw [behind.isHanded.same]
  obtain ⟨body, isBody, isRequest, isHanded, holds⟩ := h.holds stream request isHeard isStandIn
  have noCut : (nextStep maxBlock seen.receiving octets).cuts = none := by
    generalize nextStep maxBlock seen.receiving octets = its at fills
    unfold Step.fills at fills
    split at fills
    · rfl
    · rfl
    · cases fills
  obtain ⟨after, message, isStep, isArrived, behind', waiting, hears⟩ :=
    h.step behind maxBlock step (heard' := without heard stream) fun one mem =>
      .inr ⟨by rw [Step.still_of_none noCut]; exact (mem_without.1 mem).1, fun is => by
        rw [fills] at is; cases is; exact absurd rfl (mem_without.1 mem).2⟩
  have onStream : ∀ one, message = some one → one.1 = stream := by
    rintro ⟨its, m⟩ isMessage
    have := ((Reading.afterStep_elsewhere maxBlock isStep).2 its m isMessage).1
    rw [sameReceiving, fills] at this
    cases this; rfl
  refine ⟨after, message, isStep, onStream, ?_, behind', waiting, hears⟩
  rw [isArrived]
  cases message with
  | none => rfl
  | some one =>
    have := onStream one rfl
    unfold notHanded
    rw [Option.filter_some, this, isHanded]; rfl

/-- More of the body is there, and the server has not begun to answer. -/
theorem Uploading.Hears.goOn
    (h : uploading.Hears limits hpack c handed uploads before octets bodies heard) {stream : Nat}
    {body : UploadBody} (isHanded : handed stream = some body.request.method)
    (absent : ∀ message ∈ heard, message.1 ≠ stream)
    (holds : uploading.Holds limits c uploads before stream body) :
    uploading.Hears limits hpack c handed uploads before octets
      (fun other => if other = stream then some body else bodies other)
      ((stream, .ok (body.standIn stream)) :: heard) :=
  (h.elsewhere (handed' := handed) absent (fun _ _ => rfl)
    (bodies' := fun other => if other = stream then some body else bodies other)
    fun _ ne => ite_eq_right ne).hold (ite_eq_left rfl) isHanded holds

end Wandler.H2
