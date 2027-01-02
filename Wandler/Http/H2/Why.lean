/-
The reason that a server gives for a refusal in HTTP/2 is right.

`Arrives.why` says it of one message, and `h2Of_why` of a connection. They are what
`parseRequest_why` (`Wandler/Http/Agree.lean`) says for HTTP/1.1.

`h2Of_why` compares how two servers with different limits read the same octets. The two client's
sides are the same but for the requests and for the streams whose client may wait for 100 Continue
(`Agree`), and for each stream the two requests are the same until one of the servers refuses
(`StreamWhy`).
-/
module

public import Wandler.Http.H2.HistoryFacts

@[expose] public section

namespace Wandler.H2

variable {Table : Type} {limits larger : Limits} {hpack : Compression}

/-- A server with the limits `larger` does not have the reason `why` of one with the limits `limits`
to refuse a message of HTTP/2: the reason is a limit, and `larger` has a larger one. HTTP/2 has no
chunked bodies, so `Limits.overhead` is not among them, as it is in `Refusal.LiftedBy`. -/
def LiftedBy (limits larger : Limits) : Refusal → Prop
  | .malformed => False
  | .headTooLong => limits.head < larger.head
  | .bodyTooLong => limits.body < larger.body

theorem LiftedBy.refusal {why : Refusal} (h : LiftedBy limits larger why) :
    why.LiftedBy limits larger := by
  cases why with
  | malformed => exact h
  | headTooLong => exact h
  | bodyTooLong => exact .inl h

/-- The reason for a refusal is right. `fields` and `content` are a message that has ended. If the
reason is `.malformed`, the message is no request that a server with any limits serves. If it is a
limit, then only servers with a larger one serve it. -/
theorem Arrives.why {fields : List Field} {content : Bytes} {request : Request} {why : Refusal}
    (refused : Arrives limits fields content (.error why))
    (isRequest : IsRequest fields content request) (supported : Supported larger fields request) :
    LiftedBy limits larger why := by
  have body := supported.body
  rw [isRequest.body_eq] at body
  match why, refused with
  | .headTooLong, long => exact Nat.lt_of_lt_of_le long supported.head
  | .bodyTooLong, ⟨_, long⟩ => exact Nat.lt_of_lt_of_le long body
  | .malformed, ⟨fits, fitsBody, noRequest⟩ =>
    exact noRequest request ⟨isRequest, fits, supported.scheme, supported.host, supported.length, by
      rwa [isRequest.body_eq]⟩

/-! ## One stream, as two servers read it -/

/-- What two servers make of a message, where `none` is that it goes on: the same, or the first one
refuses it because of a limit that is larger for the second, or the second one refuses it. -/
def Verdicts (limits larger : Limits) (verdict verdict' : Option (Except Refusal Request)) : Prop :=
  verdict = verdict' ∨ (∃ why, verdict = some (.error why) ∧ LiftedBy limits larger why) ∨
    ∃ why, verdict' = some (.error why)

theorem verdicts_arrival (fields : List Field) (content : Bytes) :
    Verdicts limits larger (some (arrival limits fields content))
      (some (arrival larger fields content)) := by
  have first : Arrives limits fields content (arrival limits fields content) := arrives_iff.2 rfl
  have second : Arrives larger fields content (arrival larger fields content) := arrives_iff.2 rfl
  cases one : arrival limits fields content with
  | ok request =>
    cases two : arrival larger fields content with
    | ok request' =>
      rw [one] at first
      rw [two] at second
      rw [first.1.unique second.1]
      exact .inl rfl
    | error why => exact .inr (.inr ⟨why, rfl⟩)
  | error why =>
    cases two : arrival larger fields content with
    | ok request =>
      rw [one] at first
      rw [two] at second
      exact .inr (.inl ⟨why, rfl, first.why second.1 second.2⟩)
    | error why' => exact .inr (.inr ⟨why', rfl⟩)

/-- What two servers make of a part of a message with the size `size`, where the limits are `limit`
and `limit'`. -/
theorem verdicts_limit {size limit limit' : Nat} {why : Refusal}
    (lifted : limit < limit' → LiftedBy limits larger why) :
    Verdicts limits larger (if limit < size then some (.error why) else none)
      (if limit' < size then some (.error why) else none) := by
  by_cases long' : limit' < size
  · exact .inr (.inr ⟨why, ite_eq_left long'⟩)
  · by_cases long : limit < size
    · exact .inr (.inl ⟨why, ite_eq_left long,
        lifted (Nat.lt_of_lt_of_le long (Nat.not_lt.1 long'))⟩)
    · rw [ite_eq_right long, ite_eq_right long']
      exact .inl rfl

/-- What two servers make of a message that ends with the trailer section `trailer`, where they make
`arrived` and `arrived'` of it without one. -/
theorem verdicts_withTrailer (trailer : List Field) {arrived arrived' : Except Refusal Request}
    (verdicts : Verdicts limits larger (some arrived) (some arrived')) :
    Verdicts limits larger (some (withTrailer limits trailer arrived))
      (some (withTrailer larger trailer arrived')) := by
  unfold withTrailer
  by_cases long' : larger.head < Hpack.listSize trailer
  · rw [ite_eq_left long']
    exact .inr (.inr ⟨_, rfl⟩)
  rw [ite_eq_right long']
  by_cases long : limits.head < Hpack.listSize trailer
  · rw [ite_eq_left long]
    exact .inr (.inl ⟨_, rfl, Nat.lt_of_lt_of_le long (Nat.not_lt.1 long')⟩)
  rw [ite_eq_right long]
  split
  · exact verdicts
  · exact .inl rfl

/-- What two servers know of a stream: the states of its request, for which reasons the first one
has refused it (`refused`), and whether the second one has got a request from it (`served`). -/
inductive StreamWhy (limits larger : Limits) :
    (state state' : Option RequestState) → (refused : Refusal → Prop) → (served : Prop) → Prop
  /-- Neither has got the message. -/
  | open {state : Option RequestState} {refused : Refusal → Prop} {served : Prop} :
      (∀ why, ¬ refused why) → ¬ served →
      StreamWhy limits larger state state refused served
  /-- Both have read the message as the same. -/
  | same {state : RequestState} {refused : Refusal → Prop} {served : Prop} :
      (∀ fields content, state ≠ .started fields content) →
      ((∃ why, refused why) → ¬ served) →
      StreamWhy limits larger (some state) (some state) refused served
  /-- The first one has refused the message, because of a limit that is larger for the second. -/
  | first {state : RequestState} {refused : Refusal → Prop} {served : Prop} :
      (∀ why, refused why → LiftedBy limits larger why) →
      StreamWhy limits larger (some .refused) (some state) refused served
  /-- The second one has refused the message. -/
  | second {state : RequestState} {refused : Refusal → Prop} {served : Prop} :
      ¬ served → StreamWhy limits larger (some state) (some .refused) refused served

theorem StreamWhy.why {state state' : Option RequestState} {refused : Refusal → Prop}
    {served : Prop} (h : StreamWhy limits larger state state' refused served) {why : Refusal}
    (isRefused : refused why) (isServed : served) : LiftedBy limits larger why := by
  cases h with
  | «open» notRefused => exact absurd isRefused (notRefused why)
  | same _ not => exact absurd isServed (not ⟨why, isRefused⟩)
  | first lifted => exact lifted why isRefused
  | second notServed => exact absurd isServed notServed

/-- The requests that have arrived on a connection, and the reasons of refusals. -/
abbrev Arrivals := List (Nat × Except Refusal Request)

/-- `StreamWhy` for the stream `stream` of a connection, where `arrived` is what has arrived by the
first server, and `arrived'` by the second. -/
abbrev StreamAgrees (limits larger : Limits) (stream : Nat) (state state' : Option RequestState)
    (arrived arrived' : Arrivals) : Prop :=
  StreamWhy limits larger state state' (fun why => (stream, .error why) ∈ arrived)
    (∃ request, (stream, .ok request) ∈ arrived')

/-- The state of a stream after a verdict on its message. -/
def after (goesOn : RequestState) : Option (Except Refusal Request) → RequestState
  | none => goesOn
  | some result => .arrived result

/-- What arrives with a verdict, if the server still answers the stream. -/
def heard (server : ServerSide Table) (stream : Nat) :
    Option (Except Refusal Request) → Option (Nat × Except Refusal Request)
  | none => none
  | some result => server.hears stream result

theorem mem_heard {server : ServerSide Table} {stream : Nat}
    {verdict : Option (Except Refusal Request)} {arrival : Nat × Except Refusal Request}
    (mem : arrival ∈ (heard server stream verdict).toList) :
    arrival.1 = stream ∧ verdict = some arrival.2 := by
  cases verdict with
  | none => cases mem
  | some result =>
    simp only [heard, ServerSide.hears] at mem
    split at mem
    · cases mem
    · rw [Option.toList_some, List.mem_singleton] at mem
      subst mem
      exact ⟨rfl, rfl⟩

/-- A message of which neither server has got anything gets a verdict from both. -/
theorem StreamAgrees.verdict {stream : Nat} {goesOn : RequestState} {arrived arrived' : Arrivals}
    {verdict verdict' : Option (Except Refusal Request)} {server server' : ServerSide Table}
    (notRefused : ∀ why, (stream, .error why) ∉ arrived)
    (notServed : ∀ request, (stream, .ok request) ∉ arrived')
    (verdicts : Verdicts limits larger verdict verdict') :
    StreamAgrees limits larger stream (some (after goesOn verdict)) (some (after goesOn verdict'))
      (arrived ++ (heard server stream verdict).toList)
      (arrived' ++ (heard server' stream verdict').toList) := by
  have refused : ∀ {why}, (stream, .error why) ∈ arrived ++ (heard server stream verdict).toList →
      verdict = some (.error why) := fun mem =>
    (mem_heard ((List.mem_append.1 mem).resolve_left (notRefused _))).2
  have served : ∀ {request},
      (stream, .ok request) ∈ arrived' ++ (heard server' stream verdict').toList →
      verdict' = some (.ok request) := fun mem =>
    (mem_heard ((List.mem_append.1 mem).resolve_left (notServed _))).2
  rcases verdicts with rfl | ⟨why, rfl, lifted⟩ | ⟨why, rfl⟩
  · cases verdict with
    | none =>
      exact .open (fun why mem => by cases refused mem) fun ⟨request, mem⟩ => by cases served mem
    | some result =>
      refine .same (fun fields content => by cases result <;> exact nofun) ?_
      rintro ⟨why, isRefused⟩ ⟨request, isServed⟩
      cases (refused isRefused).symm.trans (served isServed)
  · refine .first fun why' mem => ?_
    cases refused mem
    exact lifted
  · exact .second fun ⟨request, mem⟩ => by cases served mem

/-! ## A connection, as two servers read it -/

/-- What two servers know of a connection that they have read alike. `client` is the client's side
of the first. That of the second is the same but for the requests, `requests'`, and for the streams
whose client may wait for 100 Continue (`ClientSide.expecting`), and for the streams whose message
the server has refused before it ended (`ClientSide.early`), of which this says nothing. -/
structure Agree (limits larger : Limits) (client : ClientSide Table)
    (requests' : Nat → Option RequestState) (arrived arrived' : Arrivals) : Prop where
  /-- 5.1.1: the client has opened every stream that has a request. -/
  opened : ∀ stream, client.lastStream < stream →
    client.requests stream = none ∧ requests' stream = none
  streams : ∀ stream, StreamAgrees limits larger stream (client.requests stream)
    (requests' stream) arrived arrived'

/-- A step that changes one stream at most. -/
theorem Agree.change {client next : ClientSide Table} {requests' next' : Nat → Option RequestState}
    {arrived arrived' : Arrivals} {new new' : Option (Nat × Except Refusal Request)}
    (old : Agree limits larger client requests' arrived arrived') (stream : Nat)
    (last : client.lastStream ≤ next.lastStream) (isOpen : stream ≤ next.lastStream)
    (others : ∀ other, other ≠ stream →
      next.requests other = client.requests other ∧ next' other = requests' other)
    (only : ∀ arrival ∈ new.toList, arrival.1 = stream)
    (only' : ∀ arrival ∈ new'.toList, arrival.1 = stream)
    (here : StreamAgrees limits larger stream (next.requests stream) (next' stream)
      (arrived ++ new.toList) (arrived' ++ new'.toList)) :
    Agree limits larger next next' (arrived ++ new.toList) (arrived' ++ new'.toList) where
  opened other above := by
    have differs : other ≠ stream := fun same => absurd (same ▸ above) (Nat.not_lt.2 isOpen)
    rw [(others other differs).1, (others other differs).2]
    exact old.opened other (Nat.lt_of_le_of_lt last above)
  streams other := by
    by_cases same : other = stream
    · exact same ▸ here
    · rw [(others other same).1, (others other same).2]
      have refused : ∀ why, (other, .error why) ∈ arrived ++ new.toList ↔
          (other, .error why) ∈ arrived := fun why => by
        rw [List.mem_append]
        exact ⟨fun mem => mem.resolve_right fun isNew => same (only _ isNew), .inl⟩
      have served : ∀ request, (other, .ok request) ∈ arrived' ++ new'.toList ↔
          (other, .ok request) ∈ arrived' := fun request => by
        rw [List.mem_append]
        exact ⟨fun mem => mem.resolve_right fun isNew => same (only' _ isNew), .inl⟩
      have before := old.streams other
      unfold StreamAgrees at before ⊢
      simp only [refused, served]
      exact before

/-- A step that changes no request. -/
theorem Agree.quiet {client next : ClientSide Table} {requests' : Nat → Option RequestState}
    {arrived arrived' : Arrivals} (old : Agree limits larger client requests' arrived arrived')
    (last : next.lastStream = client.lastStream) (requests : next.requests = client.requests) :
    Agree limits larger next requests' (arrived ++ (none : Option (Nat × _)).toList)
      (arrived' ++ (none : Option (Nat × _)).toList) := by
  rw [Option.toList_none, List.append_nil, List.append_nil]
  exact ⟨fun stream above => requests ▸ old.opened stream (last ▸ above),
    fun stream => requests ▸ old.streams stream⟩

/-- What a piece does by two servers that have read the connection alike so far: it is a connection
error for both or for none, and they still agree. -/
def Agreed (limits larger : Limits) (arrived arrived' : Arrivals) :
    Outcome Table → Outcome Table → Prop
  | .error _, .error _ => True
  | .next client new, .next client' new' =>
    client' = { client with
        requests := client'.requests, expecting := client'.expecting, early := client'.early } ∧
      Agree limits larger client client'.requests (arrived ++ new.toList)
        (arrived' ++ new'.toList)
  | _, _ => False

/-- The message of a stream that both servers have read alike and that has not ended gets a verdict
from both. `next` is the client's side but for the request of the stream. -/
theorem Agree.verdict {client next : ClientSide Table} {requests' : Nat → Option RequestState}
    {expecting' early early' : List Nat}
    {arrived arrived' : Arrivals} (old : Agree limits larger client requests' arrived arrived')
    {stream : Nat} {goesOn : RequestState} {verdict verdict' : Option (Except Refusal Request)}
    {server server' : ServerSide Table} (last : client.lastStream ≤ next.lastStream)
    (isOpen : stream ≤ next.lastStream) (requests : next.requests = client.requests)
    (notRefused : ∀ why, (stream, .error why) ∉ arrived)
    (notServed : ∀ request, (stream, .ok request) ∉ arrived')
    (verdicts : Verdicts limits larger verdict verdict') :
    Agreed limits larger arrived arrived'
      (.next ({ next with early }.setRequest stream (after goesOn verdict))
        (heard server stream verdict))
      (.next
        ({ next with
            requests := requests', expecting := expecting', early := early' }.setRequest stream
          (after goesOn verdict'))
        (heard server' stream verdict')) := by
  refine ⟨rfl, old.change stream last isOpen (fun other differs => ?_)
    (fun _ mem => (mem_heard mem).1) (fun _ mem => (mem_heard mem).1) ?_⟩
  · simp only [ClientSide.setRequest, differs, ↓reduceIte, requests, and_self]
  · simp only [ClientSide.setRequest, ↓reduceIte]
    exact .verdict notRefused notServed verdicts

/-- Neither server has got anything of a stream that is open for both. -/
theorem StreamWhy.fresh {state state' : Option RequestState} {refused : Refusal → Prop}
    {served : Prop} (h : StreamWhy limits larger state state' refused served)
    (isOpen : ∀ request, state = some request → ∃ fields content, request = .started fields content)
    (isOpen' : ∀ request, state' = some request →
      ∃ fields content, request = .started fields content) :
    (∀ why, ¬ refused why) ∧ ¬ served := by
  cases h with
  | «open» notRefused notServed => exact ⟨notRefused, notServed⟩
  | same notStarted =>
    obtain ⟨fields, content, started⟩ := isOpen _ rfl
    exact absurd started (notStarted fields content)
  | first => obtain ⟨_, _, started⟩ := isOpen _ rfl; cases started
  | second => obtain ⟨_, _, started⟩ := isOpen' _ rfl; cases started

/-- Two states of a stream of which one has a message that goes on: the other has the same, or its
server has refused the message. -/
theorem StreamWhy.started {state state' : Option RequestState} {refused : Refusal → Prop}
    {served : Prop} (h : StreamWhy limits larger state state' refused served)
    {fields : List Field} {content : Bytes}
    (started : state = some (.started fields content) ∨ state' = some (.started fields content)) :
    (state = state' ∧ (∀ why, ¬ refused why) ∧ ¬ served) ∨
      (state = some .refused ∧ state' = some (.started fields content) ∧
        ∀ why, refused why → LiftedBy limits larger why) ∨
      (state = some (.started fields content) ∧ state' = some .refused ∧ ¬ served) := by
  cases h with
  | «open» notRefused notServed => exact .inl ⟨rfl, notRefused, notServed⟩
  | same notStarted =>
    rcases started with h | h <;> cases h <;> exact absurd rfl (notStarted fields content)
  | first lifted =>
    rcases started with h | h <;> cases h
    exact .inr (.inl ⟨rfl, rfl, lifted⟩)
  | second notServed =>
    rcases started with h | h <;> cases h
    exact .inr (.inr ⟨rfl, rfl, notServed⟩)

/-- A stream that a server has no request for, the other server has none for. -/
theorem StreamWhy.none_iff {state state' : Option RequestState} {refused : Refusal → Prop}
    {served : Prop} (h : StreamWhy limits larger state state' refused served) :
    state = none ↔ state' = none := by
  cases h <;> simp

/-- A piece that goes on with the message of a stream, or ends it, if one of the servers has a
message there. `next` is the client's side but for the request of the stream. A server that has
refused the message does nothing but that. -/
theorem Agree.goesOn {client next : ClientSide Table} {requests' : Nat → Option RequestState}
    {expecting' early' mark mark' : List Nat}
    {arrived arrived' : Arrivals} (old : Agree limits larger client requests' arrived arrived')
    {stream : Nat} {fields : List Field} {content : Bytes} {goesOn : RequestState}
    {verdict verdict' : Option (Except Refusal Request)} {server server' : ServerSide Table}
    (isOpen : ¬ client.lastStream < stream)
    (last : next.lastStream = client.lastStream) (requests : next.requests = client.requests)
    (verdicts : Verdicts limits larger verdict verdict')
    {outcome outcome' : Outcome Table}
    (one : client.requests stream = some (.started fields content) →
      outcome =
        .next ({ next with early := mark }.setRequest stream (after goesOn verdict))
          (heard server stream verdict))
    (oneRefused : client.requests stream = some .refused → outcome = .next next none)
    (two : requests' stream = some (.started fields content) →
      outcome' =
        .next
          ({ next with
              requests := requests', expecting := expecting', early := mark' }.setRequest stream
            (after goesOn verdict'))
          (heard server' stream verdict'))
    (twoRefused : requests' stream = some .refused →
      outcome' =
        .next { next with requests := requests', expecting := expecting', early := early' } none)
    (started : client.requests stream = some (.started fields content) ∨
      requests' stream = some (.started fields content)) :
    Agreed limits larger arrived arrived' outcome outcome' := by
  have opened : stream ≤ next.lastStream := last ▸ Nat.not_lt.1 isOpen
  rcases (old.streams stream).started started with ⟨same, notRefused, notServed⟩ |
    ⟨isRefused, isStarted, lifted⟩ | ⟨isStarted, isRefused, notServed⟩
  · have both : client.requests stream = some (.started fields content) ∧
        requests' stream = some (.started fields content) :=
      started.elim (fun h => ⟨h, same ▸ h⟩) fun h => ⟨same.trans h, h⟩
    rw [one both.1, two both.2]
    exact old.verdict (Nat.le_of_eq last.symm) opened requests notRefused
      (fun request mem => notServed ⟨request, mem⟩) verdicts
  · rw [oneRefused isRefused, two isStarted]
    refine ⟨rfl, old.change stream (Nat.le_of_eq last.symm) opened (fun other differs => ?_) nofun
      (fun _ mem => (mem_heard mem).1) ?_⟩
    · simp only [ClientSide.setRequest, differs, ↓reduceIte, requests, and_self]
    · simp only [ClientSide.setRequest, ↓reduceIte, requests, isRefused, Option.toList_none,
        List.append_nil]
      exact .first lifted
  · rw [one isStarted, twoRefused isRefused]
    refine ⟨rfl, old.change stream (Nat.le_of_eq last.symm) opened (fun other differs => ?_)
      (fun _ mem => (mem_heard mem).1) nofun ?_⟩
    · simp only [ClientSide.setRequest, differs, ↓reduceIte, requests, and_self]
    · simp only [ClientSide.setRequest, ↓reduceIte, isRefused, Option.toList_none, List.append_nil]
      exact .second notServed

/-- A verdict that refuses a part of a message for its size, as the rules write it. -/
theorem outcome_limit {next : ClientSide Table} {server : ServerSide Table} {stream : Nat}
    {goesOn : RequestState} {why : Refusal} {long : Prop} [Decidable long] :
    (if long then
        Outcome.next ({ next with early := stream :: next.early }.setRequest stream .refused)
          (server.hears stream (.error why))
      else .next (next.setRequest stream goesOn) none) =
      .next
        ({ next with early := if long then stream :: next.early else next.early }.setRequest stream
          (after goesOn (if long then some (.error why) else none)))
        (heard server stream (if long then some (.error why) else none)) := by
  split <;> rfl

/-- A server has a message on the stream that goes on, or one of the two has, or none. -/
theorem started_or_not (state state' : Option RequestState) :
    (∃ fields content,
      state = some (.started fields content) ∨ state' = some (.started fields content)) ∨
    ((∀ fields content, state ≠ some (.started fields content)) ∧
      ∀ fields content, state' ≠ some (.started fields content)) := by
  by_cases h : ∃ fields content,
      state = some (.started fields content) ∨ state' = some (.started fields content)
  · exact .inl h
  · exact .inr ⟨fun fields content is => h ⟨fields, content, .inl is⟩,
      fun fields content is => h ⟨fields, content, .inr is⟩⟩

section Pieces

variable {client : ClientSide Table} {requests' : Nat → Option RequestState}
  {expecting' early' : List Nat}
  {arrived arrived' : Arrivals} {server server' : ServerSide Table}

theorem Agree.receiveData (old : Agree limits larger client requests' arrived arrived')
    (stream : Nat) (endStream : Bool) (data : Bytes) (length : Nat) :
    Agreed limits larger arrived arrived'
      (receiveData limits ⟨client, server⟩ stream endStream data length)
      (H2.receiveData larger
        ⟨{ client with requests := requests', expecting := expecting', early := early' }, server'⟩ stream endStream
        data length) := by
  unfold H2.receiveData
  by_cases idle : client.Idle stream
  · rw [ite_eq_left idle, ite_eq_left (show ClientSide.Idle
      { client with requests := requests', expecting := expecting', early := early' } stream from idle)]
    trivial
  rw [ite_eq_right idle, ite_eq_right (show ¬ ClientSide.Idle
    { client with requests := requests', expecting := expecting', early := early' } stream from idle)]
  rcases started_or_not (client.requests stream) (requests' stream) with
    ⟨fields, content, started⟩ | ⟨not, not'⟩
  · cases endStream with
    | true =>
      exact old.goesOn (goesOn := .failed) (next := client.takes stream length)
        (not_idle_iff.1 idle).2 rfl rfl (verdicts_arrival fields (content ++ data)) (fun is => by simp only [is]; rfl)
        (fun is => by simp only [is]) (fun is => by simp only [is]; rfl)
        (fun is => by simp only [is]; rfl) started
    | false =>
      exact old.goesOn (goesOn := .started fields (content ++ data))
        (next := client.takes stream length)
        (not_idle_iff.1 idle).2 rfl rfl
        (verdicts_limit (size := (content ++ data).length) (limit := limits.body)
          (limit' := larger.body) (why := .bodyTooLong) id)
        (fun is => by simp only [is, Bool.false_eq_true, ↓reduceIte]; exact outcome_limit)
        (fun is => by simp only [is])
        (fun is => by simp only [is, Bool.false_eq_true, ↓reduceIte]; exact outcome_limit)
        (fun is => by simp only [is]; rfl) started
  · split
    · next is => exact absurd is (not _ _)
    · exact ⟨rfl, old.quiet rfl rfl⟩

/-- 5.4.2: a stream error, and a RST_STREAM frame. -/
theorem Agree.failStream (old : Agree limits larger client requests' arrived arrived')
    (stream : Nat) :
    Agreed limits larger arrived arrived' (.next (client.failStream stream) none)
      (.next
        (ClientSide.failStream { client with requests := requests', expecting := expecting', early := early' }
          stream)
        none) := by
  unfold ClientSide.failStream
  rcases started_or_not (client.requests stream) (requests' stream) with
    ⟨fields, content, started⟩ | ⟨not, not'⟩
  · have isOpen : ¬ client.lastStream < stream := fun above => by
      obtain ⟨none, none'⟩ := old.opened stream above
      rw [none, none'] at started
      rcases started with h | h <;> cases h
    exact old.goesOn (goesOn := .failed) (next := client) (verdict := none) (verdict' := none)
      (server := { encoder := client.decoder })
      (server' := { encoder := client.decoder }) (early' := early') (mark := client.early)
      (mark' := early') isOpen rfl rfl (.inl rfl)
      (fun is => by simp only [is]; rfl) (fun is => by simp only [is])
      (fun is => by simp only [is]; rfl) (fun is => by simp only [is]) started
  · split
    · next is => exact absurd is (not _ _)
    · exact ⟨rfl, old.quiet rfl rfl⟩

/-- A RST_STREAM frame does what a stream error does. -/
theorem receiveReset_eq (state : State Table) (stream : Nat) :
    receiveReset state stream =
      if state.client.Idle stream then .error .protocolError
      else .next (state.client.failStream stream) none := by
  unfold receiveReset ClientSide.failStream
  cases state.client.requests stream with
  | none => rfl
  | some request => cases request <;> rfl

theorem Agree.receiveBlock {client : ClientSide hpack.Table}
    {server server' : ServerSide hpack.Table}
    (old : Agree limits larger client requests' arrived arrived') (stream : Nat)
    (endStream : Bool) (block : Bytes) :
    Agreed limits larger arrived arrived'
      (receiveBlock limits hpack ⟨client, server⟩ stream endStream block)
      (H2.receiveBlock larger hpack
        ⟨{ client with requests := requests', expecting := expecting', early := early' }, server'⟩ stream endStream
        block) := by
  unfold H2.receiveBlock
  dsimp only
  cases decode hpack client.decoder block with
  | none => trivial
  | some decoded =>
    obtain ⟨fields, decoder⟩ := decoded
    dsimp only
    by_cases valid : ¬ byClient stream
    · rw [ite_eq_left valid, ite_eq_left valid]
      trivial
    rw [ite_eq_right valid, ite_eq_right valid]
    by_cases opens : client.lastStream < stream
    · rw [ite_eq_left opens, ite_eq_left opens]
      have fresh := (old.streams stream).fresh
        (fun _ is => by rw [(old.opened stream opens).1] at is; cases is)
        (fun _ is => by rw [(old.opened stream opens).2] at is; cases is)
      have step := fun {goesOn verdict verdict'} {early : List Nat} => old.verdict
        (goesOn := goesOn) (expecting' := expecting') (early := early) (early' := early')
        (verdict := verdict) (verdict' := verdict') (server := server) (server' := server')
        (next := { client with decoder, lastStream := stream }) (Nat.le_of_lt opens)
        (Nat.le_refl _) rfl fresh.1 (fun request mem => fresh.2 ⟨request, mem⟩)
      cases endStream with
      | true => exact step (goesOn := .failed) (verdicts_arrival fields [])
      | false =>
        have agree := (step (goesOn := .started fields []) (early := client.early) (verdicts_limit
          (size := Hpack.listSize fields) (limit := limits.head) (limit' := larger.head)
          (why := .headTooLong) id)).2
        simp only [Bool.false_eq_true, ↓reduceIte]
        revert agree
        split <;> split <;> exact fun agree => ⟨rfl, agree.opened, agree.streams⟩
    · rw [ite_eq_right opens, ite_eq_right opens]
      rcases started_or_not (client.requests stream) (requests' stream) with
        ⟨requestFields, content, started⟩ | ⟨not, not'⟩
      · have step := fun {verdict verdict'} => old.goesOn (fields := requestFields)
          (content := content) (goesOn := .failed) (verdict := verdict) (verdict' := verdict')
          (server := server) (server' := server') (expecting' := expecting') (early' := early')
          (mark := client.early) (mark' := early')
          (next := { client with decoder }) opens rfl rfl
        cases endStream with
        | true =>
          exact step (verdict := some (withTrailer limits fields
              (arrival limits requestFields content)))
            (verdict' := some (withTrailer larger fields (arrival larger requestFields content)))
            (verdicts_withTrailer fields (verdicts_arrival requestFields content))
            (fun is => by simp only [is]; rfl) (fun is => by simp only [is])
            (fun is => by simp only [is]; rfl) (fun is => by simp only [is]) started
        | false =>
          exact step (verdict := some (.error .malformed)) (verdict' := some (.error .malformed))
            (.inl rfl) (fun is => by simp only [is]; rfl) (fun is => by simp only [is])
            (fun is => by simp only [is]; rfl) (fun is => by simp only [is]) started
      · have none_iff := (old.streams stream).none_iff
        cases one : client.requests stream with
        | none =>
          rw [none_iff.1 one]
          trivial
        | some request =>
          cases two : requests' stream with
          | none => rw [none_iff.2 two] at one; cases one
          | some request' =>
            have quiet : Agreed limits larger arrived arrived'
                (.next { client with decoder } none)
                (.next
                  { client with
                    requests := requests', expecting := expecting', early := early', decoder }
                  none) :=
              ⟨rfl, old.quiet rfl rfl⟩
            cases request <;> cases request' <;>
              first
              | exact absurd one (not _ _)
              | exact absurd two (not' _ _)
              | exact quiet

theorem Agree.receiveFrame (old : Agree limits larger client requests' arrived arrived')
    (frame : Frame) :
    Agreed limits larger arrived arrived' (receiveFrame limits ⟨client, server⟩ frame)
      (H2.receiveFrame larger
        ⟨{ client with requests := requests', expecting := expecting', early := early' }, server'⟩ frame) := by
  cases frame with
  | data stream endStream data padding => exact old.receiveData stream endStream data _
  | rstStream stream code =>
    simp only [H2.receiveFrame, receiveReset_eq]
    by_cases idle : client.Idle stream
    · rw [ite_eq_left idle, ite_eq_left (show ClientSide.Idle
        { client with requests := requests', expecting := expecting', early := early' } stream from idle)]
      trivial
    rw [ite_eq_right idle, ite_eq_right (show ¬ ClientSide.Idle
      { client with requests := requests', expecting := expecting', early := early' } stream from idle)]
    exact old.failStream stream
  | settings settings =>
    simp only [H2.receiveFrame, receiveSettings]
    split
    · trivial
    · exact ⟨rfl, old.quiet rfl rfl⟩
  | ping ack data => cases ack <;> exact ⟨rfl, old.quiet rfl rfl⟩
  | windowUpdate stream increment =>
    simp only [H2.receiveFrame, receiveWindowUpdate]
    by_cases connection : stream = 0
    · rw [ite_eq_left connection, ite_eq_left connection]
      exact ⟨rfl, old.quiet rfl rfl⟩
    rw [ite_eq_right connection, ite_eq_right connection]
    by_cases idle : client.Idle stream
    · rw [ite_eq_left idle, ite_eq_left (show ClientSide.Idle
        { client with requests := requests', expecting := expecting', early := early' } stream from idle)]
      trivial
    rw [ite_eq_right idle, ite_eq_right (show ¬ ClientSide.Idle
      { client with requests := requests', expecting := expecting', early := early' } stream from idle)]
    exact ⟨rfl, old.quiet rfl rfl⟩
  | settingsAck => exact ⟨rfl, old.quiet rfl rfl⟩
  | goaway => exact ⟨rfl, old.quiet rfl rfl⟩
  | priority => exact ⟨rfl, old.quiet rfl rfl⟩
  | unknown => exact ⟨rfl, old.quiet rfl rfl⟩
  | pushPromise => trivial
  | headers => trivial
  | continuation => trivial

/-- What a piece of the client does by two servers that have read the connection alike. -/
theorem Agree.receive {client : ClientSide hpack.Table} {server server' : ServerSide hpack.Table}
    (old : Agree limits larger client requests' arrived arrived') (piece : Piece) :
    Agreed limits larger arrived arrived' (receive limits hpack ⟨client, server⟩ piece)
      (H2.receive larger hpack
        ⟨{ client with requests := requests', expecting := expecting', early := early' }, server'⟩ piece) := by
  unfold H2.receive
  dsimp only
  split
  · trivial
  · cases piece with
    | block stream endStream block => exact old.receiveBlock stream endStream block
    | frame frame => exact old.receiveFrame frame

end Pieces

/-! ## The octets of a connection, as two servers read them -/

/-- Two servers have read the same octets of a client. What they have sent may differ. -/
structure ReadAlike (limits larger : Limits) (reading reading' : Reading Table)
    (arrived arrived' : Arrivals) : Prop where
  client : reading'.state.client =
    { reading.state.client with
      requests := reading'.state.client.requests, expecting := reading'.state.client.expecting
      early := reading'.state.client.early }
  prefaced : reading'.prefaced = reading.prefaced
  received : reading'.received = reading.received
  receiving : reading'.receiving = reading.receiving
  failed : reading'.failed = reading.failed
  agree : Agree limits larger reading.state.client reading'.state.client.requests arrived arrived'

section Octets

variable {reading reading' : Reading hpack.Table} {arrived arrived' : Arrivals}

theorem ReadAlike.streamError (old : ReadAlike limits larger reading reading' arrived arrived')
    (stream : Nat) :
    ReadAlike limits larger (reading.streamError stream) (reading'.streamError stream)
      arrived arrived' := by
  unfold Reading.streamError
  rw [old.receiving]
  split
  · exact ⟨old.client, old.prefaced, old.received, rfl, rfl, old.agree⟩
  · have step := old.agree.failStream
      (expecting' := reading'.state.client.expecting) (early' := reading'.state.client.early)
      stream
    rw [← old.client] at step
    obtain ⟨client, agree⟩ := step
    rw [Option.toList_none, List.append_nil, List.append_nil] at agree
    exact ⟨client, old.prefaced, old.received, rfl, old.failed, agree⟩

theorem ReadAlike.receiveRaw (old : ReadAlike limits larger reading reading' arrived arrived')
    (raw : RawFrame) :
    ReadAlike limits larger (receiveRaw limits hpack reading raw).1
      (receiveRaw larger hpack reading' raw).1
      (arrived ++ (H2.receiveRaw limits hpack reading raw).2.toList)
      (arrived' ++ (H2.receiveRaw larger hpack reading' raw).2.toList) := by
  have failed : ReadAlike limits larger { reading with failed := true }
      { reading' with receiving := reading.receiving, failed := true } arrived arrived' :=
    ⟨old.client, old.prefaced, old.received, rfl, rfl, old.agree⟩
  have keep : ∀ {next next' : Reading hpack.Table},
      ReadAlike limits larger next next' arrived arrived' →
      ReadAlike limits larger next next' (arrived ++ (none : Option (Nat × _)).toList)
        (arrived' ++ (none : Option (Nat × _)).toList) := fun h => by
    rwa [Option.toList_none, List.append_nil, List.append_nil]
  unfold H2.receiveRaw
  rw [old.receiving]
  split
  · split
    · exact keep failed
    · exact keep (old.streamError _)
  · cases readFrame raw with
    | error error =>
      cases error with
      | connection => exact keep failed
      | stream stream code => exact keep (old.streamError stream)
    | ok frame =>
      dsimp only
      cases assemble reading.receiving frame with
      | error => exact keep failed
      | ok next =>
        obtain ⟨receiving, piece⟩ := next
        cases piece with
        | none =>
          exact keep ⟨old.client, old.prefaced, old.received, rfl, old.failed, old.agree⟩
        | some piece =>
          dsimp only
          have step := old.agree.receive (hpack := hpack)
            (expecting' := reading'.state.client.expecting)
            (early' := reading'.state.client.early) (server := reading.state.server)
            (server' := reading'.state.server) piece
          rw [← old.client] at step
          revert step
          change Agreed _ _ _ _ (receive limits hpack reading.state piece)
            (receive larger hpack reading'.state piece) → _
          cases receive limits hpack reading.state piece <;>
            cases receive larger hpack reading'.state piece <;> intro step
          · exact ⟨step.1, old.prefaced, old.received, rfl, old.failed, step.2⟩
          · exact step.elim
          · exact step.elim
          · exact keep ⟨old.client, old.prefaced, old.received, rfl, rfl, old.agree⟩

theorem ReadAlike.receiveFrames (frames : List (RawFrame × Bytes)) :
    ∀ {reading reading' : Reading hpack.Table} {arrived arrived' : Arrivals},
      ReadAlike limits larger reading reading' arrived arrived' →
      ReadAlike limits larger (receiveFrames limits hpack reading frames).1
        (receiveFrames larger hpack reading' frames).1
        (arrived ++ (H2.receiveFrames limits hpack reading frames).2)
        (arrived' ++ (H2.receiveFrames larger hpack reading' frames).2) := by
  induction frames with
  | nil =>
    intro reading reading' arrived arrived' old
    simpa only [H2.receiveFrames, List.append_nil] using old
  | cons frame frames ih =>
    intro reading reading' arrived arrived' old
    unfold H2.receiveFrames
    rw [old.failed]
    split
    · simpa only [List.append_nil] using old
    · have step := ih (old.receiveRaw frame.1)
      simpa only [List.append_assoc] using step

theorem ReadAlike.afterPreface (old : ReadAlike limits larger reading reading' arrived arrived') :
    ReadAlike limits larger reading.afterPreface reading'.afterPreface arrived arrived' := by
  unfold Reading.afterPreface
  rw [old.prefaced, old.received]
  split
  · exact old
  · split
    · exact ⟨old.client, rfl, rfl, old.receiving, old.failed, old.agree⟩
    · split
      · exact old
      · exact ⟨old.client, rfl, rfl, old.receiving, rfl, old.agree⟩

theorem ReadAlike.receive (old : ReadAlike limits larger reading reading' arrived arrived')
    (octets : Bytes) :
    ReadAlike limits larger (reading.receive limits hpack octets).1
      (reading'.receive larger hpack octets).1
      (arrived ++ (reading.receive limits hpack octets).2)
      (arrived' ++ (reading'.receive larger hpack octets).2) := by
  have keep : ∀ {next next' : Reading hpack.Table},
      ReadAlike limits larger next next' arrived arrived' →
      ReadAlike limits larger next next' (arrived ++ []) (arrived' ++ []) := fun h => by
    rwa [List.append_nil, List.append_nil]
  unfold Reading.receive
  rw [old.failed]
  split
  · exact keep old
  · have more : ReadAlike limits larger { reading with received := reading.received ++ octets }
        { reading' with received := reading'.received ++ octets, failed := reading.failed }
        arrived arrived' :=
      ⟨old.client, old.prefaced, congrArg (· ++ octets) old.received, old.receiving, rfl,
        old.agree⟩
    have begun := more.afterPreface
    dsimp only
    rw [begun.failed, begun.prefaced, begun.received]
    split
    · exact keep begun
    · exact ReadAlike.receiveFrames _
        ⟨begun.client, rfl, rfl, begun.receiving, rfl, begun.agree⟩

end Octets

/-! ## A server that sends changes nothing of what it has read -/

/-- `next` is `reading` but for what the server has sent. -/
def SameClient (reading next : Reading Table) : Prop :=
  next.state.client = reading.state.client ∧ next.prefaced = reading.prefaced ∧
    next.received = reading.received ∧ next.receiving = reading.receiving ∧
    next.failed = reading.failed

theorem sendRaw_sameClient (reading : Reading hpack.Table) (raw : RawFrame) (octets : Bytes) :
    SameClient reading (sendRaw hpack reading raw octets).1 := by
  unfold sendRaw
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sendFrames_sameClient (connection : Conn) (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table,
      SameClient reading (sendFrames hpack connection reading frames).1 := by
  induction frames with
  | nil => exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons frame frames ih =>
    intro reading
    unfold sendFrames
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨client, prefaced, received, receiving, failed⟩ :=
        sendRaw_sameClient reading frame.1 frame.2
      obtain ⟨client', prefaced', received', receiving', failed'⟩ :=
        ih (sendRaw hpack reading frame.1 frame.2).1
      exact ⟨client'.trans client, prefaced'.trans prefaced, received'.trans received,
        receiving'.trans receiving, failed'.trans failed⟩

theorem send_sameClient (connection : Conn) (reading : Reading hpack.Table) (octets : Bytes) :
    SameClient reading (reading.send hpack connection octets).1 := by
  unfold Reading.send
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact sendFrames_sameClient connection _ { reading with sent := _ }

theorem ReadAlike.send {reading reading' next next' : Reading Table}
    {arrived arrived' : Arrivals} (old : ReadAlike limits larger reading reading' arrived arrived')
    (first : SameClient reading next) (second : SameClient reading' next') :
    ReadAlike limits larger next next' arrived arrived' := by
  obtain ⟨client, prefaced, received, receiving, failed⟩ := first
  obtain ⟨client', prefaced', received', receiving', failed'⟩ := second
  constructor
  · rw [client, client']; exact old.client
  · rw [prefaced, prefaced']; exact old.prefaced
  · rw [received, received']; exact old.received
  · rw [receiving, receiving']; exact old.receiving
  · rw [failed, failed']; exact old.failed
  · rw [client, client']; exact old.agree

/-! ## The histories of two servers -/

/-- Two servers that have got the same octets on a connection have read it alike, and the reasons
of refusals of the first and the requests of the second are in what has arrived. -/
theorem readAlike_history (history : List NetEvent) (connection : Conn) :
    ∃ arrived arrived' : Arrivals,
      ReadAlike limits larger (readingsAfter limits hpack history connection)
        (readingsAfter larger hpack history connection) arrived arrived' ∧
      (∀ stream why, .bad ⟨connection, stream⟩ why ∈ h2Of limits hpack history →
        (stream, .error why) ∈ arrived) ∧
      ∀ stream request, .req ⟨connection, stream⟩ request ∈ h2Of larger hpack history →
        (stream, .ok request) ∈ arrived' := by
  induction history using snocInduction with
  | nil =>
    refine ⟨[], [], ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun stream => ?_⟩,
      nofun, nofun⟩
    exact .open (fun _ => List.not_mem_nil) fun ⟨_, mem⟩ => by cases mem
  | snoc history event ih =>
    obtain ⟨arrived, arrived', alike, refused, served⟩ := ih
    cases event with
    | accept other =>
      refine ⟨arrived, arrived', ?_⟩
      rw [readingsAfter_snoc, readingsAfter_snoc, h2Of_accept, h2Of_accept]
      exact ⟨alike, refused, served⟩
    | close other =>
      refine ⟨arrived, arrived', ?_⟩
      rw [readingsAfter_snoc, readingsAfter_snoc, h2Of_close, h2Of_close]
      exact ⟨alike, refused, served⟩
    | recv other octets =>
      by_cases here : connection = other
      · subst here
        refine ⟨arrived ++ ((readingsAfter limits hpack history connection).receive limits hpack
            octets).2, arrived' ++ ((readingsAfter larger hpack history connection).receive larger
            hpack octets).2, ?_, fun stream why mem => ?_, fun stream request mem => ?_⟩
        · rw [readingsAfter_recv, readingsAfter_recv]
          exact alike.receive octets
        · rw [h2Of_recv] at mem
          rcases List.mem_append.1 mem with mem | mem
          · exact List.mem_append_left _ (refused stream why mem)
          · obtain ⟨⟨stream', result⟩, new, same⟩ := List.mem_map.1 mem
            cases result <;> cases same
            exact List.mem_append_right _ new
        · rw [h2Of_recv] at mem
          rcases List.mem_append.1 mem with mem | mem
          · exact List.mem_append_left _ (served stream request mem)
          · obtain ⟨⟨stream', result⟩, new, same⟩ := List.mem_map.1 mem
            cases result <;> cases same
            exact List.mem_append_right _ new
      · refine ⟨arrived, arrived', ?_, fun stream why mem => ?_, fun stream request mem => ?_⟩
        · rw [readingsAfter_snoc, readingsAfter_snoc]
          simp only [readingsFrom, here, ↓reduceIte]
          exact alike
        · rw [h2Of_recv] at mem
          exact refused stream why ((List.mem_append.1 mem).resolve_right fun new =>
            here (arrived_map_arrivedEvent (.inr ⟨why, new⟩)))
        · rw [h2Of_recv] at mem
          exact served stream request ((List.mem_append.1 mem).resolve_right fun new =>
            here (arrived_map_arrivedEvent (.inl ⟨request, new⟩)))
    | send other octets =>
      refine ⟨arrived, arrived', ?_, fun stream why mem => ?_, fun stream request mem => ?_⟩
      · by_cases here : connection = other
        · subst here
          rw [readingsAfter_send, readingsAfter_send]
          exact alike.send (send_sameClient _ _ _) (send_sameClient _ _ _)
        · rw [readingsAfter_snoc, readingsAfter_snoc]
          simp only [readingsFrom, here, ↓reduceIte]
          exact alike
      · rw [h2Of_send] at mem
        refine refused stream why ((List.mem_append.1 mem).resolve_right fun new => ?_)
        rcases send_events _ _ _ new with ⟨_, _, same⟩ | same <;> cases same
      · rw [h2Of_send] at mem
        refine served stream request ((List.mem_append.1 mem).resolve_right fun new => ?_)
        rcases send_events _ _ _ new with ⟨_, _, same⟩ | same <;> cases same

/-- The reason for a refusal is right. `id` is a stream of a connection that a server with the
limits `limits` has refused with the reason `why`, and `later` is whatever follows. If a server with
the limits `larger` gets a request from the same octets on the same stream, then `why` is a limit,
and `larger` has a larger one. So if the reason is `.malformed`, no server gets a request there,
whatever its limits are. -/
theorem h2Of_why {history later : List NetEvent} {id : ReqId} {why : Refusal} {request : Request}
    (refused : .bad id why ∈ h2Of limits hpack history)
    (served : .req id request ∈ h2Of larger hpack (history ++ later)) :
    LiftedBy limits larger why := by
  have refused : .bad id why ∈ h2Of limits hpack (history ++ later) := by
    unfold h2Of
    rw [h2From_append]
    exact List.mem_append_left _ refused
  obtain ⟨arrived, arrived', alike, isRefused, isServed⟩ :=
    readAlike_history (limits := limits) (larger := larger) (hpack := hpack) (history ++ later)
      id.conn
  exact (alike.agree.streams id.seq).why (isRefused id.seq why refused)
    ⟨request, isServed id.seq request served⟩

end Wandler.H2
