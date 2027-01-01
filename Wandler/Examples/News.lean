/-
The model of cmd/news: a board of messages that clients read along, as Server-Sent Events.

A client that reads along gets a response that goes on while messages come, so most of the time it
has only a part of one. The theorem about this model, `explained`, is therefore about the history
with the parts of responses (`streamAllOf`). It says that at every moment there is one list of messages
on the board (`Explains`), for all clients:

* messages stay, in their order, and each was posted by a request of its own (`grows`, `posted`);
* who posted a message is told its number, which is its place on the board (`numbered`);
* who reads along has the events of the messages after the last one that it said it has, in their
  order, without a gap and without a repetition, up to some byte (`shown`).

What a client has are bytes. `eventsFrom_prefix` says that they can be read in one way only. So a
client that asks again after its response has ended misses no message and gets none twice
(`Explains.ask_again`).
-/
module

public import Wandler.App.Facts
public import Wandler.App.Parts
public import Wandler.Http.Url

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Wandler.News

/-! ## The model -/

/-- The events of `messages`, of which the first has the number `number`. -/
def eventsFrom (number : Nat) : (messages : List Bytes) → Bytes
  | [] => []
  | message :: messages =>
    ascii "id: " ++ Bytes.ofNat number ++ ascii "\ndata: " ++ message ++ ascii "\n\n" ++
      eventsFrom (number + 1) messages

/-- The events of the messages after the first `seen` ones. The first message has the number 1. -/
def eventsAfter (seen : Nat) (messages : List Bytes) : Bytes :=
  eventsFrom (seen + 1) (messages.drop seen)

inductive Action where
  /-- Puts a message on the board, after the others. -/
  | post (message : Bytes)
  | read

/-- `POST /messages` -/
def IsPost (request : Request) : Prop :=
  request.method = ascii "POST" ∧ request.target = ascii "/messages"

/-- `GET /events` -/
def IsFollow (request : Request) : Prop :=
  request.method = ascii "GET" ∧ request.target = ascii "/events"

/-- There is no line feed and no carriage return in `message`. -/
def IsLine (message : Bytes) : Prop := 10 ∉ message ∧ 13 ∉ message

instance (request : Request) : Decidable (IsPost request) := by unfold IsPost; infer_instance

instance (request : Request) : Decidable (IsFollow request) := by unfold IsFollow; infer_instance

instance (message : Bytes) : Decidable (IsLine message) := by unfold IsLine; infer_instance

/-- The number that `id` is in decimal, or 0 if it is none or has more than 18 digits. -/
def numberOf (id : Bytes) : Nat := if id.length ≤ 18 then (Bytes.toNat? id).getD 0 else 0

/-- The number of the last message that the client says it has, or 0 if it says none. -/
def lastSeen (request : Request) : Nat :=
  numberOf ((request.header (ascii "Last-Event-ID")).headD [])

/-- The response with these events. -/
def eventStream (events : Bytes) : Response :=
  { status := 200
    fields := [⟨ascii "content-type", ascii "text/event-stream"⟩,
      ⟨ascii "cache-control", ascii "no-store"⟩]
    body := events }

/-- The answer to the client that has posted the message with this number. -/
def created (number : Nat) : Response :=
  { status := 201, body := Bytes.ofNat number ++ ascii "\n" }

def notALine : Response := { status := 400, body := ascii "A message is one line.\n" }

def pageResponse (page : Bytes) : Response :=
  { status := 200
    fields := [⟨ascii "content-type", ascii "text/html; charset=utf-8"⟩]
    body := page }

def notFound : Response := { status := 404, body := ascii "Not Found\n" }

/-- The rest of a response with the events `sent`, for a client that then has the messages up to the
number `seen`: it goes on, at most `rounds` times, until a look at the board shows nothing new. A
client that has more messages than there are has those of another run of the server, and gets all.
-/
def follow (rounds seen : Nat) (sent : Bytes) : Procedure Action (List Bytes) :=
  match rounds with
  | 0 => .respond (eventStream sent)
  | rounds + 1 => .perform .read fun messages =>
    if messages.length = seen then .respond (eventStream sent)
    else follow rounds messages.length
      (sent ++ eventsAfter (if messages.length < seen then 0 else seen) messages)

/-- What `ServeHTTP` in cmd/news/main.go does with a request. -/
def newsProcedure (page : Bytes) (request : Request) : Procedure Action (List Bytes) :=
  if IsPost request then
    if IsLine request.body then
      .perform (.post request.body) fun messages => .respond (created messages.length)
    else .respond notALine
  else if IsFollow request then follow 1000 (lastSeen request) []
  else if request.method = ascii "HEAD" ∧ request.target = ascii "/events" then
    .respond (eventStream [])
  else if (request.method = ascii "GET" ∨ request.method = ascii "HEAD") ∧
      request.target = ascii "/" then
    .respond (pageResponse page)
  else .respond notFound

/-- The board, whose state are the messages. Both actions give the messages that are then there. -/
abbrev newsApp (page : Bytes) : App where
  State := List Bytes
  Action := Action
  Result := List Bytes
  initial := []
  step stateBefore action result stateAfter :=
    result = stateAfter ∧
      match action with
      | .post message => stateAfter = stateBefore ++ [message]
      | .read => stateAfter = stateBefore
  procedure := newsProcedure page

/-! ## What clients have -/

/-- `board now` are the messages that were on the board when clients had seen `now`, for each
beginning `now` of `stream`. What clients have seen fits it. -/
structure Explains (board : List StreamEvent → List Bytes) (stream : List StreamEvent) : Prop where
  /-- Messages stay on the board, in their order. -/
  grows : ∀ before between, before ++ between <+: stream →
    board before <+: board (before ++ between)
  /-- Each message was posted, by a request of its own, and it is one line. -/
  posted : ∀ now, now <+: stream →
    ∃ posts : List (ReqId × Request), board now = posts.map (·.2.body) ∧
      (posts.map (·.1)).Nodup ∧
      ∀ post ∈ posts, .req post.1 post.2 ∈ wholeOf now ∧ IsPost post.2 ∧ IsLine post.2.body
  /-- Who is told that its message is there is told its number: how many come before it, and one. -/
  numbered : ∀ now i request response, now <+: stream →
    .req i request ∈ wholeOf now → IsPost request →
    .resp i response ∈ wholeOf now → response.status = 201 →
    ∃ before after, board now = before ++ request.body :: after ∧
      response.body = Bytes.ofNat (before.length + 1) ++ ascii "\n"
  /-- Who reads along has, at every moment, a beginning of the events of the messages on the board,
  after those that it said it has. If there were fewer when it asked, it may have all. -/
  shown : ∀ before i request between, before ++ .whole (.req i request) :: between <+: stream →
    IsFollow request →
    ∃ start, (start = lastSeen request ∨ start = 0 ∧ (board before).length < lastSeen request) ∧
      shownOf (before ++ .whole (.req i request) :: between) i <+:
        eventsAfter start (board (before ++ .whole (.req i request) :: between))

/-! ## Events -/

theorem eventsFrom_append (number : Nat) (messages more : List Bytes) :
    eventsFrom number (messages ++ more) =
      eventsFrom number messages ++ eventsFrom (number + messages.length) more := by
  induction messages generalizing number with
  | nil => rfl
  | cons message messages ih =>
    simp only [List.cons_append, eventsFrom, ih, List.append_assoc, List.length_cons]
    rw [Nat.add_right_comm, Nat.add_assoc number]

theorem eventsAfter_grows (seen : Nat) {messages more : List Bytes} (grows : messages <+: more) :
    eventsAfter seen messages <+: eventsAfter seen more := by
  obtain ⟨rest, rfl⟩ := grows
  unfold eventsAfter
  rw [List.drop_append, eventsFrom_append]
  exact List.prefix_append _ _

theorem eventsAfter_take {start seen : Nat} {messages : List Bytes} (before : start ≤ seen)
    (there : seen ≤ messages.length) :
    eventsAfter start (messages.take seen) ++ eventsAfter seen messages =
      eventsAfter start messages := by
  unfold eventsAfter
  conv => rhs; rw [← List.take_append_drop seen messages]
  rw [List.drop_append_of_le_length (by simp; omega), eventsFrom_append]
  congr 2
  simp; omega

/-- The bytes of events can be read in one way only: if they begin with those of `messages`, they
are those of a list that begins with `messages`. -/
theorem eventsFrom_prefix {number : Nat} {messages more : List Bytes}
    (lines : ∀ message ∈ messages, IsLine message) (lines' : ∀ message ∈ more, IsLine message)
    (begins : eventsFrom number messages <+: eventsFrom number more) : messages <+: more := by
  induction messages generalizing number more with
  | nil => exact List.nil_prefix
  | cons message messages ih =>
    cases more with
    | nil =>
      have := begins.length_le
      simp [eventsFrom, ascii] at this
    | cons message' more =>
      simp only [eventsFrom, List.append_assoc] at begins
      rw [List.prefix_append_right_inj, List.prefix_append_right_inj,
        List.prefix_append_right_inj] at begins
      -- the first line feed is the end of the message, in both
      have cut (text rest : Bytes) (line : IsLine text) :
          (text ++ (ascii "\n\n" ++ rest)).takeWhile (· ≠ 10) = text := by
        rw [List.takeWhile_append_of_pos]
        · rw [show ascii "\n\n" ++ rest = 10 :: 10 :: rest from rfl]
          simp
        · intro byte mem
          have : byte ≠ 10 := fun h => line.1 (h ▸ mem)
          simpa using this
      have same : message = message' := by
        obtain ⟨rest, whole⟩ := begins
        rw [List.append_assoc, List.append_assoc] at whole
        rw [← cut message _ (lines _ List.mem_cons_self), whole,
          cut message' _ (lines' _ List.mem_cons_self)]
      subst same
      rw [List.prefix_append_right_inj, List.prefix_append_right_inj] at begins
      exact (List.prefix_cons_inj _).2 (ih (fun m h => lines m (List.mem_cons_of_mem _ h))
        (fun m h => lines' m (List.mem_cons_of_mem _ h)) begins)

/-! ## Asking again -/

/-- What a client has that asked once, and said that it has no message, is a beginning of the events
of all messages on the board. -/
theorem Explains.ask_first {board : List StreamEvent → List Bytes} {stream : List StreamEvent}
    (explains : Explains board stream)
    {before after : List StreamEvent} {requestId : ReqId} {request : Request}
    (isNow : before ++ .whole (.req requestId request) :: after <+: stream)
    (asks : IsFollow request ∧ lastSeen request = 0) :
    shownOf (before ++ .whole (.req requestId request) :: after) requestId <+:
      eventsAfter 0 (board (before ++ .whole (.req requestId request) :: after)) := by
  obtain ⟨start, zero, begins⟩ := explains.shown before requestId request after isNow asks.1
  obtain rfl : start = 0 := by rcases zero with h | h <;> omega
  exact begins

/-- A client that asks again, and says which message was the last that it got, misses none and gets
none twice, however often it does.

When it asks, it has `got`, a beginning of the events of all messages on the board. In `got` are the
events of `messages`, and perhaps the beginning of one more, which the client drops. Then the events
of `messages` and what it gets now are again, together, a beginning of the events of all messages on
the board. -/
theorem Explains.ask_again {board : List StreamEvent → List Bytes} {stream : List StreamEvent}
    (explains : Explains board stream)
    {before after : List StreamEvent} {requestId : ReqId} {request : Request}
    (isNow : before ++ .whole (.req requestId request) :: after <+: stream)
    {got : Bytes} {messages : List Bytes}
    (has : got <+: eventsAfter 0 (board before))
    (whole : eventsAfter 0 messages <+: got) (lines : ∀ message ∈ messages, IsLine message)
    (asks : IsFollow request ∧ lastSeen request = messages.length) :
    eventsAfter 0 messages ++
        shownOf (before ++ .whole (.req requestId request) :: after) requestId <+:
      eventsAfter 0 (board (before ++ .whole (.req requestId request) :: after)) := by
  -- what the client has are messages of the board
  have known : messages <+: board before := by
    refine eventsFrom_prefix (number := 1) lines ?_ (whole.trans has)
    obtain ⟨posts, same, -, each⟩ :=
      explains.posted before ((List.prefix_append _ _).trans isNow)
    rw [same]
    intro message mem
    obtain ⟨post, isPosted, rfl⟩ := List.mem_map.1 mem
    exact (each post isPosted).2.2
  obtain ⟨start, same, begins⟩ := explains.shown before requestId request after isNow asks.1
  obtain rfl : start = messages.length := by
    have := known.length_le
    rcases same with h | h <;> omega
  have known := known.trans (explains.grows before _ isNow)
  rw [← eventsAfter_take (Nat.zero_le _) known.length_le, ← List.prefix_iff_eq_take.1 known,
    List.prefix_append_right_inj]
  exact begins

/-! ## A part may leave at any time -/

variable {page : Bytes}

theorem follow_completes (rounds seen : Nat) (sent : Bytes) (state : List Bytes) :
    ∃ more, (newsApp page).Completes state (follow rounds seen sent) (eventStream (sent ++ more)) := by
  have done (rounds : Nat) (sent : Bytes) :
      (newsApp page).Completes state (follow rounds state.length sent) (eventStream sent) := by
    cases rounds with
    | zero => exact .respond
    | succ rounds =>
      refine .perform (A := newsApp page) (result := state) (stateAfter := state) ⟨rfl, rfl⟩ ?_
      rw [ite_eq_left rfl]
      exact .respond
  cases rounds with
  | zero => exact ⟨[], by simpa [follow] using .respond⟩
  | succ rounds =>
    by_cases same : state.length = seen
    · subst same
      exact ⟨[], by simpa using done (rounds + 1) sent⟩
    · refine ⟨eventsAfter (if state.length < seen then 0 else seen) state,
        .perform (A := newsApp page) (result := state) (stateAfter := state) ⟨rfl, rfl⟩ ?_⟩
      rw [ite_eq_right same]
      exact done rounds _

/-- While the response goes on, the client may have all that it consists of so far. -/
theorem mayShow_follow (rounds seen : Nat) (sent : Bytes) :
    (newsApp page).MayShow (follow rounds seen sent) (eventStream sent) := fun state =>
  have ⟨more, completes⟩ := follow_completes rounds seen sent state
  ⟨_, completes, rfl, List.prefix_append sent more⟩

/-! ## Runs of the model -/

variable {trace : List (TraceItem (newsApp page))} {state : List Bytes}
  {pending : (newsApp page).Pending}

/-- The messages that were posted, with the requests that did it. -/
def postsOf (trace : List (TraceItem (newsApp page))) : List (ReqId × Bytes) :=
  trace.filterMap fun
    | .action requestId (.post message) _ _ => some (requestId, message)
    | _ => none

/-- The messages that were posted. -/
def boardOf (trace : List (TraceItem (newsApp page))) : List Bytes := (postsOf trace).map (·.2)

theorem postsOf_append (trace trace' : List (TraceItem (newsApp page))) :
    postsOf (trace ++ trace') = postsOf trace ++ postsOf trace' := List.filterMap_append

theorem boardOf_append (trace trace' : List (TraceItem (newsApp page))) :
    boardOf (trace ++ trace') = boardOf trace ++ boardOf trace' := by
  simp [boardOf, postsOf_append]

theorem boardOf_grows {trace trace' : List (TraceItem (newsApp page))} (grows : trace <+: trace') :
    boardOf trace <+: boardOf trace' := by
  obtain ⟨rest, rfl⟩ := grows
  rw [boardOf_append]
  exact List.prefix_append _ _

/-- After `trace`, the response to the request `requestId` consists of `sent` so far, and its client
then has the messages up to the number `seen`. -/
def Sent (trace : List (TraceItem (newsApp page))) (requestId : ReqId) (request : Request)
    (seen : Nat) (sent : Bytes) : Prop :=
  ∃ start ≤ seen, sent = eventsAfter start ((boardOf trace).take seen) ∧
    (seen ≤ (boardOf trace).length ∨ start = seen) ∧
    (start = lastSeen request ∨
      start = 0 ∧ ∃ before, before <+: trace ∧ .req requestId request ∈ httpEvents before ∧
        (boardOf before).length < lastSeen request)

theorem eventsAfter_take_self (seen : Nat) (messages : List Bytes) :
    eventsAfter seen (messages.take seen) = [] := by
  unfold eventsAfter
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  rfl

theorem Sent.start (trace : List (TraceItem (newsApp page))) (requestId : ReqId)
    (request : Request) : Sent trace requestId request (lastSeen request) [] :=
  ⟨_, Nat.le_refl _, (eventsAfter_take_self _ _).symm, .inr rfl, .inl rfl⟩

variable {requestId : ReqId} {request : Request} {seen : Nat} {sent : Bytes}

theorem Sent.later (was : Sent trace requestId request seen sent)
    {trace' : List (TraceItem (newsApp page))} (grows : trace <+: trace') :
    Sent trace' requestId request seen sent := by
  obtain ⟨start, order, rfl, there, from_⟩ := was
  have boards := boardOf_grows grows
  refine ⟨start, order, ?_, there.imp_left (Nat.le_trans · boards.length_le), ?_⟩
  · rcases there with there | rfl
    · obtain ⟨rest, more⟩ := boards
      rw [← more, List.take_append_of_le_length there]
    · rw [eventsAfter_take_self, eventsAfter_take_self]
  · exact from_.imp_right fun ⟨zero, before, isBefore, rest⟩ =>
      ⟨zero, before, isBefore.trans grows, rest⟩

theorem Sent.shown (was : Sent trace requestId request seen sent) :
    ∃ start, sent <+: eventsAfter start (boardOf trace) ∧
      (start = lastSeen request ∨
        start = 0 ∧ ∃ before, before <+: trace ∧ .req requestId request ∈ httpEvents before ∧
          (boardOf before).length < lastSeen request) := by
  obtain ⟨start, -, rfl, -, from_⟩ := was
  exact ⟨start, eventsAfter_grows _ (List.take_prefix _ _), from_⟩

/-- A look at the board shows something new, and its events are sent. -/
theorem Sent.more (was : Sent trace requestId request seen sent)
    (arrived : .req requestId request ∈ httpEvents trace) (new : (boardOf trace).length ≠ seen) :
    Sent trace requestId request (boardOf trace).length
      (sent ++ eventsAfter (if (boardOf trace).length < seen then 0 else seen) (boardOf trace)) := by
  obtain ⟨start, order, rfl, there, from_⟩ := was
  by_cases fewer : (boardOf trace).length < seen
  · obtain rfl : start = seen := there.resolve_left (by omega)
    rw [eventsAfter_take_self, ite_eq_left fewer, List.nil_append]
    refine ⟨0, Nat.zero_le _, by rw [List.take_length], .inl (Nat.le_refl _), .inr ⟨rfl, ?_⟩⟩
    rcases from_ with rfl | ⟨rfl, -⟩
    · exact ⟨trace, List.prefix_rfl, arrived, fewer⟩
    · omega
  · rw [ite_eq_right fewer, eventsAfter_take order (by omega)]
    exact ⟨start, by omega, by rw [List.take_length], .inl (Nat.le_refl _), from_⟩

/-- The request `requestId` has posted its message. Its number is `number`. -/
def Posted (trace : List (TraceItem (newsApp page))) (requestId : ReqId) (request : Request)
    (number : Nat) : Prop :=
  ∃ before after, postsOf trace = before ++ (requestId, request.body) :: after ∧
    number = before.length + 1

theorem Posted.later {number : Nat} (was : Posted trace requestId request number)
    {trace' : List (TraceItem (newsApp page))} (grows : trace <+: trace') :
    Posted trace' requestId request number := by
  obtain ⟨rest, rfl⟩ := grows
  obtain ⟨before, after, posts, same⟩ := was
  exact ⟨before, after ++ postsOf rest, by simp [postsOf_append, posts], same⟩

/-- What is left to do for a request, after `trace`. -/
inductive Left (trace : List (TraceItem (newsApp page))) (requestId : ReqId) (request : Request) :
    Procedure Action (List Bytes) → Prop
  | all : (∀ message, (requestId, message) ∉ postsOf trace) →
      Left trace requestId request (newsProcedure page request)
  | goesOn {rounds seen : Nat} {sent : Bytes} :
      IsFollow request → Sent trace requestId request seen sent →
      Left trace requestId request (follow rounds seen sent)
  | ends {seen : Nat} {sent : Bytes} :
      IsFollow request → Sent trace requestId request seen sent →
      Left trace requestId request (.respond (eventStream sent))
  | posted {number : Nat} :
      IsPost request → Posted trace requestId request number →
      Left trace requestId request (.respond (created number))

/-- What was answered to a request, after `trace`. -/
inductive Told (trace : List (TraceItem (newsApp page))) (requestId : ReqId) (request : Request) :
    Response → Prop
  | atOnce {response : Response} : newsProcedure page request = .respond response →
      Told trace requestId request response
  | events {seen : Nat} {sent : Bytes} :
      IsFollow request → Sent trace requestId request seen sent →
      Told trace requestId request (eventStream sent)
  | posted {number : Nat} :
      IsPost request → Posted trace requestId request number →
      Told trace requestId request (created number)

theorem Told.later {response : Response} (was : Told trace requestId request response)
    {trace' : List (TraceItem (newsApp page))} (grows : trace <+: trace') :
    Told trace' requestId request response := by
  cases was with
  | atOnce h => exact .atOnce h
  | events isFollow was => exact .events isFollow (was.later grows)
  | posted isPost was => exact .posted isPost (was.later grows)

theorem Left.told {response : Response} (left : Left trace requestId request (.respond response)) :
    Told trace requestId request response := by
  generalize h : Procedure.respond response = procedure at left
  cases left with
  | all => exact .atOnce h.symm
  | @goesOn rounds seen sent isFollow was =>
    cases rounds with
    | zero => cases h; exact .events isFollow was
    | succ => cases h
  | ends isFollow was => cases h; exact .events isFollow was
  | posted isPost was => cases h; exact .posted isPost was

/-- What is true after `trace`. -/
structure Facts (trace : List (TraceItem (newsApp page))) (state : List Bytes)
    (pending : (newsApp page).Pending) : Prop where
  board : state = boardOf trace
  once : ((postsOf trace).map (·.1)).Nodup
  arrived : ∀ post ∈ postsOf trace, ∃ request, .req post.1 request ∈ httpEvents trace ∧
    IsPost request ∧ IsLine request.body ∧ request.body = post.2
  left : ∀ requestId procedure, pending requestId = some procedure →
    ∃ request, .req requestId request ∈ httpEvents trace ∧ Left trace requestId request procedure
  told : ∀ requestId response, .resp requestId response ∈ httpEvents trace →
    (∃ why, .bad requestId why ∈ httpEvents trace) ∨
    ∃ request, .req requestId request ∈ httpEvents trace ∧
      Told trace requestId request response

/-- An HTTP event does not change the board. -/
theorem Facts.http (facts : Facts trace state pending) (event : Event)
    {pending' : (newsApp page).Pending}
    (left : ∀ requestId procedure, pending' requestId = some procedure →
      pending requestId = some procedure ∨
      ∃ request, event = .req requestId request ∧ procedure = newsProcedure page request ∧
        ∀ message, (requestId, message) ∉ postsOf trace)
    (told : ∀ requestId response, event = .resp requestId response →
      (∃ why, .bad requestId why ∈ httpEvents trace) ∨
      pending requestId = some (.respond response)) :
    Facts (trace ++ [.http event]) state pending' := by
  have posts : postsOf (trace ++ [.http event]) = postsOf trace := by
    rw [postsOf_append]; exact List.append_nil _
  have grows : trace <+: trace ++ [.http event] := List.prefix_append _ _
  have events : httpEvents (trace ++ [.http event]) = httpEvents trace ++ [event] := by
    rw [httpEvents_append, httpEvents_http]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [facts.board, boardOf, boardOf, posts]
  · rw [posts]; exact facts.once
  · rw [posts, events]
    intro post mem
    obtain ⟨request, arrived, rest⟩ := facts.arrived post mem
    exact ⟨request, List.mem_append_left _ arrived, rest⟩
  · intro requestId procedure isLeft
    rw [events]
    rcases left _ _ isLeft with isLeft | ⟨request, rfl, rfl, fresh⟩
    · obtain ⟨request, arrived, was⟩ := facts.left _ _ isLeft
      refine ⟨request, List.mem_append_left _ arrived, ?_⟩
      cases was with
      | all fresh => exact .all (posts ▸ fresh)
      | goesOn isFollow was => exact .goesOn isFollow (was.later grows)
      | ends isFollow was => exact .ends isFollow (was.later grows)
      | posted isPost was => exact .posted isPost (was.later grows)
    · exact ⟨request, by simp, .all (posts ▸ fresh)⟩
  · intro requestId response mem
    rw [events] at mem ⊢
    rcases List.mem_append.1 mem with mem | mem
    · rcases facts.told _ _ mem with ⟨why, bad⟩ | ⟨request, arrived, was⟩
      · exact .inl ⟨why, List.mem_append_left _ bad⟩
      · exact .inr ⟨request, List.mem_append_left _ arrived, was.later grows⟩
    · rcases told _ _ (List.mem_singleton.1 mem).symm with ⟨why, bad⟩ | isLeft
      · exact .inl ⟨why, List.mem_append_left _ bad⟩
      · obtain ⟨request, arrived, was⟩ := facts.left _ _ isLeft
        exact .inr ⟨request, List.mem_append_left _ arrived, was.told.later grows⟩

/-- An action adds at most one message, of the request that performs it. -/
theorem Facts.action (facts : Facts trace state pending) {action : Action}
    {result stateAfter : List Bytes} {next : List Bytes → Procedure Action (List Bytes)}
    (isLeft : pending requestId = some (.perform action next))
    (step : (newsApp page).step state action result stateAfter) :
    Facts (trace ++ [.action requestId action result state]) stateAfter
      (pending.set requestId (some (next result))) := by
  obtain ⟨request, arrived, was⟩ := facts.left _ _ isLeft
  obtain ⟨board, once, arrivals, left, told⟩ := facts
  subst board
  have grows : trace <+: trace ++ [.action requestId action result (boardOf trace)] :=
    List.prefix_append _ _
  have events : httpEvents (trace ++ [.action requestId action result (boardOf trace)]) =
      httpEvents trace := by
    rw [httpEvents_append, httpEvents_action, List.append_nil]
  -- what is left for the others
  have others {trace' : List (TraceItem (newsApp page))} (grows : trace <+: trace')
      (theirs : ∀ post ∈ postsOf trace', post ∈ postsOf trace ∨ post.1 = requestId)
      (otherId : ReqId) (other : otherId ≠ requestId) (procedure)
      (isLeft : pending otherId = some procedure) :
      ∃ request, .req otherId request ∈ httpEvents trace ∧
        Left trace' otherId request procedure := by
    obtain ⟨request, arrived, was⟩ := left _ _ isLeft
    refine ⟨request, arrived, ?_⟩
    cases was with
    | all fresh =>
      exact .all fun message mem => (theirs _ mem).elim (fresh message) other
    | goesOn isFollow was => exact .goesOn isFollow (was.later grows)
    | ends isFollow was => exact .ends isFollow (was.later grows)
    | posted isPost was => exact .posted isPost (was.later grows)
  cases action with
  | post message =>
    obtain ⟨rfl, rfl⟩ := step
    have posts : postsOf (trace ++ [.action requestId (.post message)
        (boardOf trace ++ [message]) (boardOf trace)]) = postsOf trace ++ [(requestId, message)] := by
      rw [postsOf_append]; rfl
    -- only a request that has done nothing yet posts
    obtain ⟨isPost, isLine, rfl, rfl, fresh⟩ : IsPost request ∧ IsLine request.body ∧
        request.body = message ∧
        (fun messages => .respond (created messages.length)) = next ∧
        ∀ message, (requestId, message) ∉ postsOf trace := by
      generalize h : Procedure.perform (Action.post message) next = procedure at was
      cases was with
      | all fresh =>
        unfold newsProcedure at h
        split at h
        · split at h
          · cases h; exact ⟨‹_›, ‹_›, rfl, rfl, fresh⟩
          · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h <;> cases h
      | @goesOn rounds _ _ => cases rounds <;> cases h
      | ends => cases h
      | posted => cases h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (List.map (·.2)) posts).trans List.map_append |>.symm
    · rw [posts, List.map_append, List.nodup_append]
      refine ⟨once, by simp, ?_⟩
      intro a mem b mem' same
      obtain ⟨⟨_, message⟩, isPosted, rfl⟩ := List.mem_map.1 mem
      cases List.mem_singleton.1 mem'
      cases same
      exact fresh message isPosted
    · rw [posts, events]
      intro post mem
      rcases List.mem_append.1 mem with mem | mem
      · exact arrivals post mem
      · cases List.mem_singleton.1 mem
        exact ⟨request, arrived, isPost, isLine, rfl⟩
    · intro otherId procedure isLeft
      rw [events]
      unfold App.Pending.set at isLeft
      split at isLeft
      · subst otherId
        cases isLeft
        refine ⟨request, arrived, .posted isPost ⟨postsOf trace, [], posts, ?_⟩⟩
        simp [boardOf]
      · refine others grows ?_ otherId ‹_› procedure isLeft
        rw [posts]
        intro post mem
        exact (List.mem_append.1 mem).imp_right fun mem => by rw [List.mem_singleton.1 mem]
    · intro otherId response mem
      rw [events] at mem ⊢
      exact (told _ _ mem).imp_right fun ⟨request, arrived, was⟩ =>
        ⟨request, arrived, was.later grows⟩
  | read =>
    obtain ⟨rfl, rfl⟩ := step
    have posts : postsOf (trace ++ [.action requestId .read (boardOf trace) (boardOf trace)]) =
        postsOf trace := by
      rw [postsOf_append]; exact List.append_nil _
    have goesOn (rounds seen : Nat) (sent : Bytes) (isFollow : IsFollow request)
        (so : Sent trace requestId request seen sent)
        (h : Procedure.perform Action.read next = follow rounds seen sent) :
        Left (trace ++ [.action requestId .read (boardOf trace) (boardOf trace)]) requestId request
          (next (boardOf trace)) := by
      cases rounds with
      | zero => cases h
      | succ rounds =>
        cases h
        dsimp only
        split
        · exact .ends isFollow (so.later grows)
        · exact .goesOn isFollow ((so.more arrived ‹_›).later grows)
    have mine : Left (trace ++ [.action requestId .read (boardOf trace) (boardOf trace)]) requestId
        request (next (boardOf trace)) := by
      generalize h : Procedure.perform Action.read next = procedure at was
      cases was with
      | all fresh =>
        unfold newsProcedure at h
        split at h
        · split at h <;> cases h
        · split at h
          · exact goesOn _ _ _ ‹_› (.start trace requestId request) h
          · split at h
            · cases h
            · split at h <;> cases h
      | goesOn isFollow was => exact goesOn _ _ _ isFollow was h
      | ends => cases h
      | posted => cases h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg (List.map (·.2)) posts.symm
    · rw [posts]; exact once
    · rw [posts, events]; exact arrivals
    · intro otherId procedure isLeft
      rw [events]
      unfold App.Pending.set at isLeft
      split at isLeft
      · subst otherId
        cases isLeft
        exact ⟨request, arrived, mine⟩
      · exact others grows (by rw [posts]; exact fun _ => .inl) otherId ‹_› procedure isLeft
    · intro otherId response mem
      rw [events] at mem ⊢
      exact (told _ _ mem).imp_right fun ⟨request, arrived, was⟩ =>
        ⟨request, arrived, was.later grows⟩

theorem facts (run : (newsApp page).Run trace state pending) (wf : Wf (httpEvents trace)) :
    Facts trace state pending := by
  induction run with
  | start =>
    exact ⟨rfl, List.nodup_nil, by simp [postsOf], by simp, by simp [httpEvents]⟩
  | requestArrives requestId request run ih =>
    rw [httpEvents_append, httpEvents_http] at wf
    have facts := ih ((wf_append _ _).1 wf).1
    refine facts.http _ (fun otherId procedure isLeft => ?_) (fun _ _ h => by cases h)
    unfold App.Pending.set at isLeft
    split at isLeft
    · subst otherId
      cases isLeft
      refine .inr ⟨request, rfl, rfl, fun message mem => ?_⟩
      obtain ⟨request', arrived, -⟩ := facts.arrived _ mem
      exact (req_fresh wf).1 _ arrived
    · exact .inl isLeft
  | refusedArrives requestId why run ih =>
    rw [httpEvents_append, httpEvents_http] at wf
    exact (ih ((wf_append _ _).1 wf).1).http _ (fun _ _ => .inl) (fun _ _ h => by cases h)
  | actionHappens run left step ih =>
    rw [httpEvents_append, httpEvents_action, List.append_nil] at wf
    exact (ih wf).action left step
  | responseLeaves run left ih =>
    rw [httpEvents_append, httpEvents_http] at wf
    refine (ih ((wf_append _ _).1 wf).1).http _ (fun otherId procedure isLeft => ?_)
      (fun _ _ h => by cases h; exact .inr left)
    unfold App.Pending.set at isLeft
    split at isLeft
    · cases isLeft
    · exact .inl isLeft
  | refusalLeaves run bad ih =>
    rw [httpEvents_append, httpEvents_http] at wf
    exact (ih ((wf_append _ _).1 wf).1).http _ (fun _ _ => .inl)
      (fun _ _ h => by cases h; exact .inl ⟨_, bad⟩)
  | environmentActs _ change => exact change.elim

/-! ## The theorem -/

theorem with_requests {posts : List (ReqId × Bytes)} {P : ReqId → Request → Prop}
    (each : ∀ post ∈ posts, ∃ request, P post.1 request ∧ request.body = post.2) :
    ∃ requests : List (ReqId × Request), posts = requests.map (fun post => (post.1, post.2.body)) ∧
      ∀ post ∈ requests, P post.1 post.2 := by
  induction posts with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons post posts ih =>
    obtain ⟨request, here, body⟩ := each post List.mem_cons_self
    obtain ⟨requests, rfl, there⟩ := ih fun post mem => each post (List.mem_cons_of_mem _ mem)
    refine ⟨(post.1, request) :: requests, by simp [body], ?_⟩
    intro post' mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact here
    · exact there post' mem

theorem IsFollow.not_post (isFollow : IsFollow request) : ¬ IsPost request := fun isPost =>
  absurd (isFollow.1.symm.trans isPost.1) (by decide)

theorem newsProcedure_follow (isFollow : IsFollow request) :
    newsProcedure page request = follow 1000 (lastSeen request) [] := by
  unfold newsProcedure
  rw [ite_eq_right isFollow.not_post, ite_eq_left isFollow]

/-- What the client of a request that reads along has, at the moment when `A` has done `trace`. -/
theorem shown_of_shows {stream : List StreamEvent}
    (shows : (newsApp page).Shows trace stream) (wf : Wf (httpEvents trace))
    (arrived : .req requestId request ∈ httpEvents trace) (isFollow : IsFollow request) :
    ∃ start, shownOf stream requestId <+: eventsAfter start (boardOf trace) ∧
      (start = lastSeen request ∨
        start = 0 ∧ ∃ before, .req requestId request ∈ httpEvents before ∧
          (boardOf before).length < lastSeen request ∧
          ∀ earlier, earlier <+: trace → .req requestId request ∉ httpEvents earlier →
            earlier <+: before) := by
  rcases shows.shown requestId with nothing | ⟨there, rest, response, rfl, could, -, begins⟩
  · exact ⟨_, nothing ▸ List.nil_prefix, .inl rfl⟩
  obtain ⟨own, _, _, isOwn, run⟩ := could
  have unseen : httpEvents own = [] := by
    refine List.filterMap_eq_nil_iff.2 fun item mem => ?_
    obtain ⟨_, _, _, rfl⟩ := isOwn item mem
    rfl
  have events : httpEvents (there ++ own) = httpEvents there := by
    rw [httpEvents_append, unseen, List.append_nil]
  have wfThere : Wf (httpEvents there) := by
    rw [httpEvents_append] at wf; exact ((wf_append _ _).1 wf).1
  have only {request' : Request} (arrived' : .req requestId request' ∈ httpEvents there) :
      request' = request :=
    req_unique wf (by rw [httpEvents_append]; exact List.mem_append_left _ arrived') arrived
  obtain ⟨_, _, run, ⟨left, -⟩ | ⟨⟨why, bad⟩, -⟩⟩ := run.last
  case inr =>
    rw [events] at bad
    exact absurd (by rw [httpEvents_append]; exact List.mem_append_left _ bad)
      (not_bad_of_req wf arrived why)
  have known := facts run (events ▸ wfThere)
  obtain ⟨request', arrived', was⟩ := known.left _ _ left
  rw [events] at arrived'
  cases only arrived'
  cases was.told with
  | atOnce h => rw [newsProcedure_follow isFollow] at h; cases h
  | posted isPost => exact absurd isPost isFollow.not_post
  | @events seen sent _ so =>
  obtain ⟨start, sentBegins, from_⟩ := so.shown
  -- this request posts nothing
  have same : boardOf (there ++ own) = boardOf there := by
    have none : postsOf own = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun post mem => ?_
      obtain ⟨item, isItem, isPost⟩ := List.mem_filterMap.1 mem
      obtain ⟨action, result, before, rfl⟩ := isOwn item isItem
      cases action with
      | read => cases isPost
      | post message =>
        cases isPost
        obtain ⟨request'', arrived'', isPost, -⟩ := known.arrived (requestId, message)
          (by rw [postsOf_append]; exact List.mem_append_right _ mem)
        rw [events] at arrived''
        cases only arrived''
        exact isFollow.not_post isPost
    simp [boardOf, postsOf_append, none]
  refine ⟨start, begins.trans (sentBegins.trans (eventsAfter_grows _ ?_)), ?_⟩
  · rw [same]; exact boardOf_grows (List.prefix_append _ _)
  refine from_.imp_right fun ⟨zero, before, isBefore, arrivedBefore, fewer⟩ =>
    ⟨zero, before, arrivedBefore, fewer, fun earlier isEarlier notYet => ?_⟩
  have later {trace trace' : List (TraceItem (newsApp page))} (grows : trace <+: trace')
      (arrived : .req requestId request ∈ httpEvents trace) :
      .req requestId request ∈ httpEvents trace' := by
    obtain ⟨rest, rfl⟩ := grows
    rw [httpEvents_append]; exact List.mem_append_left _ arrived
  have first : earlier <+: there :=
    (List.prefix_or_prefix_of_prefix isEarlier (List.prefix_append there rest)).resolve_right
      fun h => notYet (later h arrived')
  exact (List.prefix_or_prefix_of_prefix (first.trans (List.prefix_append _ own)) isBefore).resolve_right
    fun h => notYet (later h arrivedBefore)

/-- At every moment there is one list of messages that explains what all clients have. -/
theorem explained {stream : List StreamEvent} (wf : Wf (wholeOf stream))
    (produces : (newsApp page).ProducesStream stream) : ∃ board, Explains board stream := by
  obtain ⟨trace, state, pending, run, shows⟩ := produces
  obtain ⟨moment, atMoment, grows, last⟩ := shows.moments
  have events {now : List StreamEvent} (isNow : now <+: stream) :
      wholeOf now = wire (httpEvents (moment now)) := (atMoment now isNow).wholeOf_eq
  have wfNow {now : List StreamEvent} (isNow : now <+: stream) :
      Wf (httpEvents (moment now)) := by
    rw [← wf_wire, ← events isNow]
    obtain ⟨rest, rfl⟩ := isNow
    rw [wholeOf_append] at wf
    exact ((wf_append _ _).1 wf).1
  have known {now : List StreamEvent} (isNow : now <+: stream) :
      ∃ state pending, Facts (moment now) state pending := by
    have isTrace : moment now <+: trace := by
      obtain ⟨rest, rfl⟩ := isNow
      exact (grows now rest List.prefix_rfl).trans last
    obtain ⟨rest, rfl⟩ := isTrace
    obtain ⟨_, _, run⟩ := run.prefix
    exact ⟨_, _, facts run (wfNow isNow)⟩
  refine ⟨fun now => boardOf (moment now), ?_, ?_, ?_, ?_⟩
  · exact fun before between isNow => boardOf_grows (grows before between isNow)
  · intro now isNow
    obtain ⟨_, _, known⟩ := known isNow
    obtain ⟨requests, posts, each⟩ := with_requests
      (P := fun requestId request => .req requestId request ∈ wholeOf now ∧ IsPost request ∧
        IsLine request.body) (posts := postsOf (moment now)) fun post mem => by
      obtain ⟨request, arrived, isPost, isLine, body⟩ := known.arrived post mem
      exact ⟨request, ⟨events isNow ▸ mem_wire_req.2 arrived, isPost, isLine⟩, body⟩
    refine ⟨requests, ?_, ?_, each⟩
    · simp [boardOf, posts]
    · have once := known.once
      rw [posts] at once
      rw [List.map_map] at once
      exact once
  · intro now requestId request response isNow arrived isPost answered status
    obtain ⟨_, _, known⟩ := known isNow
    rw [events isNow] at arrived answered
    have arrived := mem_wire_req.1 arrived
    obtain ⟨_, _, onWire⟩ := List.append_of_mem answered
    obtain ⟨before, response, after, whole, -, rfl, -⟩ := wire_split onWire
    rw [Response.onWire_status] at status
    have answered : .resp requestId response ∈ httpEvents (moment now) := by rw [whole]; simp
    -- a response to `POST` has its body
    have body : (response.onWire (methodIn before requestId)).body = response.body := by
      have wfBefore : Wf (before ++ .resp requestId response :: after) := whole ▸ wfNow isNow
      have asked : .req requestId request ∈ before := by
        obtain ⟨wfBefore, more⟩ := (wf_append _ _).1 wfBefore
        rcases arrived_of_resp ((wf_append (before ++ [.resp requestId response]) after).1
            (by simpa using whole ▸ wfNow isNow)).1 (i := requestId) (v := response) (by simp)
          with ⟨request', h⟩ | ⟨why, h⟩
        · have h : .req requestId request' ∈ before := by simpa using h
          cases req_unique (wfNow isNow) (by rw [whole]; exact List.mem_append_left _ h) arrived
          exact h
        · have h : .bad requestId why ∈ before := by simpa using h
          exact absurd (by rw [whole]; exact List.mem_append_left _ h)
            (not_bad_of_req (wfNow isNow) arrived why)
      rw [methodIn_req ((wf_append _ _).1 wfBefore).1 asked, isPost.1]
      rfl
    rw [body]
    rcases known.told _ _ answered with ⟨why, bad⟩ | ⟨request', arrived', told⟩
    · exact absurd bad (not_bad_of_req (wfNow isNow) arrived why)
    cases req_unique (wfNow isNow) arrived' arrived
    cases told with
    | atOnce h =>
      unfold newsProcedure at h
      rw [ite_eq_left isPost] at h
      split at h
      · cases h
      · cases h; cases status
    | events isFollow => exact absurd isPost isFollow.not_post
    | posted _ was =>
      obtain ⟨before, after, posts, rfl⟩ := was
      exact ⟨before.map (·.2), after.map (·.2), by simp [boardOf, posts], by simp [created]⟩
  · intro before requestId request between isNow isFollow
    have arrived : .req requestId request ∈
        httpEvents (moment (before ++ .whole (.req requestId request) :: between)) := by
      rw [← mem_wire_req, ← events isNow]
      simp [wholeOf]
    obtain ⟨start, begins, from_⟩ :=
      shown_of_shows (atMoment _ isNow) (wfNow isNow) arrived isFollow
    refine ⟨start, from_.imp_right fun ⟨zero, there, _, fewer, earlier⟩ => ⟨zero, ?_⟩, begins⟩
    refine Nat.lt_of_le_of_lt (boardOf_grows (earlier _ (grows _ _ isNow) fun already => ?_)).length_le
      fewer
    -- the request arrives after `before`
    have isBefore : before <+: stream := (List.prefix_append _ _).trans isNow
    rw [← mem_wire_req, ← events isBefore] at already
    have wfAll := (wf_wire _).2 (wfNow isNow)
    rw [← events isNow, show before ++ .whole (.req requestId request) :: between =
      before ++ [.whole (.req requestId request)] ++ between by simp, wholeOf_append] at wfAll
    have wfThen := ((wf_append _ _).1 wfAll).1
    rw [wholeOf_append] at wfThen
    exact (req_fresh wfThen).1 _ already

end Wandler.News
