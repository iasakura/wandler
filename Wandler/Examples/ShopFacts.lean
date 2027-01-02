/-
Facts about the runs of the shop (`Wandler/Examples/Shop.lean`), for the theorems in
`Wandler/Examples/ShopHistory.lean`.

There is one idea in them. What an action learns about a token or an order stays true: a token
belongs to one login for ever (`same_session`), and an order keeps its amount and its outcome
(`HasAmount`, `IsSettled`). So two requests that learn something about the same order learn the
same, whichever of them acts first (`LearnedBy.now`), and a later one finds what the earlier one has
learned (`LearnedBy.later`). The same is so for the jobs, with which the shop goes on with orders by
itself: an action is by an `Actor`, which is a request or a job.
-/
module

public import Wandler.App.JobFacts
public import Wandler.Examples.Shop
public import Wandler.Http.UrlFacts
public import Wandler.Json.EncodeFacts

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## What a request does -/

section requests
variable {provider : Provider} {request : Request}

/-- The only route that matches a request gets it. -/
theorem routedProcedure_only {Action Result : Type}
    {routes : List (Route (RouteProcedure Action Result))} (unambiguous : Unambiguous routes)
    {segments : List Bytes} (path : request.pathSegments = some segments)
    {route : Route (RouteProcedure Action Result)} (mem : route ∈ routes)
    (isMatch : route.matches request.method segments)
    (only : ∀ other ∈ routes, other.matches request.method segments → other = route) :
    routedProcedure routes request = route.handler request (route.pattern.values segments) := by
  obtain ⟨chosen, found⟩ :=
    Option.isSome_iff_exists.1 (chosenRoute_isSome unambiguous mem isMatch)
  obtain ⟨mem', isMatch', -⟩ := chosenRoute_spec found
  cases only chosen mem' isMatch'
  unfold routedProcedure routing
  simp only [path, found]

theorem routes_unambiguous : Unambiguous (routes provider) := by
  simp only [Unambiguous, routes, List.pairwise_cons]
  simp [ascii]; decide

theorem procedure_login {user : UserName} (method : request.method = ascii "POST")
    (path : request.pathSegments = some [ascii "login", user]) (nonempty : user ≠ []) :
    routedProcedure (routes provider) request = actOnce (.login user request.body ·) := by
  refine (routedProcedure_only (route := (routes provider)[0]'(by simp [routes]))
    routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, Pattern.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values]

theorem procedure_login_empty (path : request.pathSegments = some [ascii "login", []]) :
    routedProcedure (routes provider) request =
      .respond { status := 404, body := ascii "Not Found\n" } := by
  unfold routedProcedure routing
  simp [path, chosenRoute, allowedMethods, routes, Route.matches, Pattern.matches,
    PatternSegment.matches, ascii]

theorem procedure_logout (method : request.method = ascii "POST")
    (path : request.pathSegments = some [ascii "logout"]) :
    routedProcedure (routes provider) request =
      withToken request fun token => actOnce (.logout token ·) := by
  refine (routedProcedure_only (route := (routes provider)[1]'(by simp [routes]))
    routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method]
  · simp [routes, Route.matches, Pattern.matches, method, ascii]
  · simp [routes]

theorem procedure_place {key : OrderKey} (method : request.method = ascii "PUT")
    (path : request.pathSegments = some [ascii "orders", key]) (nonempty : key ≠ []) :
    routedProcedure (routes provider) request = withToken request fun token =>
      if IsKey key ∧ IsAmount request.body then placeProcedure provider token key request.body
      else .respond badRequest := by
  refine (routedProcedure_only (route := (routes provider)[2]'(by simp [routes]))
    routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values]

theorem procedure_read {key : OrderKey} (method : request.method = ascii "GET")
    (path : request.pathSegments = some [ascii "orders", key]) (nonempty : key ≠ []) :
    routedProcedure (routes provider) request = withToken request fun token =>
      if IsKey key then actOnce (.read token key ·) else .respond badRequest := by
  refine (routedProcedure_only (route := (routes provider)[3]'(by simp [routes]))
    routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, Pattern.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values]

theorem procedure_list (method : request.method = ascii "GET")
    (path : request.pathSegments = some [ascii "orders"]) :
    routedProcedure (routes provider) request = withToken request fun token =>
      match pageOf request with
      | some page => actOnce (.list token page ·)
      | none => .respond badRequest := by
  refine (routedProcedure_only (route := (routes provider)[4]'(by simp [routes]))
    routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · rfl

theorem procedure_health (method : request.method = ascii "GET")
    (path : request.pathSegments = some [ascii "healthz"]) :
    routedProcedure (routes provider) request = actOnce fun _ => .health := by
  refine (routedProcedure_only (route := (routes provider)[5]'(by simp [routes]))
    routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · simp [routes]

/-- What a request may ask for. Whatever it does, it does with the user name, the password, the token
and the amount that came with it. Nothing is said of the time. -/
def Asks (request : Request) : Action → Prop
  | .clock => True
  | .login user password _ =>
    request.method = ascii "POST" ∧ request.pathSegments = some [ascii "login", user] ∧
      request.body = password
  | .logout token _ =>
    request.method = ascii "POST" ∧ request.pathSegments = some [ascii "logout"] ∧
      tokenOf request = token
  | .place token key amount _ =>
    request.method = ascii "PUT" ∧ request.pathSegments = some [ascii "orders", key] ∧ key ≠ [] ∧
      tokenOf request = token ∧ request.body = amount ∧ IsKey key ∧ IsAmount amount
  | .settle _ key _ =>
    request.method = ascii "PUT" ∧ request.pathSegments = some [ascii "orders", key] ∧ key ≠ []
  | .read token key _ =>
    request.method = ascii "GET" ∧ request.pathSegments = some [ascii "orders", key] ∧
      tokenOf request = token ∧ IsKey key
  | .list token page _ =>
    request.method = ascii "GET" ∧ request.pathSegments = some [ascii "orders"] ∧
      tokenOf request = token ∧ pageOf request = some page
  | .health => request.method = ascii "GET" ∧ request.pathSegments = some [ascii "healthz"]
  | .find _ _ => False

/-- The responses to a request that takes no action. -/
def TakesNoAction (response : Response) : Prop :=
  response = Result.refused.response ∨ response = badRequest ∨ IsMuxResponse response

/-- The cases of what a request does. -/
inductive ShopRequest (provider : Provider) (request : Request) : ShopProcedure → Prop
  | once {action : Seconds → Action} : (∀ now : Seconds, Asks request (action now)) →
      (∀ (now now' : Seconds) (token : Token) (key : OrderKey) (amount : Amount),
        action now ≠ .place token key amount now') →
      (∀ (now : Seconds) (tenant : TenantName) (key : OrderKey) (outcome : Outcome),
        action now ≠ .settle tenant key outcome) →
      ShopRequest provider request (actOnce action)
  | place {key : OrderKey} :
      (∀ now : Seconds, Asks request (.place (tokenOf request) key request.body now)) →
      ShopRequest provider request (placeProcedure provider (tokenOf request) key request.body)
  | respond {response : Response} : TakesNoAction response →
      ShopRequest provider request (.respond response)

theorem procedure_cases (provider : Provider) (request : Request) :
    ShopRequest provider request (routedProcedure (routes provider) request) := by
  rcases routedProcedure_cases (routes provider) request with
    ⟨route, mem, values, ⟨method, segments, path, hmatch, rfl⟩, does⟩ | ⟨response, isMux, does⟩
  · rw [does]
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨user, rfl, -, value⟩ := Pattern.matches_constant_named hmatch
      dsimp only; rw [value]
      exact .once (fun _ => ⟨method, path, rfl⟩) (by simp) (by simp)
    · dsimp only [withToken]
      split
      · exact .respond (.inl rfl)
      · exact .once (fun _ => ⟨method, by rw [path, Pattern.matches_constant hmatch], rfl⟩) (by simp)
          (by simp)
    rotate_left 2
    · dsimp only [withToken]
      split
      · exact .respond (.inl rfl)
      split
      · next page isPage =>
        exact .once (fun _ => ⟨method, by rw [path, Pattern.matches_constant hmatch], rfl, isPage⟩)
          (by simp) (by simp)
      · exact .respond (.inr (.inl rfl))
    · exact .once (fun _ => ⟨method, by rw [path, Pattern.matches_constant hmatch]⟩) (by simp)
        (by simp)
    all_goals
      obtain ⟨key, rfl, nonempty, value⟩ := Pattern.matches_constant_named hmatch
      dsimp only [withToken]; rw [value]
      split
      · exact .respond (.inl rfl)
      split
    · next valid => exact .place fun _ => ⟨method, path, nonempty, rfl, rfl, valid.1, valid.2⟩
    · exact .respond (.inr (.inl rfl))
    · next isKey => exact .once (fun _ => ⟨method, path, rfl, isKey⟩) (by simp) (by simp)
    · exact .respond (.inr (.inl rfl))
  · rw [does]; exact .respond (.inr (.inr isMux))

end requests

/-! ## How far a procedure has got -/

section procedures
variable {provider : Provider} {possible : CallAction Action → CallResult Result → Prop}
  {token : Token} {key : OrderKey}
  {amount : Amount} {rest : ShopProcedure}

/-- What is left of a procedure that acts once more and answers, at the time `now`. -/
inductive AnswerAt (possible : CallAction Action → CallResult Result → Prop) (now : Seconds)
    (action : Action) : ShopProcedure → Prop
  | start : AnswerAt possible now action (answer now action)
  | answered {result : Result} : possible (.own action) (.own result) →
      AnswerAt possible now action (.respond (result.responseAt now))
  | failed : AnswerAt possible now action (.respond Result.unavailable.response)

theorem answerAt {now : Seconds} {action : Action}
    (follows : (answer now action).Follows possible rest) : AnswerAt possible now action rest := by
  rcases Procedure.Follows.head follows with rfl | ⟨result, happened, follows⟩
  · exact .start
  · cases result <;> cases Procedure.Follows.of_respond follows
    · exact .answered happened
    all_goals exact .failed

/-- A procedure that reads the clock first has not done that yet, or goes on with what it has read, or
there was nothing to read. -/
theorem atTime_cases {next : Seconds → ShopProcedure}
    (follows : (atTime next).Follows possible rest) :
    rest = atTime next ∨ (∃ now : Seconds, (next now).Follows possible rest) ∨
      rest = .respond Result.unavailable.response := by
  rcases Procedure.Follows.head follows with rfl | ⟨result, -, follows⟩
  · exact .inl rfl
  · cases result with
    | own result =>
      cases result with
      | time now => exact .inr (.inl ⟨now, follows⟩)
      | _ => exact .inr (.inr (Procedure.Follows.of_respond follows))
    | _ => exact .inr (.inr (Procedure.Follows.of_respond follows))

/-- What is left of a procedure that reads the clock and acts once. -/
inductive OnceAt (possible : CallAction Action → CallResult Result → Prop)
    (action : Seconds → Action) : ShopProcedure → Prop
  | start : OnceAt possible action (actOnce action)
  | acts {now : Seconds} {rest : ShopProcedure} : AnswerAt possible now (action now) rest →
      OnceAt possible action rest
  | failed : OnceAt possible action (.respond Result.unavailable.response)

theorem onceAt {action : Seconds → Action} (follows : (actOnce action).Follows possible rest) :
    OnceAt possible action rest := by
  rcases atTime_cases follows with rfl | ⟨now, follows⟩ | rfl
  · exact .start
  · exact .acts (answerAt follows)
  · exact .failed

/-- The call with which the provider is asked to charge an order. -/
def chargeCall (provider : Provider) (tenant : TenantName) (key : OrderKey) (amount : Amount) : Call :=
  httpCall provider.address (chargeRequest provider tenant key amount)

/-- The bytes `received`, which came back from the provider, have a response in them that says `outcome`. -/
def Says (received : Bytes) (outcome : Outcome) : Prop :=
  ∃ response : Response, readAnswer (ascii "PUT") received = some response ∧
    outcomeOf response = some outcome

/-- What the shop does with what came back when it has asked the provider for the second time. -/
def afterSecond (tenant : TenantName) (key : OrderKey) (next : Result → ShopProcedure) :
    Option Bytes → ShopProcedure :=
  fun received => settleProcedure tenant key next (received.bind (readAnswer (ascii "PUT")))

/-- What it does after the first time. If there is no response, it asks a second time. -/
def afterFirst (provider : Provider) (tenant : TenantName) (key : OrderKey) (amount : Amount)
    (next : Result → ShopProcedure) : Option Bytes → ShopProcedure :=
  fun received => match received.bind (readAnswer (ascii "PUT")) with
    | some response => settleProcedure tenant key next (some response)
    | none => .ask (chargeCall provider tenant key amount) (afterSecond tenant key next)

/-- `after` is what the shop does with what came back, after the first time or the second. -/
inductive AfterAsking (provider : Provider) (tenant : TenantName) (key : OrderKey) (amount : Amount)
    (next : Result → ShopProcedure) : (after : Option Bytes → ShopProcedure) → Prop
  | first : AfterAsking provider tenant key amount next (afterFirst provider tenant key amount next)
  | second : AfterAsking provider tenant key amount next (afterSecond tenant key next)

/-- The shop settles the order, if the provider has said what has become of it, or asks a second time. -/
theorem AfterAsking.cases {provider : Provider} {tenant : TenantName}
    {next : Result → ShopProcedure} {after : Option Bytes → ShopProcedure}
    (isAfter : AfterAsking provider tenant key amount next after) (received : Option Bytes) :
    after received = settleProcedure tenant key next (received.bind (readAnswer (ascii "PUT"))) ∨
      after received =
        .ask (chargeCall provider tenant key amount) (afterSecond tenant key next) := by
  cases isAfter with
  | second => exact .inl rfl
  | first =>
    unfold afterFirst
    split
    · next same => rw [same]; exact .inl rfl
    · exact .inr rfl

theorem chargeProcedure_eq {provider : Provider} {tenant : TenantName}
    (askable : (chargeRequest provider tenant key amount).Askable provider.address)
    (next : Result → ShopProcedure) :
    chargeProcedure provider tenant key amount next =
      .ask (chargeCall provider tenant key amount) (afterFirst provider tenant key amount next) := by
  have idempotent : (chargeRequest provider tenant key amount).Idempotent := by
    change ascii "PUT" ∈ _; decide
  unfold chargeProcedure Procedure.askHttp Procedure.askHttpOnce
  rw [ite_eq_left askable]
  congr 1
  funext received
  unfold afterFirst
  change (match received.bind (readAnswer (ascii "PUT")) with
    | some response => settleProcedure tenant key next (some response)
    | none => if (chargeRequest provider tenant key amount).Idempotent then _ else _) = _
  split
  · rfl
  · rw [ite_eq_left idempotent, ite_eq_left askable]; rfl

/-- If the tenant has a name that is not allowed in a path, nobody is asked. -/
theorem chargeProcedure_refused {provider : Provider} {tenant : TenantName}
    (refused : ¬ (chargeRequest provider tenant key amount).Askable provider.address)
    (next : Result → ShopProcedure) :
    chargeProcedure provider tenant key amount next = next (.charge tenant) := by
  unfold chargeProcedure Procedure.askHttp Procedure.askHttpOnce
  simp only [ite_eq_right refused, ite_self]
  rfl

/-- What is left when the provider is asked for an order and `next` goes on with the result, and
what has happened until then. -/
inductive ChargeAt (provider : Provider) (possible : CallAction Action → CallResult Result → Prop)
    (tenant : TenantName) (key : OrderKey) (amount : Amount) (next : Result → ShopProcedure) :
    ShopProcedure → Prop
  | asks {after : Option Bytes → ShopProcedure} :
      (chargeRequest provider tenant key amount).Askable provider.address →
      ChargeAt provider possible tenant key amount next
        (.ask (chargeCall provider tenant key amount) after)
  | waits {number : Nat} {after : Option Bytes → ShopProcedure} :
      ChargeAt provider possible tenant key amount next (.await number after)
  /-- Without an answer that the shop understands. -/
  | unanswered {rest : ShopProcedure} : (next (.charge tenant)).Follows possible rest →
      ChargeAt provider possible tenant key amount next rest
  | settles {number : Nat} {received : Bytes} {outcome : Outcome} {rest : ShopProcedure} :
      (chargeRequest provider tenant key amount).Askable provider.address →
      possible (.start (chargeCall provider tenant key amount)) (.started number) →
      possible (.finish number) (.answered received) → Says received outcome →
      (act (.settle tenant key outcome) next).Follows possible rest →
      ChargeAt provider possible tenant key amount next rest

theorem chargeAt {tenant : TenantName} {next : Result → ShopProcedure}
    (follows : (chargeProcedure provider tenant key amount next).Follows possible rest) :
    ChargeAt provider possible tenant key amount next rest := by
  by_cases askable : (chargeRequest provider tenant key amount).Askable provider.address
  case neg => rw [chargeProcedure_refused askable] at follows; exact .unanswered follows
  rw [chargeProcedure_eq askable] at follows
  -- one call: what came back settles the order, or the rest is as `again` says
  have asked {after : Option Bytes → ShopProcedure}
      (again : ∀ received : Option Bytes, (after received).Follows possible rest →
        after received = settleProcedure tenant key next (received.bind (readAnswer (ascii "PUT"))) ∨
          ChargeAt provider possible tenant key amount next rest)
      (follows : (Procedure.ask (chargeCall provider tenant key amount) after).Follows possible rest) :
      ChargeAt provider possible tenant key amount next rest := by
    have unanswered (follows : (after none).Follows possible rest) :
        ChargeAt provider possible tenant key amount next rest := by
      rcases again none follows with same | done
      · rw [same] at follows; exact .unanswered follows
      · exact done
    rcases Procedure.Follows.head follows with rfl | ⟨result, started, follows⟩
    · exact .asks askable
    cases result with
    | started number =>
      rcases Procedure.Follows.head follows with rfl | ⟨result, finished, follows⟩
      · exact .waits
      cases result with
      | answered received =>
        rcases again (some received) follows with same | done
        rotate_left
        · exact done
        change (after (some received)).Follows possible rest at follows
        rw [same, Option.bind_some] at follows
        unfold settleProcedure at follows
        split at follows
        · next outcome understood =>
          obtain ⟨response, read, says⟩ := Option.bind_eq_some_iff.1 understood
          exact .settles askable started finished ⟨response, read, says⟩ follows
        · exact .unanswered follows
      | _ => exact unanswered follows
    | _ => exact unanswered follows
  refine asked (fun received follows => ?_) follows
  rcases AfterAsking.cases (.first (provider := provider) (amount := amount)) received with same | same
  · exact .inl same
  · rw [same] at follows
    exact .inr (asked (fun _ _ => .inl rfl) follows)

/-- What is left of a job, and what has happened until then. -/
inductive JobAt (provider : Provider) (possible : CallAction Action → CallResult Result → Prop)
    (tenant : TenantName) (key : OrderKey) : ShopProcedure → Prop
  | start : JobAt provider possible tenant key (jobProcedure provider (tenant, key))
  | charges {amount : Amount} {rest : ShopProcedure} :
      possible (.own (.find tenant key)) (.own (.order ⟨amount, .placed⟩)) →
      ChargeAt provider possible tenant key amount (fun _ => .done) rest →
      JobAt provider possible tenant key rest
  | ended {response : Response} : JobAt provider possible tenant key (.respond response)

theorem jobAt {tenant : TenantName}
    (follows : (jobProcedure provider (tenant, key)).Follows possible rest) :
    JobAt provider possible tenant key rest := by
  rcases Procedure.Follows.head follows with rfl | ⟨result, found, follows⟩
  · exact .start
  cases result with
  | own result =>
    cases result with
    | order order =>
      obtain ⟨amount, _ | _⟩ := order
      · exact .charges found (chargeAt follows)
      · cases Procedure.Follows.of_respond follows; exact .ended
    | _ => cases Procedure.Follows.of_respond follows; exact .ended
  | _ => cases Procedure.Follows.of_respond follows; exact .ended

/-- What is left of a `PUT`, and what has happened until then. -/
inductive PlaceAt (provider : Provider) (possible : CallAction Action → CallResult Result → Prop)
    (token : Token) (key : OrderKey) (amount : Amount) : ShopProcedure → Prop
  | start : PlaceAt provider possible token key amount (placeProcedure provider token key amount)
  | places {now : Seconds} {next : CallResult Result → ShopProcedure} :
      PlaceAt provider possible token key amount
        (.perform (.own (.place token key amount now)) next)
  | answered {now : Seconds} {result : Result} :
      possible (.own (.place token key amount now)) (.own result) →
      PlaceAt provider possible token key amount (.respond (result.responseAt now))
  | failed : PlaceAt provider possible token key amount (.respond Result.unavailable.response)
  | asks {now : Seconds} {tenant : TenantName} {after : Option Bytes → ShopProcedure} :
      possible (.own (.place token key amount now)) (.own (.charge tenant)) →
      (chargeRequest provider tenant key amount).Askable provider.address →
      PlaceAt provider possible token key amount (.ask (chargeCall provider tenant key amount) after)
  | waits {number : Nat} {after : Option Bytes → ShopProcedure} :
      PlaceAt provider possible token key amount (.await number after)
  | settles {now : Seconds} {tenant : TenantName} {number : Nat} {received : Bytes}
      {outcome : Outcome} {rest : ShopProcedure} :
      possible (.own (.place token key amount now)) (.own (.charge tenant)) →
      (chargeRequest provider tenant key amount).Askable provider.address →
      possible (.start (chargeCall provider tenant key amount)) (.started number) →
      possible (.finish number) (.answered received) → Says received outcome →
      AnswerAt possible now (.settle tenant key outcome) rest →
      PlaceAt provider possible token key amount rest

theorem placeAt (follows : (placeProcedure provider token key amount).Follows possible rest) :
    PlaceAt provider possible token key amount rest := by
  rcases atTime_cases follows with rfl | ⟨now, follows⟩ | rfl
  · exact .start
  rotate_left
  · exact .failed
  rcases Procedure.Follows.head follows with rfl | ⟨result, placed, follows⟩
  · exact .places
  cases result with
  | own result =>
    cases result with
    | charge tenant =>
      cases chargeAt follows with
      | asks askable => exact .asks placed askable
      | waits => exact .waits
      | settles askable started finished says follows =>
        exact .settles placed askable started finished says (answerAt follows)
      | unanswered follows =>
        cases Procedure.Follows.of_respond follows
        exact .answered placed
    | _ =>
      cases Procedure.Follows.of_respond follows
      exact .answered placed
  | _ =>
    cases Procedure.Follows.of_respond follows
    exact .failed

end procedures

/-! ## What an action learns stays true -/

/-- Some order is at `place`, a tenant and a key, and has this amount. -/
def HasAmount (place : TenantName × OrderKey) (amount : Amount) (state : State) : Prop :=
  ∃ orderState : OrderState, state.orders !! place = some ⟨amount, orderState⟩

/-- Some order is at `place`, and is settled so. -/
def IsSettled (place : TenantName × OrderKey) (outcome : Outcome) (state : State) : Prop :=
  ∃ amount : Amount, state.orders !! place = some ⟨amount, .settled outcome⟩

theorem order_known {place : TenantName × OrderKey} {amount : Amount} {outcome : Outcome}
    {state : State} (hasAmount : HasAmount place amount state)
    (isSettled : IsSettled place outcome state) :
    state.orders !! place = some ⟨amount, .settled outcome⟩ := by
  obtain ⟨orderState, here⟩ := hasAmount
  obtain ⟨amount', here'⟩ := isSettled
  rw [here] at here'
  cases here'
  exact here

/-- No action of the shop undoes `fact`. -/
def Lasts (settings : Settings) (fact : State → Prop) : Prop :=
  ∀ (before after : State) (action : Action) (result : Result),
    Step settings before action result after → fact before → fact after

section steps
variable {settings : Settings} {before after : State} {action : Action} {result : Result}

theorem hasAmount_lasts (place : TenantName × OrderKey) (amount : Amount) :
    Lasts settings (HasAmount place amount) := by
  rintro before after action result step ⟨orderState, here⟩
  cases step with
  | @place _ key _ tenant _ _ none =>
    refine ⟨orderState, ?_⟩
    rw [GMap.lookup_insert_ne _ _ (fun same => by rw [same, here] at none; cases none)]
    exact here
  | @settle tenant key _ outcome placed =>
    unfold HasAmount
    rw [GMap.lookup_insert_eq_iff]
    split
    · next same =>
      rw [same, here] at placed
      cases placed
      exact ⟨_, rfl⟩
    · exact ⟨_, here⟩
  | _ => exact ⟨_, here⟩

theorem isSettled_lasts (place : TenantName × OrderKey) (outcome : Outcome) :
    Lasts settings (IsSettled place outcome) := by
  rintro before after action result step ⟨amount, here⟩
  refine ⟨amount, ?_⟩
  cases step with
  | place _ none =>
    rw [GMap.lookup_insert_ne _ _ (fun same => by rw [same, here] at none; cases none)]
    exact here
  | settle placed =>
    rw [GMap.lookup_insert_ne _ _ (fun same => by rw [same, here] at placed; cases placed)]
    exact here
  | _ => exact here

/-- Once a digest is that of a session of `user`, it is that or of no session, and the time when the
session will be over stays the same. -/
theorem session_lasts (digest : Digest) (user : UserName) (ends : Seconds) :
    Lasts settings fun state =>
      state.sessions !! digest = some (.of user ends) ∨ state.sessions !! digest = some .ended := by
  intro before after action result step here
  cases step with
  | login _ unused =>
    rw [GMap.lookup_insert_ne _ _ (fun same => by
      rw [same] at unused; rcases here with here | here <;> rw [unused] at here <;> cases here)]
    exact here
  | logout _ _ | expired _ _ _ =>
    rw [GMap.lookup_insert_eq_iff]
    split
    · exact .inr rfl
    · exact here
  | _ => exact here

theorem ended_lasts (digest : Digest) :
    Lasts settings fun state => state.sessions !! digest = some .ended := by
  intro before after action result step here
  cases step with
  | login _ unused =>
    rw [GMap.lookup_insert_ne _ _ (fun same => by rw [same, here] at unused; cases unused)]
    exact here
  | logout _ _ | expired _ _ _ =>
    rw [GMap.lookup_insert_eq_iff]
    split
    · rfl
    · exact here
  | _ => exact here

theorem State.tenantOf_eq {state : State} {token : Token} {now : Seconds} {tenant : TenantName} :
    state.tenantOf settings token now = some tenant ↔
      ∃ (user : UserName) (ends : Seconds),
        state.sessions !! settings.digest token = some (.of user ends) ∧
        now < ends ∧ settings.tenantOf user = some tenant := by
  unfold State.tenantOf
  split
  · next user ends session =>
    constructor
    · intro h
      split at h
      · next notOver => exact ⟨user, ends, session, notOver, h⟩
      · cases h
    · rintro ⟨_, _, same, notOver, here⟩
      cases session.symm.trans same
      rw [ite_eq_left notOver]; exact here
  · next none =>
    constructor
    · intro h; cases h
    · rintro ⟨user, ends, session, -⟩; exact absurd session (none user ends)

end steps

/-! ## Runs -/

/-- The status and the body say what the shop understands. -/
theorem outcomeOf_iff {response : Response} {outcome : Outcome} :
    outcomeOf response = some outcome ↔
      (response.status = 200 ∨ response.status = 201) ∧
        ∃ members : List (Bytes × Json), Json.IsText 128 response.body (.object members) ∧
          (ascii "state", .string outcome.text) ∈ members := by
  unfold outcomeOf
  by_cases status : response.status = 200 ∨ response.status = 201
  rotate_left
  · simp [status]
  simp only [status, ite_true, true_and]
  have says (state : Option Bytes) :
      (match state with
        | some state =>
          if state = Outcome.paid.text then some Outcome.paid
          else if state = Outcome.declined.text then some .declined
          else none
        | none => none) = some outcome ↔ state = some outcome.text := by
    have differ : Outcome.paid.text ≠ Outcome.declined.text := by decide
    cases state with
    | none => simp
    | some state =>
      by_cases paid : state = Outcome.paid.text
      · subst paid; cases outcome <;> simp [differ]
      by_cases declined : state = Outcome.declined.text
      · subst declined; cases outcome <;> simp [differ.symm]
      · cases outcome <;> simp [paid, declined]
  refine (says _).trans ⟨fun found => ?_, fun ⟨members, isText, member⟩ => ?_⟩
  · obtain ⟨value, found, isString⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨answer, parsed, found⟩ := Option.bind_eq_some_iff.1 found
    have isText := Json.parse_eq_some.1 parsed
    cases answer with
    | object members =>
      cases value with
      | string text =>
        cases isString
        exact ⟨members, isText, isText.lookup_iff.1 found⟩
      | _ => cases isString
    | _ => cases found
  · rw [Json.parse_eq_some.2 isText, Option.bind_some, isText.lookup_iff.2 member]
    rfl

section runs
variable {settings : Settings} {provider : Provider} {initial : State}
  {trace : List (TraceItem (app settings provider initial))}
  {state : AppState} {pending : (app settings provider initial).Pending}
  {actor : Actor}

/-- In `trace`, `actor`, a request or a job, took an action of the shop when the state of the shop
was `stateBefore`. -/
def DidBy (trace : List (TraceItem (app settings provider initial))) (actor : Actor)
    (action : Action) (result : Result) (stateBefore : State) : Prop :=
  ∃ before : AppState, before.value.value = stateBefore ∧
    ∃ item ∈ trace, item.IsBy (jobProcedure provider) actor (.own action) (.own result) before

/-- In `trace`, the request `requestId` took an action of the shop, in the state `stateBefore`. -/
abbrev Did (trace : List (TraceItem (app settings provider initial))) (requestId : ReqId)
    (action : Action) (result : Result) (stateBefore : State) : Prop :=
  DidBy trace (.request requestId) action result stateBefore

theorem DidBy.append {action : Action} {result : Result} {stateBefore : State}
    (did : DidBy trace actor action result stateBefore)
    (trace' : List (TraceItem (app settings provider initial))) :
    DidBy (trace ++ trace') actor action result stateBefore :=
  let ⟨before, same, item, here, acts⟩ := did
  ⟨before, same, item, List.mem_append_left _ here, acts⟩

theorem did_of_mem {requestId : ReqId} {action : Action} {result : Result} {before : AppState}
    (here : .action requestId (.own action) (.own result) before ∈ trace) :
    Did trace requestId action result before.value.value :=
  ⟨before, rfl, _, here, rfl⟩

theorem didBy_of_performed {action : Action} {result : Result}
    (performed : PerformedBy (jobProcedure provider) trace actor (.own action) (.own result)) :
    ∃ stateBefore : State, DidBy trace actor action result stateBefore :=
  let ⟨item, here, before, acts⟩ := performed; ⟨_, before, rfl, item, here, acts⟩

theorem did_of_performed {requestId : ReqId} {action : Action} {result : Result}
    (performed : Performed trace requestId (.own action) (.own result)) :
    ∃ stateBefore : State, Did trace requestId action result stateBefore :=
  didBy_of_performed (performedBy_request.2 performed)

/-- Every action is allowed in the state in which it is taken. -/
theorem DidBy.step (run : (app settings provider initial).Run trace state pending)
    {action : Action} {result : Result} {stateBefore : State}
    (did : DidBy trace actor action result stateBefore) :
    ∃ stateAfter : State, Step settings stateBefore action result stateAfter := by
  obtain ⟨before, rfl, item, here, acts⟩ := did
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, _, _, -, -, -, step⟩ := run.at_action_by acts
  cases step with
  | own step => exact ⟨_, step⟩

/-- What a job does: it finds its order, and settles it with what the provider has answered to the
call for the amount that it has found. -/
theorem DidBy.by_job (run : (app settings provider initial).Run trace state pending) {number : Nat}
    {action : Action} {result : Result} {stateBefore : State}
    (did : DidBy trace (.job number) action result stateBefore) :
    ∃ (tenant : TenantName) (key : OrderKey), action = .find tenant key ∨
      ∃ (outcome : Outcome) (amount : Amount) (stateAtFind : State),
        action = .settle tenant key outcome ∧
        DidBy trace (.job number) (.find tenant key) (.order ⟨amount, .placed⟩) stateAtFind ∧
        (chargeRequest provider tenant key amount).Askable provider.address ∧
          ∃ received : Bytes, Says received outcome ∧
            (⟨chargeCall provider tenant key amount, .answered received⟩ : Called) ∈ state.calls := by
  obtain ⟨before, rfl, item, here, acts⟩ := did
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, _, next, -, does, follows, -⟩ := run.at_action_by acts
  cases does with
  | @job _ job _ _ =>
  obtain ⟨tenant, key⟩ := job
  refine ⟨tenant, key, ?_⟩
  generalize isLeft : Procedure.perform (CallAction.own action) next = left at follows
  cases jobAt follows with
  | start => unfold jobProcedure act at isLeft; cases isLeft; exact .inl rfl
  | ended => cases isLeft
  | charges found charges =>
    cases charges with
    | asks _ | waits => cases isLeft
    | unanswered follows => cases isLeft.trans (Procedure.Follows.of_respond follows)
    | settles askable started finished says follows =>
      rcases Procedure.Follows.head follows with same | ⟨_, _, follows⟩
      · cases isLeft.trans same
        obtain ⟨stateAtFind, found⟩ := didBy_of_performed (found.append _)
        obtain ⟨status, called⟩ := run.started_by (started.append _)
        obtain ⟨call, called'⟩ := run.answered_by (finished.append _)
        rw [called] at called'
        cases called'
        exact .inr ⟨_, _, stateAtFind, rfl, found, askable, _, says, List.mem_of_getElem? called⟩
      · rename_i result _
        cases result <;> cases isLeft.trans (Procedure.Follows.of_respond follows)

/-- What the request asked for. -/
theorem DidBy.asked (run : (app settings provider initial).Run trace state pending)
    {requestId : ReqId}
    {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace requestId action result stateBefore) :
    ∃ request : Request, .req requestId request ∈ httpEvents trace ∧ Asks request action := by
  obtain ⟨before, -, _, here, rfl⟩ := did
  refine run.action_allowed (allowed := fun request (action : CallAction Action) =>
    ∀ own : Action, action = .own own → Asks request own) (fun request => ?_) here |>.imp
    fun request => And.imp_right fun asks => asks _ rfl
  have cases := procedure_cases provider request
  change (routedProcedure (routes provider) request).AllActions _
  generalize routedProcedure (routes provider) request = procedure at cases
  have acts {now : Seconds} {action : Action} (asks : Asks request action) :
      (answer now action).AllActions fun action => ∀ own : Action, action = .own own →
        Asks request own :=
    ⟨fun _ same => by cases same; exact asks, fun result => by cases result <;> trivial⟩
  have timed {next : Seconds → ShopProcedure}
      (all : ∀ now : Seconds, (next now).AllActions fun action => ∀ own : Action,
        action = .own own → Asks request own) :
      (atTime next).AllActions fun action => ∀ own : Action, action = .own own →
        Asks request own := by
    refine ⟨fun _ same => by cases same; trivial, fun result => ?_⟩
    cases result with
    | own result => cases result with
      | time now => exact all now
      | _ => trivial
    | _ => trivial
  cases cases with
  | once asks _ _ => exact timed fun now => acts (asks now)
  | respond => trivial
  | @place key asks =>
    refine timed fun now => ⟨fun _ same => by cases same; exact asks now, fun result => ?_⟩
    have asks := asks now
    have settles (tenant : TenantName) (answer : Option Response) :
        (settleProcedure tenant key (respondAt now) answer).AllActions fun action => ∀ own : Action,
          action = .own own → Asks request own := by
      unfold settleProcedure
      split
      · exact acts ⟨asks.1, asks.2.1, asks.2.2.1⟩
      · trivial
    have asked {call : Call} {after : Option Bytes → ShopProcedure}
        (ok : ∀ received : Option Bytes, (after received).AllActions fun action => ∀ own : Action,
          action = .own own → Asks request own) :
        (Procedure.ask call after).AllActions fun action => ∀ own : Action,
          action = .own own → Asks request own := by
      refine ⟨(fun _ same => by cases same), fun result => ?_⟩
      cases result with
      | started number =>
        refine ⟨(fun _ same => by cases same), fun result => ?_⟩
        cases result <;> exact ok _
      | _ => exact ok none
    cases result with
    | own result =>
      cases result with
      | charge tenant =>
        change (chargeProcedure _ _ _ _ _).AllActions _
        by_cases askable : (chargeRequest provider tenant key request.body).Askable provider.address
        · rw [chargeProcedure_eq askable]
          refine asked fun received => ?_
          rcases AfterAsking.cases .first received with same | same <;> rw [same]
          · exact settles tenant _
          · exact asked fun _ => settles tenant _
        · rw [chargeProcedure_refused askable]; trivial
      | _ => trivial
    | _ => trivial

/-- `actor`, a request or a job, has learned `fact`: it was true after an action of `actor`. -/
def LearnedBy (trace : List (TraceItem (app settings provider initial))) (actor : Actor)
    (fact : State → Prop) : Prop :=
  ∃ (action : Action) (result : Result) (stateBefore : State),
    DidBy trace actor action result stateBefore ∧
      ∀ stateAfter : State, Step settings stateBefore action result stateAfter → fact stateAfter

/-- The request has learned `fact`. -/
abbrev Learned (trace : List (TraceItem (app settings provider initial))) (requestId : ReqId)
    (fact : State → Prop) : Prop :=
  LearnedBy trace (.request requestId) fact

/-- What somebody has learned is true from then on. -/
theorem LearnedBy.now {fact : State → Prop} (learned : LearnedBy trace actor fact)
    (lasts : Lasts settings fact)
    (run : (app settings provider initial).Run trace state pending) : fact state.value.value := by
  obtain ⟨action, result, _, ⟨before, rfl, item, here, acts⟩, known⟩ := learned
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  rw [List.append_cons] at run
  refine App.Run.stable_by (fun state : WithCalls State => fact state.value)
    (fun _ _ _ _ step held => ?_) (fun _ _ run => ?_) run
  · cases step with
    | own step => exact lasts _ _ _ _ step held
    | _ => exact held
  · obtain ⟨_, _, _, ⟨-, nobody⟩ | ⟨_, _, _, acts', step⟩⟩ := run.last_item
    · exact absurd acts (nobody _ _ _ _)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := acts.unique acts'
      refine known _ ?_
      change Step _ (WithCalls.withoutJobs _).value _ _ _
      generalize WithCalls.withoutJobs _ = after at step ⊢
      generalize WithCalls.withoutJobs _ = before at step ⊢
      cases step with
      | own step => exact step

/-- So it is true in the state in which somebody else acts later. -/
theorem LearnedBy.later {fact : State → Prop}
    {trace' : List (TraceItem (app settings provider initial))} {later : Actor}
    (learned : LearnedBy trace actor fact) (lasts : Lasts settings fact)
    (run : (app settings provider initial).Run (trace ++ trace') state pending) {action : Action}
    {result : Result} {stateBefore : State} (did : DidBy trace' later action result stateBefore) :
    fact stateBefore := by
  obtain ⟨before, rfl, item, here, acts⟩ := did
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  rw [← List.append_assoc] at run
  obtain ⟨_, _, _, _, run, -, -, -⟩ := run.at_action_by acts
  obtain ⟨action, result, stateBefore, did, known⟩ := learned
  exact LearnedBy.now ⟨action, result, stateBefore, did.append past, known⟩ lasts run

/-! ### Tokens -/

theorem DidBy.login_learns {requestId : ReqId} {user : UserName} {password : Password}
    {token : Token} {start : Seconds} {stateBefore : State}
    (did : Did trace requestId (.login user password start) (.issued token) stateBefore) :
    Learned trace requestId fun state =>
      state.sessions !! settings.digest token = some (.of user (start + settings.lifetime)) ∨
        state.sessions !! settings.digest token = some .ended :=
  ⟨_, _, _, did, fun stateAfter step => by cases step; exact .inl (GMap.lookup_insert _ _ _)⟩

theorem DidBy.logout_learns {requestId : ReqId} {token : Token} {now : Seconds}
    {stateBefore : State}
    (did : Did trace requestId (.logout token now) .loggedOut stateBefore) :
    Learned trace requestId fun state => state.sessions !! settings.digest token = some .ended :=
  ⟨_, _, _, did, fun stateAfter step => by cases step; exact GMap.lookup_insert _ _ _⟩

/-- A token is issued to one user, until one time. Whoever acts with it, or with another token that has
the same digest, at any time, acts as this user, and finds the time that is computed from that of the
login. -/
theorem same_session (run : (app settings provider initial).Run trace state pending)
    {loginId requestId : ReqId} {user other : UserName} {password : Password} {token : Token}
    {start ends : Seconds}
    {action : Action} {result : Result} {stateAtLogin stateBefore : State}
    (issued : Did trace loginId (.login user password start) (.issued token) stateAtLogin)
    (did : Did trace requestId action result stateBefore)
    (session : stateBefore.sessions !! settings.digest token = some (.of other ends)) :
    other = user ∧ ends = start + settings.lifetime := by
  obtain ⟨before, rfl, _, here, rfl⟩ := did
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨atLogin, rfl, _, here', rfl⟩ := issued
  rcases List.mem_append.1 here' with early | late
  · -- the login came first
    have := (did_of_mem early).login_learns.later (session_lasts _ user _) run
      (did_of_mem List.mem_cons_self)
    rw [session] at this
    rcases this with h | h <;> cases h
    exact ⟨rfl, rfl⟩
  exfalso
  have unused {stateAfter : State} (step : Step settings atLogin.value.value
      (.login user password start) (.issued token) stateAfter) :
      atLogin.value.value.sessions !! settings.digest token = none := by
    cases step; assumption
  rcases List.mem_cons.1 late with same | late
  · cases same
    obtain ⟨_, step⟩ := (did_of_mem here).step run
    rw [unused step] at session
    cases session
  · -- the action came first, and the token was in use
    obtain ⟨_, step⟩ := (did_of_mem here').step run
    rw [List.append_cons] at run
    have := LearnedBy.later (trace := past ++ [_]) (actor := .request requestId)
      (fact := fun state =>
        state.sessions !! settings.digest token = some (.of other ends) ∨
          state.sessions !! settings.digest token = some .ended)
      ⟨action, result, _, did_of_mem (List.mem_append_right _ (List.mem_singleton.2 rfl)),
        fun _ step => session_lasts _ other ends _ _ _ _ step (.inl session)⟩
      (session_lasts _ other ends) run (did_of_mem late)
    rw [unused step] at this
    rcases this with h | h <;> cases h

/-- A token that was issued is not issued again, nor is another one with the same digest. -/
theorem not_issued_again {past rest : List (TraceItem (app settings provider initial))}
    (run : (app settings provider initial).Run (past ++ rest) state pending)
    {loginId loginId' : ReqId}
    {user user' : UserName} {password password' : Password} {token token' : Token}
    {start start' : Seconds} {stateBefore stateBefore' : State}
    (same : settings.digest token = settings.digest token')
    (issued : Did past loginId (.login user password start) (.issued token) stateBefore)
    (issued' : Did rest loginId' (.login user' password' start') (.issued token') stateBefore') :
    False := by
  have used := issued.login_learns.later (session_lasts _ user _) run issued'
  obtain ⟨_, step⟩ := DidBy.step run (let ⟨before, isBefore, item, here, acts⟩ := issued'
    ⟨before, isBefore, item, List.mem_append_right _ here, acts⟩)
  cases step with
  | login _ fresh => rw [same, fresh] at used; rcases used with h | h <;> cases h

/-- So a token is issued by one login, and so are all tokens with its digest. -/
theorem issued_once (run : (app settings provider initial).Run trace state pending)
    {loginId loginId' : ReqId}
    {user user' : UserName} {password password' : Password} {token token' : Token}
    {start start' : Seconds} {stateBefore stateBefore' : State}
    (same : settings.digest token = settings.digest token')
    (issued : Did trace loginId (.login user password start) (.issued token) stateBefore)
    (issued' : Did trace loginId' (.login user' password' start') (.issued token') stateBefore') :
    loginId = loginId' ∧ user = user' ∧ start = start' := by
  obtain ⟨before, rfl, _, here, rfl⟩ := issued
  obtain ⟨before', rfl, _, here', rfl⟩ := issued'
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  rcases List.mem_append.1 here' with early | late
  · exact (not_issued_again run same.symm (did_of_mem early) (did_of_mem List.mem_cons_self)).elim
  rcases List.mem_cons.1 late with isSame | late
  · cases isSame; exact ⟨rfl, rfl, rfl⟩
  · rw [List.append_cons] at run
    exact (not_issued_again run same
      (did_of_mem (List.mem_append_right _ (List.mem_singleton.2 rfl))) (did_of_mem late)).elim

/-- The run before an action. -/
theorem DidBy.before (run : (app settings provider initial).Run trace state pending)
    {requestId : ReqId}
    {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace requestId action result stateBefore) :
    ∃ (past rest : List (TraceItem (app settings provider initial))) (before : AppState)
      (pendingBefore : (app settings provider initial).Pending)
      (next : CallResult Result → ShopProcedure),
      trace = past ++ .action requestId (.own action) (.own result) before :: rest ∧
      (app settings provider initial).Run past before pendingBefore ∧
      before.value.value = stateBefore ∧
      pendingBefore requestId = some (.perform (.own action) next) := by
  obtain ⟨before, same, _, here, rfl⟩ := did
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨pendingBefore, _, next, run, left, -⟩ := run.at_action
  exact ⟨past, rest, before, pendingBefore, next, rfl, run, same, left⟩

theorem run_nil {state : AppState}
    (run : (app settings provider initial).Run [] state pending) :
    state = ⟨⟨initial, []⟩, []⟩ := by
  generalize isEmpty : ([] : List (TraceItem (app settings provider initial))) = trace at run
  cases run with
  | start => rfl
  | _ => simp at isEmpty

/-- What the last item of a run does to the state of the shop: nothing, or it is an action. -/
theorem last_action {item : TraceItem (app settings provider initial)}
    (run : (app settings provider initial).Run (trace ++ [item]) state pending) :
    ∃ (before : AppState) (pendingBefore : (app settings provider initial).Pending),
      (app settings provider initial).Run trace before pendingBefore ∧
      (state.value.value = before.value.value ∨
        ∃ (actor : Actor) (action : Action) (result : Result),
          DidBy (trace ++ [item]) actor action result before.value.value ∧
          Step settings before.value.value action result state.value.value) := by
  obtain ⟨before, pendingBefore, runBefore, moves⟩ := run.last_item
  refine ⟨before, pendingBefore, runBefore, ?_⟩
  change state.withoutJobs.value = _ ∨ ∃ _ _ _, _ ∧ Step _ _ _ _ state.withoutJobs.value
  rcases moves with ⟨same, -⟩ | ⟨actor, action, result, acts, step⟩
  · exact .inl (congrArg WithCalls.value same)
  generalize state.withoutJobs = after at step ⊢
  cases step with
  | @own _ after _ action result step =>
    exact .inr ⟨actor, action, result,
      ⟨before, rfl, item, List.mem_append_right _ (List.mem_singleton.2 rfl), acts⟩, step⟩
  | _ => exact .inl rfl

/-- Every session comes from a login with the right password, whose token has its digest. -/
theorem session_from_login (noSessions : ∀ digest : Digest, initial.sessions !! digest = none)
    (run : (app settings provider initial).Run trace state pending) {digest : Digest}
    {user : UserName} {ends : Seconds}
    (session : state.value.value.sessions !! digest = some (.of user ends)) :
    ∃ (loginId : ReqId) (password : Password) (start : Seconds) (stateBefore : State)
      (token : Token), settings.accepts user password ∧ settings.digest token = digest ∧
      Did trace loginId (.login user password start) (.issued token) stateBefore := by
  induction trace using snocInduction generalizing state pending with
  | nil => rw [run_nil run, noSessions] at session; cases session
  | snoc trace item ih =>
    obtain ⟨before, _, runBefore, moves⟩ := last_action run
    have old (session : before.value.value.sessions !! digest = some (.of user ends)) :=
      (ih runBefore session).imp fun _ => Exists.imp fun _ => Exists.imp fun _ =>
        Exists.imp fun _ => Exists.imp fun _ => And.imp_right (And.imp_right (·.append [item]))
    rcases moves with same | ⟨actor, action, result, did, step⟩
    · rw [same] at session; exact old session
    generalize state.value.value = after at step session
    cases step with
    | @login user' password token' now right unused =>
      simp only at session
      rw [GMap.lookup_insert_eq_iff] at session
      split at session
      · next same =>
        cases session
        cases actor with
        | request requestId => exact ⟨requestId, password, now, _, token', right, same, did⟩
        | job _ => obtain ⟨_, _, h | ⟨_, _, _, h, -⟩⟩ := did.by_job run <;> cases h
      · exact old session
    | logout _ _ | expired _ _ _ =>
      simp only at session
      rw [GMap.lookup_insert_eq_iff] at session
      split at session
      · cases session
      · exact old session
    | _ => exact old session

/-! ### Orders -/

/-- Every order comes from a `PUT` with its amount, with a token of its tenant. -/
theorem order_from_place (noOrders : ∀ place, initial.orders !! place = none)
    (run : (app settings provider initial).Run trace state pending) {tenant : TenantName}
    {key : OrderKey}
    {order : Order} (here : state.value.value.orders !! (tenant, key) = some order) :
    ∃ (requestId : ReqId) (token : Token) (now : Seconds) (stateBefore : State),
      Did trace requestId (.place token key order.amount now) (.charge tenant) stateBefore ∧
      stateBefore.tenantOf settings token now = some tenant := by
  induction trace using snocInduction generalizing state pending order with
  | nil => rw [run_nil run, noOrders] at here; cases here
  | snoc trace item ih =>
    obtain ⟨before, _, runBefore, moves⟩ := last_action run
    have old {order' : Order} (here : before.value.value.orders !! (tenant, key) = some order')
        (same : order'.amount = order.amount) :=
      (ih runBefore here).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ =>
        And.imp_left fun did => (same ▸ did).append [item]
    rcases moves with same | ⟨actor, action, result, did, step⟩
    · rw [same] at here; exact old here rfl
    generalize state.value.value = after at step here
    cases step with
    | @place token key' amount tenant' now session unused =>
      simp only at here
      rw [GMap.lookup_insert_eq_iff] at here
      split at here
      · next same =>
        cases same; cases here
        cases actor with
        | request requestId => exact ⟨requestId, token, now, _, did, session⟩
        | job _ => obtain ⟨_, _, h | ⟨_, _, _, h, -⟩⟩ := did.by_job run <;> cases h
      · exact old here rfl
    | settle placed =>
      simp only at here
      rw [GMap.lookup_insert_eq_iff] at here
      split at here
      · next same => cases same; cases here; exact old placed rfl
      · exact old here rfl
    | _ => exact old here rfl

/-- Every settled order was settled by an action that said so. -/
theorem settled_from_settle (noOrders : ∀ place, initial.orders !! place = none)
    (run : (app settings provider initial).Run trace state pending) {tenant : TenantName}
    {key : OrderKey}
    {outcome : Outcome} (here : IsSettled (tenant, key) outcome state.value.value) :
    ∃ (actor : Actor) (stateBefore : State),
      DidBy trace actor (.settle tenant key outcome) (.settled outcome) stateBefore := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    obtain ⟨amount, here⟩ := here
    rw [run_nil run, noOrders] at here; cases here
  | snoc trace item ih =>
    obtain ⟨before, _, runBefore, moves⟩ := last_action run
    have old (here : IsSettled (tenant, key) outcome before.value.value) :=
      (ih runBefore here).imp fun _ => Exists.imp fun _ did => did.append [item]
    rcases moves with same | ⟨actor, action, result, did, step⟩
    · rw [same] at here; exact old here
    generalize state.value.value = after at step here
    cases step with
    | place _ _ =>
      obtain ⟨amount, here⟩ := here
      simp only at here
      rw [GMap.lookup_insert_eq_iff] at here
      split at here
      · cases here
      · exact old ⟨_, here⟩
    | settle placed =>
      obtain ⟨amount, here⟩ := here
      simp only at here
      rw [GMap.lookup_insert_eq_iff] at here
      split at here
      · next same => cases same; cases here; exact ⟨actor, _, did⟩
      · exact old ⟨_, here⟩
    | _ => exact old here

/-- A job that finds an order has learned its amount. -/
theorem DidBy.find_learns {tenant : TenantName} {key : OrderKey} {order : Order}
    {stateBefore : State} (did : DidBy trace actor (.find tenant key) (.order order) stateBefore) :
    LearnedBy trace actor (HasAmount (tenant, key) order.amount) :=
  ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, by assumption⟩⟩

/-- The `PUT` that is told to ask the provider has an order with its amount. -/
theorem DidBy.charge_learns (run : (app settings provider initial).Run trace state pending)
    {requestId : ReqId}
    {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName} {now : Seconds}
    {stateBefore : State}
    (did : Did trace requestId (.place token key amount now) (.charge tenant) stateBefore) :
    stateBefore.tenantOf settings token now = some tenant ∧
      Learned trace requestId (HasAmount (tenant, key) amount) := by
  obtain ⟨_, step⟩ := DidBy.step run did
  refine ⟨by cases step <;> assumption, _, _, _, did, fun stateAfter step => ?_⟩
  cases step with
  | place _ _ => exact ⟨_, GMap.lookup_insert _ _ _⟩
  | placeAgain _ here => exact ⟨_, here⟩

/-! ### Calls to the provider -/

/-- Whoever settles an order does it with what the provider has answered to the call for this order
and its amount. -/
theorem settle_from_provider (run : (app settings provider initial).Run trace state pending)
    {tenant : TenantName} {key : OrderKey} {outcome : Outcome} {result : Result}
    {stateBefore : State}
    (did : DidBy trace actor (.settle tenant key outcome) result stateBefore) :
    ∃ amount : Amount, LearnedBy trace actor (HasAmount (tenant, key) amount) ∧
      (chargeRequest provider tenant key amount).Askable provider.address ∧
        ∃ received : Bytes, Says received outcome ∧
          (⟨chargeCall provider tenant key amount, .answered received⟩ : Called) ∈ state.calls := by
  cases actor with
  | job _ =>
    obtain ⟨_, _, h | ⟨_, amount, _, h, found, called⟩⟩ := did.by_job run
    · cases h
    · cases h; exact ⟨amount, found.find_learns, called⟩
  | request requestId =>
  obtain ⟨past, rest, before, pendingBefore, next, rfl, runBefore, -, left⟩ := did.before run
  obtain ⟨request, arrived, follows⟩ := runBefore.pending_follows left
  have inTrace {action : CallAction Action} {got : CallResult Result}
      (performed : Performed past requestId action got) := performed.append
    (TraceItem.action (A := app settings provider initial) requestId
      (.own (.settle tenant key outcome)) (.own result) before :: rest)
  have cases := procedure_cases provider request
  change (routedProcedure (routes provider) request).Follows _ _ at follows
  generalize routedProcedure (routes provider) request = procedure at cases follows
  generalize isSettle : Procedure.perform (CallAction.own (.settle tenant key outcome)) next = left'
    at follows
  cases cases with
  | once _ _ notSettle =>
    cases onceAt follows with
    | start => unfold actOnce atTime act at isSettle; cases isSettle
    | failed => cases isSettle
    | @acts now _ acts =>
      cases acts with
      | start =>
        unfold answer act at isSettle
        simp only [Procedure.perform.injEq, CallAction.own.injEq] at isSettle
        exact absurd isSettle.1.symm (notSettle now tenant key outcome)
      | _ => cases isSettle
  | respond _ => rw [Procedure.Follows.of_respond follows] at isSettle; cases isSettle
  | @place key' asks =>
    cases placeAt follows with
    | start => unfold placeProcedure atTime act at isSettle; cases isSettle
    | settles placed askable started finished says settles =>
      cases settles with
      | start =>
        unfold answer act at isSettle
        cases isSettle
        obtain ⟨stateAtPlace, placed⟩ := did_of_performed (inTrace placed)
        refine ⟨request.body, (placed.charge_learns run).2, askable, _, says, ?_⟩
        obtain ⟨status, here⟩ := run.started_by (performedBy_request.2 (inTrace started))
        obtain ⟨call, here'⟩ := run.answered_by (performedBy_request.2 (inTrace finished))
        rw [here] at here'
        simp only [Option.some.injEq, Called.mk.injEq] at here'
        obtain ⟨-, rfl⟩ := here'
        exact List.mem_of_getElem? here
      | _ => cases isSettle
    | _ => cases isSettle

/-- Whoever calls the provider has learned that there is an order, and sends the request to charge this
order with its amount. -/
theorem call_for_order (run : (app settings provider initial).Run trace state pending)
    {called : Called} (made : called ∈ state.calls) :
    ∃ (actor : Actor) (tenant : TenantName) (key : OrderKey) (amount : Amount),
      LearnedBy trace actor (HasAmount (tenant, key) amount) ∧
      (chargeRequest provider tenant key amount).Askable provider.address ∧
      called.call = chargeCall provider tenant key amount := by
  obtain ⟨actor, number, _, here, _, acts⟩ := run.caller_by made
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, _, next, -, does, follows, -⟩ := run.at_action_by acts
  refine ⟨actor, ?_⟩
  generalize isStart : Procedure.perform (CallAction.start called.call) next = left at follows
  cases does with
  | @job _ job _ _ =>
    cases jobAt follows with
    | start => unfold jobProcedure act at isStart; cases isStart
    | ended => cases isStart
    | charges found charges =>
      cases charges with
      | asks askable =>
        unfold Procedure.ask at isStart
        simp only [Procedure.perform.injEq, CallAction.start.injEq] at isStart
        obtain ⟨_, found⟩ := didBy_of_performed (found.append _)
        exact ⟨_, _, _, found.find_learns, askable, isStart.1⟩
      | waits => cases isStart
      | unanswered follows => cases isStart.trans (Procedure.Follows.of_respond follows)
      | settles _ _ _ _ follows =>
        rcases Procedure.Follows.head follows with same | ⟨result, _, follows⟩
        · cases isStart.trans same
        · cases result <;> cases isStart.trans (Procedure.Follows.of_respond follows)
  | @request _ request arrived =>
  have cases := procedure_cases provider request
  generalize routedProcedure (routes provider) request = procedure at cases follows
  cases cases with
  | once _ _ _ =>
    cases onceAt follows with
    | start => unfold actOnce atTime act at isStart; cases isStart
    | failed => cases isStart
    | acts acts =>
      cases acts with
      | start => unfold answer act at isStart; cases isStart
      | _ => cases isStart
  | respond _ => rw [Procedure.Follows.of_respond follows] at isStart; cases isStart
  | @place key asks =>
    cases placeAt follows with
    | start => unfold placeProcedure atTime act at isStart; cases isStart
    | @asks _ tenant _ placed askable =>
      unfold Procedure.ask at isStart
      simp only [Procedure.perform.injEq, CallAction.start.injEq] at isStart
      obtain ⟨_, placed⟩ := didBy_of_performed (placed.append _)
      exact ⟨tenant, key, _, (placed.charge_learns run).2, askable, isStart.1⟩
    | settles _ _ _ _ _ settles =>
      cases settles with
      | start => unfold answer act at isStart; cases isStart
      | _ => cases isStart
    | _ => cases isStart

/-! ### Answers -/

section answers
variable {requestId : ReqId} {request : Request} {response : Response}

/-- The response to a request is computed from what the request has done. -/
theorem answer_explained (run : (app settings provider initial).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    (sent : .resp requestId response ∈ httpEvents trace) :
    (routedProcedure (routes provider) request).Reaches (Performed trace requestId) response := by
  rcases run.response_explained requestId response sent with
    ⟨why, bad, -⟩ | ⟨request', arrived', reaches⟩
  · exact absurd bad (not_bad_of_req wf arrived why)
  · cases req_unique wf arrived arrived'
    exact reaches

theorem timeField_injective {now now' : Seconds} (same : timeField now = timeField now') :
    now = now' := by
  have h := congrArg (fun field : Field => Bytes.toNat? field.value) same
  simpa only [timeField, Bytes.toNat?_ofNat, Option.some.injEq] using h

theorem sessionCookie_ne_timeField (token : Token) (now : Seconds) :
    sessionCookie token ≠ timeField now := fun same =>
  absurd (congrArg (fun field : Field => field.name.length) same) (by simp [sessionCookie,
    timeField, ascii])

/-- The response to a request with one action is that to its result, or says that there is none. -/
theorem once_answered {action : Seconds → Action}
    (reaches : (actOnce action).Reaches (Performed trace requestId) response) :
    response = Result.unavailable.response ∨
      ∃ (now : Seconds) (result : Result) (stateBefore : State),
        Did trace requestId (action now) result stateBefore ∧ response = result.responseAt now := by
  unfold Procedure.Reaches at reaches
  generalize isResponse : Procedure.respond response = rest at reaches
  cases onceAt reaches with
  | start => unfold actOnce atTime act at isResponse; cases isResponse
  | failed => cases isResponse; exact .inl rfl
  | acts acts =>
    cases acts with
    | start => unfold answer act at isResponse; cases isResponse
    | answered happened =>
      cases isResponse
      obtain ⟨stateBefore, did⟩ := did_of_performed happened
      exact .inr ⟨_, _, stateBefore, did, rfl⟩
    | failed => cases isResponse; exact .inl rfl

/-- A login that sets a cookie has issued its token, at the time that the response shows. -/
theorem login_answered (run : (app settings provider initial).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    {user : UserName} (method : request.method = ascii "POST")
    (path : request.pathSegments = some [ascii "login", user])
    (sent : .resp requestId response ∈ httpEvents trace) {token : Token}
    (cookie : sessionCookie token ∈ response.fields) :
    ∃ (start : Seconds) (stateBefore : State),
      Did trace requestId (.login user request.body start) (.issued token) stateBefore ∧
      response = (Result.issued token).responseAt start := by
  have reaches := answer_explained run wf arrived sent
  by_cases empty : user = []
  · subst empty
    rw [procedure_login_empty path] at reaches
    cases Procedure.Follows.of_respond reaches
    cases cookie
  rw [procedure_login method path empty] at reaches
  rcases once_answered reaches with failed | ⟨start, result, stateBefore, did, rfl⟩
  · rw [failed] at cookie; cases cookie
  have cookie := (List.mem_cons.1 cookie).resolve_left (sessionCookie_ne_timeField token start)
  obtain ⟨_, step⟩ := DidBy.step run did
  cases step with
  | login _ _ =>
    have same := List.mem_singleton.1 cookie
    simp only [sessionCookie, Field.mk.injEq, true_and] at same
    cases List.append_cancel_left (List.append_cancel_right same)
    exact ⟨start, stateBefore, did, rfl⟩
  | _ => cases cookie

/-- A logout that succeeded has ended the session of its token. -/
theorem logout_answered (run : (app settings provider initial).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    (method : request.method = ascii "POST") (path : request.pathSegments = some [ascii "logout"])
    (sent : .resp requestId response ∈ httpEvents trace) (ok : response.status = 200) :
    Learned trace requestId fun state =>
      state.sessions !! settings.digest (tokenOf request) = some .ended := by
  have reaches := answer_explained run wf arrived sent
  rw [procedure_logout method path] at reaches
  unfold withToken at reaches
  split at reaches
  · cases Procedure.Follows.of_respond reaches; cases ok
  rcases once_answered reaches with failed | ⟨now, result, stateBefore, did, rfl⟩
  · rw [failed] at ok; cases ok
  obtain ⟨_, step⟩ := DidBy.step run did
  cases step with
  | logout _ _ => exact did.logout_learns
  | _ => cases ok

/-- The responses that say nothing about an order: they have the status and the body of one of
these. -/
def Refused (response : Response) : Prop :=
  ∃ refusal ∈ [badRequest, Result.refused.response, Result.unavailable.response],
    response.status = refusal.status ∧ response.body = refusal.body

instance (response : Response) : Decidable (Refused response) := by
  unfold Refused; infer_instance

/-- The time changes nothing. -/
theorem Refused.at {result : Result} (refused : Refused result.response) (now : Seconds) :
    Refused (result.responseAt now) := refused

theorem Refused.status {response : Response} (refused : Refused response) :
    response.status ∈ [400, 403, 503] := by
  obtain ⟨refusal, mem, same, -⟩ := refused
  rw [same]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide

theorem Refused.status_ne {response : Response} (refused : Refused response) {status : Nat}
    (other : status ∉ [400, 403, 503]) : response.status ≠ status :=
  fun same => other (same ▸ refused.status)

/-- What the answer to a `GET` of the order `key` says: what the request has read. -/
inductive ReadAnswer (settings : Settings)
    (trace : List (TraceItem (app settings provider initial)))
    (requestId : ReqId) (token : Token) (key : OrderKey) : Response → Prop
  | refused {response : Response} : Refused response →
      ReadAnswer settings trace requestId token key response
  | missing {tenant : TenantName} {now : Seconds} {stateBefore : State} :
      Did trace requestId (.read token key now) .missing stateBefore →
      stateBefore.tenantOf settings token now = some tenant →
      stateBefore.orders !! (tenant, key) = none →
      ReadAnswer settings trace requestId token key (Result.missing.responseAt now)
  | shown {tenant : TenantName} {now : Seconds} {stateBefore : State} {order : Order} :
      Did trace requestId (.read token key now) (.order order) stateBefore →
      stateBefore.tenantOf settings token now = some tenant →
      stateBefore.orders !! (tenant, key) = some order →
      ReadAnswer settings trace requestId token key ((Result.order order).responseAt now)

theorem read_answered (run : (app settings provider initial).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    {key : OrderKey} (method : request.method = ascii "GET")
    (path : request.pathSegments = some [ascii "orders", key]) (nonempty : key ≠ [])
    (sent : .resp requestId response ∈ httpEvents trace) :
    ReadAnswer settings trace requestId (tokenOf request) key response := by
  have reaches := answer_explained run wf arrived sent
  rw [procedure_read method path nonempty] at reaches
  unfold withToken at reaches
  split at reaches
  · cases Procedure.Follows.of_respond reaches; exact .refused (by decide)
  split at reaches
  · rcases once_answered reaches with failed | ⟨now, result, stateBefore, did, rfl⟩
    · exact .refused (by rw [failed]; decide)
    obtain ⟨_, step⟩ := DidBy.step run did
    cases step with
    | read session here => exact .shown did session here
    | readMissing session none => exact .missing did session none
    | _ => exact .refused (.at (by decide) _)
  · cases Procedure.Follows.of_respond reaches; exact .refused (by decide)

/-- What the answer to a `PUT` of the order `key` says: what the request has done. -/
inductive PlaceAnswer (settings : Settings)
    (trace : List (TraceItem (app settings provider initial)))
    (requestId : ReqId) (token : Token) (key : OrderKey) (amount : Amount) : Response → Prop
  | refused {response : Response} : Refused response →
      PlaceAnswer settings trace requestId token key amount response
  | conflict {tenant : TenantName} {now : Seconds} {stateBefore : State} :
      Did trace requestId (.place token key amount now) .conflict stateBefore →
      stateBefore.tenantOf settings token now = some tenant →
      PlaceAnswer settings trace requestId token key amount (Result.conflict.responseAt now)
  /-- The order was settled before. -/
  | settled {tenant : TenantName} {now : Seconds} {stateBefore : State} {outcome : Outcome} :
      Did trace requestId (.place token key amount now) (.settled outcome) stateBefore →
      stateBefore.tenantOf settings token now = some tenant →
      stateBefore.orders !! (tenant, key) = some ⟨amount, .settled outcome⟩ →
      PlaceAnswer settings trace requestId token key amount
        ((Result.settled outcome).responseAt now)
  | pending {tenant : TenantName} {now : Seconds} {stateBefore : State} :
      Did trace requestId (.place token key amount now) (.charge tenant) stateBefore →
      PlaceAnswer settings trace requestId token key amount ((Result.charge tenant).responseAt now)
  /-- This request has settled the order, or has found it settled when it had the provider's
  answer. -/
  | settles {tenant : TenantName} {now : Seconds} {stateBefore : State} {outcome : Outcome} :
      Did trace requestId (.place token key amount now) (.charge tenant) stateBefore →
      Learned trace requestId (IsSettled (tenant, key) outcome) →
      PlaceAnswer settings trace requestId token key amount
        ((Result.settled outcome).responseAt now)

theorem place_answered (run : (app settings provider initial).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    {key : OrderKey} (method : request.method = ascii "PUT")
    (path : request.pathSegments = some [ascii "orders", key]) (nonempty : key ≠ [])
    (sent : .resp requestId response ∈ httpEvents trace) :
    PlaceAnswer settings trace requestId (tokenOf request) key request.body response := by
  have reaches := answer_explained run wf arrived sent
  rw [procedure_place method path nonempty] at reaches
  unfold withToken at reaches
  split at reaches
  · cases Procedure.Follows.of_respond reaches; exact .refused (by decide)
  split at reaches
  case isFalse => cases Procedure.Follows.of_respond reaches; exact .refused (by decide)
  unfold Procedure.Reaches at reaches
  generalize isResponse : Procedure.respond response = rest at reaches
  cases placeAt reaches with
  | start => unfold placeProcedure atTime act at isResponse; cases isResponse
  | places => cases isResponse
  | asks _ _ => cases isResponse
  | waits => cases isResponse
  | failed => cases isResponse; exact .refused (by decide)
  | answered happened =>
    cases isResponse
    obtain ⟨stateBefore, did⟩ := did_of_performed happened
    obtain ⟨_, step⟩ := DidBy.step run did
    cases step with
    | place _ _ => exact .pending did
    | placeAgain _ _ => exact .pending did
    | placeSettled session here => exact .settled did session here
    | placeConflict session _ _ => exact .conflict did session
    | _ => exact .refused (.at (by decide) _)
  | settles placed _ _ _ _ settles =>
    obtain ⟨stateBefore, placed⟩ := did_of_performed placed
    cases settles with
    | start => unfold answer act at isResponse; cases isResponse
    | failed => cases isResponse; exact .refused (by decide)
    | answered happened =>
      cases isResponse
      obtain ⟨stateAtSettle, did⟩ := did_of_performed happened
      obtain ⟨_, step⟩ := DidBy.step run did
      cases step with
      | settle here =>
        refine .settles placed ⟨_, _, _, did, fun _ step => ?_⟩
        cases step with
        | settle _ => exact ⟨_, GMap.lookup_insert _ _ _⟩
        | settleAgain here => exact ⟨_, here⟩
      | settleAgain here =>
        refine .settles placed ⟨_, _, _, did, fun _ step => ?_⟩
        cases step with
        | settle _ => exact ⟨_, GMap.lookup_insert _ _ _⟩
        | settleAgain here => exact ⟨_, here⟩
      | _ => exact .refused (.at (by decide) _)

end answers

end runs

end Wandler.Shop
