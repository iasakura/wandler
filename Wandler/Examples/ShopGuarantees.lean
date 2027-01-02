/-
What the users of the shop and the payment provider can rely on when they use `cmd/shop`.

The theorems are about all executions of the shop (`ShopExecution`,
Wandler/Examples/ShopNodes.lean): any number of processes, the nodes, run on one database, and each
of them may crash and start again at any time. Each node runs `cmd/shop` or its first version,
`cmd/shopv1`. So the theorems also hold while the shop is updated one process at a time and both
versions run. Every node asks the same payment provider `provider`, which is an address and the key that
the nodes show to it, and lets a session last for `lifetime` seconds. The nodes may differ in their
other settings, such as the address that they listen on.

The nodes do not only answer requests. While they run, they go on by themselves with the orders that
wait for the provider, also those of nodes that have crashed: each node asks for whichever of them
it likes, whenever it likes, and several may ask for the same one. The theorems hold whatever they
do.

`history` has the bytes that went over the clients' connections, and `dialed` those on the
connections that the nodes opened, over all nodes and all their runs. The shop is new: the database
`store` that the nodes start with has users, but no sessions and no orders (`OnlyUsers`,
Wandler/Examples/ShopNodes.lean).

The answer to a `GET` of an order says how it is, and the one to a `GET` of a list, `GET /orders`,
says so of each order of a page. Both tell of orders, so most theorems are about both.

* A login is needed: `order_needs_login`, `refused_without_login`. It is over after a logout:
  `no_order_after_logout`.
* A login is also over after a time, at all nodes: `accepted_in_time`, `no_order_after_refusal`.
  Their clocks may show anything. If one assumes that the clocks are right but for some seconds,
  it is over in real time: `no_order_after_lifetime`.
* Tenants are apart: `order_of_own_tenant`, `list_of_own_tenant`, `other_tenants_change_nothing`.
* One key is one order, whatever crashes: `one_amount`, `one_outcome`, `order_stays`,
  `outcome_stays`.
* Who reads a list page by page misses no order, and sees none twice: `pages_miss_no_order`,
  `pages_in_order`.
* The provider decides, and is asked for nothing but what users have ordered:
  `outcome_needs_provider`, `charges_are_orders`.

An execution may end at any moment, and then `history` and `dialed` have what happened until then.
So the theorems hold at every moment. If an answer has just left and the theorem says that something
is in `history` or in `dialed`, it had happened before the answer left.

To read the theorems, read the first section, the words that it takes from the first sections of
`Wandler/Examples/ShopHistory.lean` and `Wandler/Examples/ShopExpiry.lean`, `IsCharge` and `AnswersWith` in
the former, which nodes there may be
(`Version` in `Wandler/Examples/ShopNodes.lean`), and the statements. The proofs apply the theorems
of these files, which are about the model, to the nodes (`nodes_serve`).

What the theorems do not say:

* They do not say that anybody gets an answer, nor that an order that waits is settled at some time.
* An order that is placed while somebody reads the pages may be in them or not.
* They say what the provider has sent, not that it has charged anybody.
* A token is a number that the model lets be any, and nothing says that it is hard to guess.
  Somebody who guesses the token of a user is that user for the shop.
* The shop keeps the digests of tokens and not the tokens. So a token that nobody got is as good as one
  that a user got, if both have the same digest (`Secret.digest` in `Wandler/Secret/Impl.lean`). No
  theorem here assumes that there are no such tokens, and none says it.
* The database has no passwords but texts made from them, and a password is right if it fits the text of
  the user (`FitsStored` in `Wandler/Examples/ShopStores.lean`). That no other password fits is not said.
* They do not say that a session lasts for its time. A node whose clock is ahead ends it early.
* That a request places no order after a logout is `nothing_placed_after_logout` in
  `Wandler/Examples/ShopHistory.lean`. It is about the run of the model, since a client that gets
  503 is not told what its request did.
-/
module

public import Wandler.Examples.ShopAnswers
public import Wandler.Examples.ShopExpiry
public import Wandler.Examples.ShopNodes
public import Wandler.Examples.ShopTenants

@[expose] public section

noncomputable section

/-! ## Words for what clients and the provider see -/

namespace Wandler.Shop

open Perennial

/-- The requests that have arrived at the nodes and the answers that have left, in the order in
which that happened. They are read from the bytes as HTTP says. -/
abbrev seen (history : List NetEvent) : List Event := httpOf Limits.default history

/-- The shop has answered 200 to the request `logoutId`, which is a logout with `token`. -/
def LoggedOut (history : List NetEvent) (logoutId : ReqId) (token : Token) : Prop :=
  ∃ (logout : Request) (answer : Response),
    .req logoutId logout ∈ seen history ∧ IsLogout logout ∧ tokenOf logout = token ∧
      .resp logoutId answer ∈ seen history ∧ answer.status = 200

/-- A user of `tenant` was told that the tenant has the order `key` with `amount`. The shop
has given the user a token, a request for the order came with this token, and its answer says so. -/
def Told (store : KvStore) (lifetime : Seconds) (history : List NetEvent) (tenant : TenantName)
    (key : OrderKey) (amount : Amount) : Prop :=
  ∃ (requestId : ReqId) (request : Request) (response : Response),
    Answered (settingsOf store lifetime) (seen history) tenant requestId request response ∧
      SaysPlaced key amount request response

/-- A user of `tenant` was told that the order `key` with `amount` is `outcome`, which is `paid` or
`declined`. -/
def ToldOutcome (store : KvStore) (lifetime : Seconds) (history : List NetEvent)
    (tenant : TenantName) (key : OrderKey) (amount : Amount) (outcome : Outcome) : Prop :=
  ∃ (requestId : ReqId) (request : Request) (response : Response),
    Answered (settingsOf store lifetime) (seen history) tenant requestId request response ∧
      SaysSettled key amount outcome request response

/-- A user of `tenant`, who has logged in with the right password, has sent a `PUT` of the order
`key` with `amount`. -/
def Ordered (store : KvStore) (lifetime : Seconds) (history : List NetEvent) (tenant : TenantName)
    (key : OrderKey) (amount : Amount) : Prop :=
  ∃ (placeId : ReqId) (place : Request),
    .req placeId place ∈ seen history ∧ IsPlace place key ∧ place.body = amount ∧
      LoggedIn (settingsOf store lifetime) (seen history) (seen history) (tokenOf place) tenant

/-- The connection `exchange` is for charging an order. It is to the provider, and the HTTP message that has
the order charged (`IsCharge`), or the start of it, is all that was sent on it. -/
def ChargesOrder (provider : Shop.Provider) (exchange : Exchange) (tenant : TenantName) (key : OrderKey)
    (amount : Amount) : Prop :=
  exchange.address = provider.address ∧
    ∃ message : Bytes, IsCharge provider tenant key amount message ∧ exchange.sent <+: message

/-- The provider has said `outcome` of the order: there is a connection to it on which it got the whole
message that has the order charged, and answered with a response whose JSON has the member `state` with
the value `paid`, or `declined` (`AnswersWith`). -/
def ProviderSaid (provider : Shop.Provider) (dialed : List DialEvent) (tenant : TenantName)
    (key : OrderKey) (amount : Amount) (outcome : Outcome) : Prop :=
  ∃ exchange ∈ exchanges dialed, exchange.address = provider.address ∧
    IsCharge provider tenant key amount exchange.sent ∧ AnswersWith exchange.received outcome

end Wandler.Shop

namespace Perennial

open Wandler Wandler.Shop

namespace github_com.iasakura.wandler.cmd.shop

section executions
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExts_hasSecret serviceExtsCrashInterp

variable [GoGlobalContext] [GoLocalContext] [go.Semantics] [shop.Assumptions]
  [shopv1.Assumptions] {provider : Shop.Provider}
  {lifetime : Seconds} {store : KvStore} {history : List NetEvent} {dialed : List DialEvent}
  {system : DistCfg}
  {before after : List Event} {tenant : TenantName} {key : OrderKey} {amount amount' : Amount}
  {outcome : Outcome} {requestId firstId laterId loginId logoutId refusedId : ReqId}
  {request first later : Wandler.Request} {response firstResponse : Response}

/-! ## Who is told of orders -/

/-- Nobody is told of an order without a login. Whatever the request was, if the answer tells of an
order, the request has a token from the login of a user with a tenant. The login came before the
answer and had the right password, and the shop has given the token to nobody else. The answer to a
`HEAD` tells of no order, since it has no body. -/
theorem order_needs_login (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (sent : seen history = before ++ .resp requestId response :: after)
    (tells : TellsOfOrder response) :
    ∃ (request : Wandler.Request) (tenant : TenantName), .req requestId request ∈ before ∧
      LoggedIn (settingsOf store lifetime) (seen history) before (tokenOf request) tenant := by
  have serves := nodes_serve new execution
  obtain ⟨notRefused, request, arrived, asks⟩ := request_of_telling serves sent tells
  obtain ⟨tenant, loggedIn⟩ := orders_need_login serves sent arrived asks notRefused
  exact ⟨request, tenant, arrived, loggedIn⟩

/-- Without such a login, the only answers to a `PUT` or a `GET` of an order, or to a `GET` of a
list, are 400, 403 and 503. So one cannot even learn that there is no such order, which would be
404, or that the list is empty. -/
theorem refused_without_login (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (sent : seen history = before ++ .resp requestId response :: after)
    (arrived : .req requestId request ∈ before) (asks : AsksForOrders request)
    (noLogin : ∀ tenant : TenantName,
      ¬ LoggedIn (settingsOf store lifetime) (seen history) before (tokenOf request) tenant) :
    response.status ∈ [400, 403, 503] := by
  refine Classical.byContradiction fun notRefused => ?_
  obtain ⟨tenant, loggedIn⟩ :=
    orders_need_login (nodes_serve new execution) sent arrived asks notRefused
  exact noLogin tenant loggedIn

/-- After a logout the token is of no use. Once the answer to the logout has left, a request that
arrives later with the same token, at the same node or another, is not told of an order. If it asks
for an order or for a list, the answer is 400, 403 or 503. -/
theorem no_order_after_logout (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (loggedOut : LoggedOut history logoutId (tokenOf later))
    (isLater : ArrivesAfter (seen history) laterId logoutId)
    (arrived : .req laterId later ∈ seen history)
    (answered : .resp laterId response ∈ seen history) :
    ¬ TellsOfOrder response ∧ (AsksForOrders later → response.status ∈ [400, 403, 503]) := by
  have serves : Serves (settingsOf store lifetime) provider (seen history) _ :=
    nodes_serve new execution
  obtain ⟨logout, answer, logoutArrived, isLogout, sameToken, logoutAnswered, succeeded⟩ :=
    loggedOut
  have refused (asks : AsksForOrders later) : response.status ∈ [400, 403, 503] :=
    Shop.no_order_after_logout serves logoutArrived isLogout logoutAnswered succeeded isLater
      arrived asks sameToken.symm answered
  refine ⟨fun tells => ?_, refused⟩
  obtain ⟨before, after, sent⟩ := List.append_of_mem answered
  obtain ⟨notRefused, request, arrived', asks⟩ := request_of_telling serves sent tells
  cases req_unique serves.1 arrived (by rw [sent]; exact List.mem_append_left _ arrived')
  exact notRefused (refused asks)

/-! ## A session ends with time -/

/-- A session is used only before its end. A user got the token with the login `loginId`, whose answer
shows the time `start`. A request that needs a session comes with the token, and the answer is not
400, 403 or 503. Then the answer shows a time `now` that is less than `lifetime` seconds after
`start`. The times are what the clocks of the two nodes showed to the two requests. -/
theorem accepted_in_time {start : Seconds} (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (loggedIn : LoggedInAt (seen history) loginId (tokenOf request) start)
    (arrived : .req requestId request ∈ seen history) (needs : NeedsSession request)
    (answered : .resp requestId response ∈ seen history)
    (accepted : response.status ∉ [400, 403, 503]) :
    ∃ now : Seconds, timeField now ∈ response.fields ∧ now < start + lifetime :=
  Shop.accepted_in_time (nodes_serve new execution) loggedIn arrived needs answered accepted

/-- Once a token has been refused, it is of no use at any node, also at one whose clock is behind. A
user got the token with the login `loginId`. After the answer to the login had left, the request
`refusedId` arrived with the token and got 403, for example as the session was over by the clock of
its node. Once the 403 has left, a request that arrives later with the token is not told of an order.
If it asks for an order or for a list, the answer is 400, 403 or 503. -/
theorem no_order_after_refusal {start : Seconds} (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (loggedIn : LoggedInAt (seen history) loginId (tokenOf later) start)
    (afterLogin : ArrivesAfter (seen history) refusedId loginId)
    (refused : TurnedAway (seen history) refusedId (tokenOf later))
    (isLater : ArrivesAfter (seen history) laterId refusedId)
    (arrived : .req laterId later ∈ seen history)
    (answered : .resp laterId response ∈ seen history) :
    ¬ TellsOfOrder response ∧ (AsksForOrders later → response.status ∈ [400, 403, 503]) := by
  have serves : Serves (settingsOf store lifetime) provider (seen history) _ :=
    nodes_serve new execution
  have refusedLater (asks : AsksForOrders later) : response.status ∈ [400, 403, 503] :=
    Shop.no_order_after_refusal serves loggedIn afterLogin refused isLater arrived asks answered
  refine ⟨fun tells => ?_, refusedLater⟩
  obtain ⟨before, after, sent⟩ := List.append_of_mem answered
  obtain ⟨notRefused, request, arrived', asks⟩ := request_of_telling serves sent tells
  cases req_unique serves.1 arrived (by rw [sent]; exact List.mem_append_left _ arrived')
  exact notRefused (refusedLater asks)

/-- A session ends in real time, if the clocks are right but for `skew` seconds. `timeOf` is the real
time at which each request has read the clock of its node. If a request with the token has done that
`lifetime + 2 * skew` seconds after the login, or later, the answer is 400, 403 or 503, if the
request needs a session. The `skew` counts twice, since the clock of the node of the login may be
ahead, and that of the other node behind. -/
theorem no_order_after_lifetime {start skew : Seconds} {timeOf : ReqId → Seconds}
    (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (clocks : ClocksWithin skew timeOf (seen history))
    (loggedIn : LoggedInAt (seen history) loginId (tokenOf request) start)
    (late : timeOf loginId + lifetime + 2 * skew ≤ timeOf requestId)
    (arrived : .req requestId request ∈ seen history) (needs : NeedsSession request)
    (answered : .resp requestId response ∈ seen history) :
    response.status ∈ [400, 403, 503] :=
  Shop.no_order_after_lifetime (nodes_serve new execution) clocks loggedIn late arrived needs answered

/-! ## Tenants are apart -/

/-- Users are shown only orders of their own tenant. If an answer shows an order, its request is a
`GET` by a user of some tenant, and a user of the same tenant has sent a `PUT` of this order with
this amount before. -/
theorem order_of_own_tenant {state : OrderState} (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (sent : seen history = before ++ .resp requestId response :: after)
    (shows : response.body = Order.line ⟨amount, state⟩) :
    ∃ (tenant : TenantName) (key : OrderKey) (read place : Wandler.Request) (placeId : ReqId),
      (.req requestId read ∈ before ∧ IsRead read key ∧
        LoggedIn (settingsOf store lifetime) (seen history) before (tokenOf read) tenant) ∧
      (.req placeId place ∈ before ∧ IsPlace place key ∧ place.body = amount ∧
        LoggedIn (settingsOf store lifetime) (seen history) before (tokenOf place) tenant) := by
  have serves := nodes_serve new execution
  cases answer_tells serves sent with
  | nothing silent => exact absurd (.inr (.inr (.inl ⟨_, shows⟩))) silent
  | placed _ _ _ noOrder _ => exact absurd shows (noOrder _)
  | listed _ _ _ _ noOrder => exact absurd shows (noOrder _)
  | shown order arrived isRead status _ _ =>
    obtain ⟨tenant, order', placeId, place, loggedIn, shows', arrived', isPlace, sameAmount,
      loggedIn'⟩ := shown_order_was_placed serves sent arrived isRead status
    cases order_line_injective (shows.symm.trans shows')
    exact ⟨tenant, _, _, place, placeId, ⟨arrived, isRead, loggedIn⟩,
      arrived', isPlace, sameAmount, loggedIn'⟩

/-- The same for a list. Every line of it is an order of the user's own tenant: a user of this
tenant has sent a `PUT` of the order with this amount before. -/
theorem list_of_own_tenant (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (sent : seen history = before ++ .resp requestId response :: after)
    (arrived : .req requestId request ∈ before) (isList : IsList request)
    (ok : response.status = 200) :
    ∃ tenant : TenantName,
      LoggedIn (settingsOf store lifetime) (seen history) before (tokenOf request) tenant ∧
      ∀ line ∈ linesOf response, ∃ (key : OrderKey) (order : Order) (placeId : ReqId)
        (place : Wandler.Request), line = order.listed key ∧
        .req placeId place ∈ before ∧ IsPlace place key ∧ place.body = order.amount ∧
        LoggedIn (settingsOf store lifetime) (seen history) before (tokenOf place) tenant :=
  listed_orders_were_placed (nodes_serve new execution) sent arrived isList ok

/-- Users cannot tell that there are other tenants. `kept` picks the requests of the users of
`tenant` and not those of other users. If one takes from what clients see only these requests and
their answers, a shop to which nobody else has sent anything may do just that (`Serves`), and ask
the provider with some of the same connections. -/
theorem other_tenants_change_nothing (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (tenant : TenantName) :
    ∃ kept : ReqId → Bool,
      (∀ (requestId : ReqId) (request : Wandler.Request) (user : UserName),
        .req requestId request ∈ seen history → IsFrom (seen history) request user →
          (kept requestId = true ↔ (settingsOf store lifetime).tenantOf user = some tenant)) ∧
      ∃ exchanges' : List Exchange, exchanges'.Sublist (exchanges dialed) ∧
        Serves (settingsOf store lifetime) provider (onlyKept kept (seen history)) exchanges' :=
  Shop.other_tenants_change_nothing (nodes_serve new execution) tenant

/-! ## One key is one order -/

/-- An order has one amount. The users of a tenant are never told of two amounts for one key,
whichever nodes they ask and however often they send the `PUT`. -/
theorem one_amount (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (told : Told store lifetime history tenant key amount)
    (told' : Told store lifetime history tenant key amount') : amount = amount' := by
  obtain ⟨_, _, _, answered, says⟩ := told
  obtain ⟨_, _, _, answered', says'⟩ := told'
  exact Shop.one_amount (nodes_serve new execution) answered says answered' says'

/-- No order is both `paid` and `declined`. -/
theorem one_outcome (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system) :
    ¬ (ToldOutcome store lifetime history tenant key amount .paid ∧
      ToldOutcome store lifetime history tenant key amount' .declined) := by
  rintro ⟨⟨_, _, _, answered, says⟩, _, _, _, answered', says'⟩
  cases (Shop.one_outcome (nodes_serve new execution) answered says answered' says').2

/-- No order is lost. Once the answer that there is an order has left, every `GET` of it that
arrives later, by a user of the tenant and at any node, is answered with the order and the same
amount, or with 400, 403 or 503, which say nothing of it. It is never answered with 404. And every
list that arrives later has a line for it with the same amount, if its page goes as far as the key
(`InRange`), or is answered with 400, 403 or 503. -/
theorem order_stays (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (answered : Answered (settingsOf store lifetime) (seen history) tenant firstId first
      firstResponse)
    (says : SaysPlaced key amount first firstResponse)
    (isLater : ArrivesAfter (seen history) laterId firstId)
    (asks : IsRead later key ∨ InRange later response key)
    (answeredLater : Answered (settingsOf store lifetime) (seen history) tenant laterId later
      response) :
    SaysPlaced key amount later response ∨ response.status ∈ [400, 403, 503] :=
  have serves := nodes_serve new execution
  asks.elim (placed_order_stays serves answered says isLater answeredLater)
    (placed_order_is_listed serves answered says isLater answeredLater)

/-- What the provider has decided stays. Once the answer that an order is `paid`, or `declined`, has
left, every `PUT` and `GET` of it that arrives later is answered with the same, and so is every list
whose page goes as far as the key. The exceptions are a `PUT` with another amount, which gets 409,
and 400, 403 and 503. -/
theorem outcome_stays (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (answered : Answered (settingsOf store lifetime) (seen history) tenant firstId first
      firstResponse)
    (says : SaysSettled key amount outcome first firstResponse)
    (isLater : ArrivesAfter (seen history) laterId firstId)
    (asks : IsPlace later key ∨ IsRead later key ∨ InRange later response key)
    (answeredLater : Answered (settingsOf store lifetime) (seen history) tenant laterId later
      response) :
    SaysSettled key amount outcome later response ∨
      (IsPlace later key ∧ later.body ≠ amount ∧ response.status = 409) ∨
      response.status ∈ [400, 403, 503] := by
  have serves := nodes_serve new execution
  rcases asks with isPlace | isRead | inRange
  · exact (settled_put_stays serves answered says isLater answeredLater isPlace).imp_right
      (Or.imp_left fun differs => ⟨isPlace, differs⟩)
  · exact (settled_order_stays serves answered says isLater answeredLater isRead).imp_right .inr
  · exact (settled_order_is_listed serves answered says isLater answeredLater inRange).imp_right
      .inr

/-! ## All pages of a list

`GotAll` says that a user of `tenant` has read all orders after the key `start`, page by page, each
page from the last key of the one before, and that `lines` are the lines of all pages together. The
first page is the answer to the request `requestId`. -/

/-- Who reads all pages misses no order. If the answer that there is an order had left before the
first page was asked for, the order is in one of the pages, with the same amount, however many
orders are placed while the pages are read. -/
theorem pages_miss_no_order {start : OrderKey} {lines : List Bytes} (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (answered : Answered (settingsOf store lifetime) (seen history) tenant firstId first
      firstResponse)
    (says : SaysPlaced key amount first firstResponse)
    (isLater : ArrivesAfter (seen history) requestId firstId)
    (got : GotAll (settingsOf store lifetime) (seen history) tenant requestId start lines)
    (inRange : start < key) :
    ∃ state : OrderState, Order.listed key ⟨amount, state⟩ ∈ lines :=
  all_pages_have (nodes_serve new execution) got answered says isLater inRange

/-- No order is in the pages twice: the keys in all pages together are in their order, each less
than the next one. -/
theorem pages_in_order {start : OrderKey} {lines : List Bytes} (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (got : GotAll (settingsOf store lifetime) (seen history) tenant requestId start lines) :
    lines.Pairwise fun line later => keyIn line < keyIn later :=
  all_pages_in_order (nodes_serve new execution) got

/-! ## The provider -/

/-- The shop says `paid`, or `declined`, only if the provider has said so. Whatever the request was,
if an answer says that an order is `paid`, then the request asks for an order, or for a list, and is
by a user of some tenant. And for each order of which the answer says so, the provider has been sent
the message for this order of this tenant, with this amount, and has answered `paid`. -/
theorem outcome_needs_provider (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system)
    (sent : seen history = before ++ .resp requestId response :: after)
    (tells : TellsOutcome outcome response) :
    ∃ (request : Wandler.Request) (tenant : TenantName), .req requestId request ∈ before ∧
      LoggedIn (settingsOf store lifetime) (seen history) (seen history) (tokenOf request) tenant ∧
      (∃ (key : OrderKey) (amount : Amount), SaysSettled key amount outcome request response) ∧
      ∀ (key : OrderKey) (amount : Amount), SaysSettled key amount outcome request response →
        ProviderSaid provider dialed tenant key amount outcome := by
  have serves : Serves (settingsOf store lifetime) provider (seen history) _ :=
    nodes_serve new execution
  obtain ⟨request, key, amount, arrived, says⟩ := request_of_outcome serves sent tells
  obtain ⟨tenant, loggedIn, said⟩ := settled_by_provider serves
    (by rw [sent]; exact List.mem_append_left _ arrived) (by rw [sent]; simp) says
  exact ⟨request, tenant, arrived, loggedIn, ⟨key, amount, says⟩, said⟩

/-- The nodes open connections only to charge orders. There is one amount for each order
(`amountOf`), the one that the users of its tenant are told. Every connection is for charging an
order that a user has sent, with this amount. So however often the nodes ask about an order, they
send the same bytes, and a provider that remembers the path can charge it once. No other order has the same
path (`charge_paths_differ` in `Wandler/Examples/ShopHistory.lean`). -/
theorem charges_are_orders (new : OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system) :
    ∃ amountOf : TenantName → OrderKey → Amount,
      (∀ exchange ∈ exchanges dialed, ∃ (tenant : TenantName) (key : OrderKey),
        ChargesOrder provider exchange tenant key (amountOf tenant key) ∧
        Ordered store lifetime history tenant key (amountOf tenant key) ∧
        IsKey key ∧ IsAmount (amountOf tenant key)) ∧
      ∀ (tenant : TenantName) (key : OrderKey) (amount : Amount),
        Told store lifetime history tenant key amount → amountOf tenant key = amount := by
  obtain ⟨amountOf, charges, told⟩ := charges_are_for_orders (nodes_serve new execution)
  refine ⟨amountOf, fun exchange opened => ?_, fun tenant key amount => ?_⟩
  · obtain ⟨address, tenant, key, placeId, place, message, isCharge, sent, arrived, isPlace, sameAmount,
      isKey, isAmount, loggedIn⟩ := charges exchange opened
    exact ⟨tenant, key, ⟨address, message, isCharge, sent⟩,
      ⟨placeId, place, arrived, isPlace, sameAmount, loggedIn⟩, isKey, sameAmount ▸ isAmount⟩
  · rintro ⟨_, _, _, answered, says⟩
    exact told tenant key amount _ _ _ answered says

end executions

end github_com.iasakura.wandler.cmd.shop

end Perennial
