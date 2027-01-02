/-
# An example of what clients of the shop and the provider see

`exampleNetwork` is what one client sent to `cmd/shop`, and what it got back. `exampleDialed` is what went over the one
connection that the shop opened, to `cmd/provider`. The hypotheses of the theorems in
`Wandler/Examples/ShopGuarantees.lean` hold of them, with these exceptions.

* That they are the record of an execution of the program is no theorem. In its place, `example_serves` says that the
  model allows them.
* `no_order_after_lifetime` is about a request that comes when the session is over. `exampleHistory` in
  `Wandler/Examples/ShopExample.lean` has one.
* `refused_without_login` is about a request whose token is from no login. There is none here.

The database has a text for the password of the user (`exampleStore`). Of `Secret.fits` it is known only that there is a
text for each password (`Secret.exists_fits`), so the example is for any text that the password fits. The text of the
run was one that `secret.Hash` gave for the password.
-/
module

public import Wandler.App.Example
public import Wandler.Examples.ShopGuarantees

@[expose] public section

noncomputable section

namespace Wandler.Shop.Network

open Perennial

/-- Alice of the tenant `north` logs in, places an order, and asks for it and for the list of the orders. She logs out.
Then her token is sent twice more. -/
def exampleNetwork : List NetEvent :=
  [ .accept exampleConn,
    .recv exampleConn (message ["POST /login/alice HTTP/1.1", "Host: shop.test", "Content-Length: 12"] "alice-secret"),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 10", "Date: Sat, 02 Jan 2027 02:40:55 GMT", "shop-time: 1798857655",
        "set-cookie: token=17478d623f138a39810b34094561e4c0; Path=/; HttpOnly; SameSite=Strict",
        "content-type: text/plain; charset=utf-8"]
      "Logged in\n"),
    .recv exampleConn (message
      ["PUT /orders/k1 HTTP/1.1", "Host: shop.test", "Cookie: token=17478d623f138a39810b34094561e4c0",
        "Content-Length: 3"]
      "100"),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 5", "Date: Sat, 02 Jan 2027 02:40:55 GMT", "shop-time: 1798857655",
        "content-type: text/plain; charset=utf-8"]
      "paid\n"),
    .recv exampleConn (message
      ["GET /orders/k1 HTTP/1.1", "Host: shop.test", "Cookie: token=17478d623f138a39810b34094561e4c0"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 9", "Date: Sat, 02 Jan 2027 02:40:55 GMT", "shop-time: 1798857655",
        "content-type: text/plain; charset=utf-8"]
      "paid 100\n"),
    .recv exampleConn (message
      ["GET /orders?limit=10 HTTP/1.1", "Host: shop.test", "Cookie: token=17478d623f138a39810b34094561e4c0"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 20", "Date: Sat, 02 Jan 2027 02:40:55 GMT", "shop-time: 1798857655",
        "content-type: text/plain; charset=utf-8"]
      "/orders/k1 paid 100\n"),
    .recv exampleConn (message
      ["POST /logout HTTP/1.1", "Host: shop.test", "Cookie: token=17478d623f138a39810b34094561e4c0"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 11", "Date: Sat, 02 Jan 2027 02:40:55 GMT", "shop-time: 1798857655",
        "content-type: text/plain; charset=utf-8"]
      "Logged out\n"),
    .recv exampleConn (message
      ["GET /orders/k1 HTTP/1.1", "Host: shop.test", "Cookie: token=17478d623f138a39810b34094561e4c0"]),
    .send exampleConn (message
      ["HTTP/1.1 403 ", "Content-Length: 10", "Date: Sat, 02 Jan 2027 02:40:55 GMT", "shop-time: 1798857655",
        "content-type: text/plain; charset=utf-8"]
      "Forbidden\n"),
    .recv exampleConn (message
      ["GET /orders/k1 HTTP/1.1", "Host: shop.test", "Cookie: token=17478d623f138a39810b34094561e4c0"]),
    .send exampleConn (message
      ["HTTP/1.1 403 ", "Content-Length: 10", "Date: Sat, 02 Jan 2027 02:40:55 GMT", "shop-time: 1798857655",
        "content-type: text/plain; charset=utf-8"]
      "Forbidden\n") ]

/-- The shop has the order charged. -/
def chargeMessage : Bytes := message
  ["PUT /charges/north/k1 HTTP/1.1", "host: 127.0.0.1:18107", "authorization: Bearer demo",
    "content-type: application/json", "content-length: 16"]
  r#"{"amount":"100"}"#

def paidMessage : Bytes := message
  ["HTTP/1.1 201 Created", "Content-Length: 43", "Content-Type: application/json",
    "Date: Sat, 02 Jan 2027 02:40:55 GMT"]
  r#"{"id":"ch_1","amount":"100","state":"paid"}"#

def exampleDialed : List DialEvent :=
  [ .dial exampleConn (ascii "127.0.0.1:18107"), .send exampleConn chargeMessage, .recv exampleConn paidMessage,
    .close exampleConn ]

def exampleProvider : Provider where
  address := ascii "127.0.0.1:18107"
  key := ascii "demo"

/-- The database at first: Alice, with a text that her password fits, is a user of `north`. -/
def exampleStore (text : Bytes) : KvStore :=
  <[(ascii "passwords", ascii "alice") := text]> (<[(ascii "tenants", ascii "alice") := ascii "north"]> ∅)

/-- It is the database of a new shop. -/
theorem example_opens (text : Bytes) : OnlyUsers (exampleStore text) := by
  constructor <;> intros <;>
    exact (GMap.lookup_insert_ne _ _ (by simp [ascii])).trans (GMap.lookup_insert_ne _ _ (by simp [ascii]))

/-- A session lasts 12 hours. -/
abbrev exampleSettings (text : Bytes) : Settings := settingsOf (exampleStore text) 43200

def exampleToken : Token := ascii "17478d623f138a39810b34094561e4c0"

/-- A request of the client, with the cookie. -/
def withCookie (method target : String) : Request where
  method := ascii method
  target := ascii target
  fields := [⟨ascii "Host", ascii "shop.test"⟩, ⟨ascii "Cookie", ascii "token=" ++ exampleToken⟩]
  body := []

def login : Request where
  method := ascii "POST"
  target := ascii "/login/alice"
  fields := [⟨ascii "Host", ascii "shop.test"⟩, ⟨ascii "Content-Length", ascii "12"⟩]
  body := ascii "alice-secret"

def place : Request where
  method := ascii "PUT"
  target := ascii "/orders/k1"
  fields := [⟨ascii "Host", ascii "shop.test"⟩, ⟨ascii "Cookie", ascii "token=" ++ exampleToken⟩,
    ⟨ascii "Content-Length", ascii "3"⟩]
  body := ascii "100"

def read : Request := withCookie "GET" "/orders/k1"
def list : Request := withCookie "GET" "/orders?limit=10"
def logout : Request := withCookie "POST" "/logout"

/-- An answer with a text, which shows the clock of the node. -/
def text (status : Nat) (body : String) (fields : List Field := []) : Response where
  status := status
  fields := ⟨ascii "shop-time", ascii "1798857655"⟩ :: fields ++
    [⟨ascii "content-type", ascii "text/plain; charset=utf-8"⟩]
  body := ascii body

def saysLoggedIn : Response := text 200 "Logged in\n" [sessionCookie exampleToken]
def saysPaid : Response := text 200 "paid\n"
def saysOrder : Response := text 200 "paid 100\n"
def saysList : Response := text 200 "/orders/k1 paid 100\n"
def saysLoggedOut : Response := text 200 "Logged out\n"
def saysForbidden : Response := text 403 "Forbidden\n"

/-- The same as requests and responses. -/
theorem example_seen : seen exampleNetwork =
    [ .req (nthRequest 0) login, .resp (nthRequest 0) saysLoggedIn,
      .req (nthRequest 1) place, .resp (nthRequest 1) saysPaid,
      .req (nthRequest 2) read, .resp (nthRequest 2) saysOrder,
      .req (nthRequest 3) list, .resp (nthRequest 3) saysList,
      .req (nthRequest 4) logout, .resp (nthRequest 4) saysLoggedOut,
      .req (nthRequest 5) read, .resp (nthRequest 5) saysForbidden,
      .req (nthRequest 6) read, .resp (nthRequest 6) saysForbidden ] := by
  decide +kernel

/-- The one call of the provider. -/
theorem example_exchanges :
    exchanges exampleDialed = [⟨exampleProvider.address, chargeMessage, paidMessage⟩] := by
  decide +kernel

/-! ## The model allows it -/

/-- What the clocks of the nodes showed. -/
def now : Seconds := 1798857655

def afterLogin : State :=
  { sessions := <[Secret.digest exampleToken := .of (ascii "alice") (now + 43200)]> ∅ }

def afterPlace : State :=
  { afterLogin with orders := <[(ascii "north", ascii "k1") := ⟨ascii "100", .placed⟩]> ∅ }

def afterSettle : State :=
  { afterLogin with
    orders := <[(ascii "north", ascii "k1") := ⟨ascii "100", .settled .paid⟩]> afterPlace.orders }

def afterLogout : State :=
  { afterSettle with sessions := <[Secret.digest exampleToken := .ended]> afterSettle.sessions }

section steps
variable {secretText : Bytes}

theorem tenant_of_alice : (exampleSettings secretText).tenantOf (ascii "alice") = some (ascii "north") := by
  change exampleStore secretText !! (ascii "tenants", ascii "alice") = _
  exact (GMap.lookup_insert_ne _ _ (by simp [ascii])).trans (GMap.lookup_insert _ _ _)

theorem afterLogin_tenant : afterLogin.tenantOf (exampleSettings secretText) exampleToken now = some (ascii "north") :=
  State.tenantOf_eq.2 ⟨ascii "alice", now + 43200, GMap.lookup_insert _ _ _, by decide, tenant_of_alice⟩

theorem afterSettle_order :
    afterSettle.orders !! (ascii "north", ascii "k1") = some ⟨ascii "100", .settled .paid⟩ :=
  GMap.lookup_insert _ _ _

theorem afterSettle_page : afterSettle.IsPage (ascii "north") ⟨[], 10⟩
    [(ascii "k1", ⟨ascii "100", .settled .paid⟩)] where
  isHere key order here := by
    cases List.mem_singleton.1 here
    exact ⟨afterSettle_order, by decide⟩
  inOrder := List.pairwise_singleton _ _
  atMost := by decide
  complete key order here _ := by
    simp only [afterSettle, afterPlace, GMap.lookup_insert_eq_iff] at here
    split at here
    · next same => cases same; cases here; exact .inl (List.mem_singleton.2 rfl)
    · cases here

end steps

theorem login_procedure {settings : Settings} : (app settings exampleProvider).procedure login =
    actOnce (.login (ascii "alice") (ascii "alice-secret") ·) :=
  procedure_login (provider := exampleProvider) (request := login) (by rfl) (by decide +kernel) (by decide)

/-- All requests but the login have the token. -/
theorem tokens : tokenOf place = exampleToken ∧ tokenOf read = exampleToken ∧ tokenOf list = exampleToken ∧
    tokenOf logout = exampleToken := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem withToken_of {request : Request} {procedure : Token → ShopProcedure}
    (token : tokenOf request = exampleToken) : withToken request procedure = procedure exampleToken := by
  rw [withToken, token, ite_eq_right (by decide)]

theorem place_isPlace : IsPlace place (ascii "k1") := by refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel
theorem read_isRead : IsRead read (ascii "k1") := by refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel
theorem list_isList : IsList list := by refine ⟨rfl, ?_⟩; decide +kernel
theorem logout_isLogout : IsLogout logout := by refine ⟨rfl, ?_⟩; decide +kernel
theorem list_page : pageOf list = some ⟨[], 10⟩ := rfl

set_option maxRecDepth 100000 in
theorem place_procedure {settings : Settings} : (app settings exampleProvider).procedure place =
    placeProcedure exampleProvider exampleToken (ascii "k1") (ascii "100") := by
  have valid : IsKey (ascii "k1") ∧ IsAmount (ascii "100") := by decide +kernel
  refine (procedure_place (provider := exampleProvider) (request := place) (by rfl)
    place_isPlace.2.1 place_isPlace.2.2).trans ?_
  rw [withToken_of tokens.1]
  exact ite_eq_left valid

set_option maxRecDepth 100000 in
theorem read_procedure {settings : Settings} : (app settings exampleProvider).procedure read =
    actOnce (.read exampleToken (ascii "k1") ·) := by
  have valid : IsKey (ascii "k1") := by decide +kernel
  refine (procedure_read (provider := exampleProvider) (request := read) (by rfl)
    read_isRead.2.1 read_isRead.2.2).trans ?_
  rw [withToken_of tokens.2.1]
  exact ite_eq_left valid

theorem list_procedure {settings : Settings} : (app settings exampleProvider).procedure list =
    actOnce (.list exampleToken ⟨[], 10⟩ ·) := by
  refine (procedure_list (provider := exampleProvider) (request := list) (by rfl) list_isList.2).trans ?_
  rw [withToken_of tokens.2.2.1]
  rw [list_page]

theorem logout_procedure {settings : Settings} : (app settings exampleProvider).procedure logout =
    actOnce (.logout exampleToken ·) := by
  refine (procedure_logout (provider := exampleProvider) (request := logout) (by rfl) logout_isLogout.2).trans ?_
  rw [withToken_of tokens.2.2.2]

theorem charge_askable : (chargeRequest exampleProvider (ascii "north") (ascii "k1")
    (ascii "100")).Askable exampleProvider.address := by
  decide +kernel

theorem charge_message : (chargeCall exampleProvider (ascii "north") (ascii "k1")
    (ascii "100")).message = chargeMessage := by
  have message : (chargeCall exampleProvider (ascii "north") (ascii "k1") (ascii "100")).message =
      (chargeAsSent exampleProvider (ascii "north") (ascii "k1") (ascii "100")).bytes := by
    rw [← chargeRequest_asSent]; rfl
  rw [message]
  unfold chargeAsSent
  rw [show (chargeBody (ascii "100")).length = 16 by decide]
  simp only [ofNat_literal]
  decide +kernel

theorem says_paid : (readAnswer (ascii "PUT") paidMessage).bind outcomeOf = some .paid := by
  have text : ((readAnswer (ascii "PUT") paidMessage).bind outcomeOf).map Outcome.text =
      some (ascii "paid") := by decide +kernel
  obtain ⟨outcome, says, text⟩ := Option.map_eq_some_iff.1 text
  cases outcome
  · exact says
  · exact absurd text (by decide)

theorem after_paid {next : Result → ShopProcedure} :
    afterFirst exampleProvider (ascii "north") (ascii "k1") (ascii "100") next (some paidMessage) =
      act (.settle (ascii "north") (ascii "k1") .paid) next := by
  obtain ⟨response, read, says⟩ := Option.bind_eq_some_iff.1 says_paid
  simp only [afterFirst, Option.bind_some, read, settleProcedure, says]

/-- The answers are those to these results of the model. -/
theorem example_responses : wire
    [ .req (nthRequest 0) login, .resp (nthRequest 0) ((Result.issued exampleToken).responseAt now),
      .req (nthRequest 1) place, .resp (nthRequest 1) ((Result.settled .paid).responseAt now),
      .req (nthRequest 2) read, .resp (nthRequest 2) ((Result.order ⟨ascii "100", .settled .paid⟩).responseAt now),
      .req (nthRequest 3) list,
      .resp (nthRequest 3) ((Result.page [(ascii "k1", ⟨ascii "100", .settled .paid⟩)]).responseAt now),
      .req (nthRequest 4) logout, .resp (nthRequest 4) (Result.loggedOut.responseAt now),
      .req (nthRequest 5) read, .resp (nthRequest 5) (Result.refused.responseAt now),
      .req (nthRequest 6) read, .resp (nthRequest 6) (Result.refused.responseAt now) ] = seen exampleNetwork := by
  simp only [Result.responseAt, timeField, now, ofNat_literal]
  decide +kernel

/-- One more thing in a run. What is left to do for the request is looked up. -/
local macro "next_is" : tactic => `(tactic| (simp only [App.Pending.set, reduceIte]; rfl))

/-- The same, where the equation `same` says what is left. -/
local macro "next_by " same:term : tactic =>
  `(tactic| (simp only [App.Pending.set, reduceIte]; exact congrArg some $same))

section run
variable {settings : Settings} {trace : List (TraceItem (app settings exampleProvider))} {state stateAfter : State}
  {calls : List Called} {pending : (app settings exampleProvider).Pending}

/-- A request that acts once arrives and is answered. -/
theorem answered_once (run : (app settings exampleProvider).Run trace ⟨⟨state, []⟩, calls⟩ pending) (number : Nat)
    {request : Request} {action : Seconds → Action} {result : Result}
    (does : (app settings exampleProvider).procedure request = actOnce action)
    (step : Step settings state (action now) result stateAfter) :
    ∃ (trace' : List (TraceItem (app settings exampleProvider))) (pending' : (app settings exampleProvider).Pending),
      (app settings exampleProvider).Run trace' ⟨⟨stateAfter, []⟩, calls⟩ pending' ∧
        httpEvents trace' = httpEvents trace ++ [.req (nthRequest number) request,
          .resp (nthRequest number) (result.responseAt now)] := by
  have run := run.requestArrives (nthRequest number) request
  rw [does] at run
  replace run := run.actionHappens (requestId := nthRequest number) (by next_is) (.own ⟨.clock (now := now), rfl⟩)
  replace run := run.actionHappens (requestId := nthRequest number) (by next_is)
    (.own (stateAfter := ⟨stateAfter, []⟩) ⟨step, rfl⟩)
  replace run := run.responseLeaves (requestId := nthRequest number) (by next_is)
  exact ⟨_, _, run, by simp [httpEvents]⟩

/-- The `PUT` arrives, the order is charged and settled, and the answer says so. -/
theorem answered_paid (run : (app settings exampleProvider).Run trace ⟨⟨afterLogin, []⟩, []⟩ pending) (number : Nat)
    (isUser : afterLogin.tenantOf settings exampleToken now = some (ascii "north")) :
    ∃ (trace' : List (TraceItem (app settings exampleProvider))) (pending' : (app settings exampleProvider).Pending)
      (called : Called), (app settings exampleProvider).Run trace' ⟨⟨afterSettle, []⟩, [called]⟩ pending' ∧
        httpEvents trace' = httpEvents trace ++ [.req (nthRequest number) place,
          .resp (nthRequest number) ((Result.settled .paid).responseAt now)] ∧
        Exchange.Carries ⟨exampleProvider.address, chargeMessage, paidMessage⟩ called := by
  have run := run.requestArrives (nthRequest number) place
  rw [place_procedure] at run
  replace run := run.actionHappens (requestId := nthRequest number) (by next_is) (.own ⟨.clock (now := now), rfl⟩)
  replace run := run.actionHappens (requestId := nthRequest number) (by next_is)
    (.own (stateAfter := ⟨afterPlace, []⟩) ⟨.place isUser rfl, rfl⟩)
  replace run := run.actionHappens (requestId := nthRequest number)
    (by next_by (chargeProcedure_eq charge_askable _)) .started
  replace run := run.actionHappens (requestId := nthRequest number) (by next_is)
    (.answered (answer := paidMessage) rfl)
  replace run := run.actionHappens (requestId := nthRequest number) (by next_by after_paid)
    (.own (stateAfter := ⟨afterSettle, []⟩) ⟨.settle (GMap.lookup_insert _ _ _), rfl⟩)
  replace run := run.responseLeaves (requestId := nthRequest number) (by next_is)
  have sent := charge_message.symm
  exact ⟨_, _, _, run, by simp [httpEvents], rfl, sent ▸ List.prefix_rfl,
    fun _ h => by cases h; exact ⟨sent, rfl⟩⟩

end run

/-- The model allows what the client and the provider saw. -/
theorem example_serves {secretText : Bytes} (fits : Secret.fits secretText (ascii "alice-secret") = true) :
    Serves (exampleSettings secretText) exampleProvider (seen exampleNetwork) (exchanges exampleDialed) := by
  have accepts : (exampleSettings secretText).accepts (ascii "alice") (ascii "alice-secret") :=
    ⟨secretText, GMap.lookup_insert _ _ _, fits⟩
  have refuses : Refuses (exampleSettings secretText) afterLogout (.read exampleToken (ascii "k1") now) :=
    fun _ _ session => by cases (GMap.lookup_insert _ _ _).symm.trans session
  obtain ⟨_, _, run, events₀⟩ := answered_once (stateAfter := afterLogin) .start 0 login_procedure
    (.login (state := {}) (now := now) (token := exampleToken) accepts rfl)
  obtain ⟨_, _, called, run, events₁, carries⟩ := answered_paid run 1 afterLogin_tenant
  obtain ⟨_, _, run, events₂⟩ := answered_once run 2 read_procedure (.read afterLogin_tenant afterSettle_order)
  obtain ⟨_, _, run, events₃⟩ := answered_once run 3 list_procedure (.list afterLogin_tenant afterSettle_page)
  obtain ⟨_, _, run, events₄⟩ := answered_once (stateAfter := afterLogout) run 4 logout_procedure
    (.logout (user := ascii "alice") (ends := now + 43200) (GMap.lookup_insert _ _ _) (by decide))
  obtain ⟨_, _, run, events₅⟩ := answered_once run 5 read_procedure (.refused refuses)
  obtain ⟨_, _, run, events₆⟩ := answered_once run 6 read_procedure (.refused refuses)
  refine ⟨by decide +kernel, _, _, _, run, ?_, ?_⟩
  · rw [events₆, events₅, events₄, events₃, events₂, events₁, events₀]
    exact example_responses
  · rw [example_exchanges]
    exact .cons carries .nil

/-! ## The hypotheses of the theorems -/

section hypotheses
variable {secretText : Bytes}

theorem timeField_now : timeField now = ⟨ascii "shop-time", ascii "1798857655"⟩ := by
  simp only [timeField, now, ofNat_literal]

/-- Alice got the token, at the time `now`. -/
theorem example_loggedIn : LoggedInAt (seen exampleNetwork) (nthRequest 0) exampleToken now := by
  rw [example_seen]
  refine ⟨login, ascii "alice", saysLoggedIn, by simp, ⟨rfl, by decide +kernel⟩, by simp, ?_, ?_⟩
  · simp [saysLoggedIn, text]
  · rw [timeField_now]; simp [saysLoggedIn, text]

theorem example_session {request : Request} (token : tokenOf request = exampleToken) :
    ∃ user : UserName, GotToken (seen exampleNetwork) user (tokenOf request) ∧
      (exampleSettings secretText).tenantOf user = some (ascii "north") := by
  obtain ⟨login, user, answer, arrived, isLogin, answered, cookie, -⟩ := example_loggedIn
  refine ⟨ascii "alice", ⟨nthRequest 0, Network.login, saysLoggedIn, ?_, ⟨rfl, by decide +kernel⟩, ?_, ?_⟩,
    tenant_of_alice⟩
  · rw [example_seen]; simp
  · rw [example_seen]; simp
  · rw [token]; simp [saysLoggedIn, text]

/-- The answers that she got with the token, as a user of `north`. -/
theorem example_answered :
    Answered (exampleSettings secretText) (seen exampleNetwork) (ascii "north") (nthRequest 1) place saysPaid ∧
      Answered (exampleSettings secretText) (seen exampleNetwork) (ascii "north") (nthRequest 2) read saysOrder ∧
      Answered (exampleSettings secretText) (seen exampleNetwork) (ascii "north") (nthRequest 3) list saysList := by
  refine ⟨⟨?_, example_session tokens.1, ?_⟩, ⟨?_, example_session tokens.2.1, ?_⟩,
    ⟨?_, example_session tokens.2.2.1, ?_⟩⟩ <;> (rw [example_seen]; simp)

/-- The line of the order in the list. -/
def orderLine : Bytes := ascii "/orders/k1 paid 100"

/-- Each of them says that the order `k1` with the amount 100 is paid, and the list goes as far as `k1`. The first one
also says that there is the order. -/
theorem example_says :
    SaysPlaced (ascii "k1") (ascii "100") place saysPaid ∧
      SaysSettled (ascii "k1") (ascii "100") .paid place saysPaid ∧
      SaysSettled (ascii "k1") (ascii "100") .paid read saysOrder ∧
      SaysSettled (ascii "k1") (ascii "100") .paid list saysList ∧ InRange list saysList (ascii "k1") := by
  have inList : linesOf saysList = [Order.listed (ascii "k1") ⟨ascii "100", .settled .paid⟩] := by decide +kernel
  refine ⟨.inl ⟨place_isPlace, rfl, by decide⟩, .inl ⟨place_isPlace, rfl, by decide +kernel⟩,
    .inr (.inl ⟨read_isRead, by decide +kernel⟩),
    .inr (.inr ⟨list_isList, by rw [inList]; simp⟩), list_isList, ⟨[], 10⟩, list_page, by decide, .inl ?_⟩
  rw [inList]; decide

/-- A later request for an order is one that `order_stays`, `outcome_stays` and `pages_miss_no_order` are about. -/
theorem example_later :
    ArrivesAfter (seen exampleNetwork) (nthRequest 2) (nthRequest 1) ∧
      ArrivesAfter (seen exampleNetwork) (nthRequest 3) (nthRequest 1) := by
  rw [example_seen]
  exact ⟨⟨[_, _, _], [], _, _, _, rfl⟩, ⟨[_, _, _], [_, _], _, _, _, rfl⟩⟩

/-- She got all orders. The first page is the last one, as it has fewer than 10. -/
theorem example_got :
    GotAll (exampleSettings secretText) (seen exampleNetwork) (ascii "north") (nthRequest 3) [] [orderLine] :=
  .last (limit := 10)
    ⟨list, saysList, example_answered.2.2, list_isList, list_page, rfl, by decide +kernel⟩ (by decide)

/-- She logged out, and then the token was refused, and came once more. -/
theorem example_loggedOut :
    LoggedOut exampleNetwork (nthRequest 4) (tokenOf read) ∧
      ArrivesAfter (seen exampleNetwork) (nthRequest 5) (nthRequest 4) ∧
      ArrivesAfter (seen exampleNetwork) (nthRequest 5) (nthRequest 0) ∧
      TurnedAway (seen exampleNetwork) (nthRequest 5) (tokenOf read) ∧
      ArrivesAfter (seen exampleNetwork) (nthRequest 6) (nthRequest 5) ∧
      .req (nthRequest 6) read ∈ seen exampleNetwork ∧ .resp (nthRequest 6) saysForbidden ∈ seen exampleNetwork := by
  have needs : NeedsSession read := .inr (.inl ⟨_, .inr read_isRead⟩)
  have sameToken : tokenOf logout = tokenOf read := tokens.2.2.2.trans tokens.2.1.symm
  unfold LoggedOut
  rw [example_seen]
  exact ⟨⟨logout, saysLoggedOut, by simp, logout_isLogout, sameToken, by simp, rfl⟩,
    ⟨[_, _, _, _, _, _, _, _, _], [], _, _, _, rfl⟩, ⟨[_], [_, _, _, _, _, _, _, _], _, _, _, rfl⟩,
    ⟨read, saysForbidden, by simp, needs, rfl, by simp, rfl⟩,
    ⟨[_, _, _, _, _, _, _, _, _, _, _], [], _, _, _, rfl⟩, by simp, by simp⟩

end hypotheses

end Wandler.Shop.Network
