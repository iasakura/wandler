/-
Two runs of the shop (`Wandler/Examples/Shop.lean`), to see that the theorems in
`Wandler/Examples/ShopHistory.lean` are about something, and what they do not say.

The first run (`example_serves`).

The user `ann` of the tenant `acme` logs in and places an order three times, with the same key.

1. The provider says `paid`, and then the database fails: `ann` gets 503. So 503 does not say that
   nothing has happened. The order is placed, and the provider has charged it.
2. `ann` sends the same `PUT` again. The shop asks the provider again, and answers `paid`.
3. Another copy of the `PUT` arrived before that answer, and the provider does not answer the shop.
   Its answer is `pending`, and it leaves after the answer `paid`.

So it is false that no answer after `paid` is `pending`. `settled_put_stays` and
`settled_order_stays` are about requests that arrive after the answer `paid` (`ArrivesAfter`).

4. `ann` asks for the order with a `GET`. The session lasts an hour, and the clock of the node that
   handles this request shows that the hour is over: 403.
5. `ann` asks again. The clock of another node is behind, and shows a time at which the session was
   good. But it has ended for all nodes: 403 again. This is what `no_order_after_refusal` in
   `Wandler/Examples/ShopExpiry.lean` says.

The second run (`job_example_serves`): the provider does not answer, and `ann` gets `pending`. She
sends nothing more. The shop goes on with the order by itself, in a job, and when `ann` asks for the
order with a `GET`, it is `paid`. The list of the orders says so, too.
-/
module

public import Wandler.Examples.ShopHistory

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## What clients and the provider see -/

def exampleSettings : Settings where
  accepts user password := user = ascii "ann" ∧ password = ascii "secret"
  tenantOf user := if user = ascii "ann" then some (ascii "acme") else none
  digest token := token
  lifetime := 3600

def exampleProvider : Bytes := ascii "localhost:8081"

def annLogsIn : Request :=
  { method := ascii "POST", target := ascii "/login/ann", fields := [], body := ascii "secret" }

def annPlaces : Request :=
  { method := ascii "PUT", target := ascii "/orders/o1"
    fields := [⟨ascii "cookie", ascii "token=t1"⟩], body := ascii "500" }

def annReads : Request :=
  { method := ascii "GET", target := ascii "/orders/o1"
    fields := [⟨ascii "cookie", ascii "token=t1"⟩], body := [] }

def annLists : Request :=
  { method := ascii "GET", target := ascii "/orders?limit=10"
    fields := [⟨ascii "cookie", ascii "token=t1"⟩], body := [] }

/-- The request with this number, each on a connection of its own. -/
def numbered (number : Nat) : ReqId := ⟨⟨⟨0, 0⟩, BitVec.ofNat 64 number⟩, 0⟩

def exampleHistory : List Event := wire
  [ .req (numbered 0) annLogsIn,
    .resp (numbered 0)
      { status := 200, body := ascii "Logged in\n"
        fields := [timeField 1000,
          ⟨ascii "set-cookie", ascii "token=t1; Path=/; HttpOnly; SameSite=Strict"⟩] },
    .req (numbered 1) annPlaces,
    .resp (numbered 1)
      { status := 503, body := ascii "Service Unavailable\n"
        fields := [timeField 1010] },
    .req (numbered 2) annPlaces,
    .req (numbered 3) annPlaces,
    .resp (numbered 2)
      { status := 200, body := ascii "paid\n", fields := [timeField 1020] },
    .resp (numbered 3)
      { status := 202, body := ascii "pending\n", fields := [timeField 1019] },
    .req (numbered 4) annReads,
    .resp (numbered 4)
      { status := 403, body := ascii "Forbidden\n", fields := [timeField 4600] },
    .req (numbered 5) annReads,
    .resp (numbered 5)
      { status := 403, body := ascii "Forbidden\n"
        fields := [timeField 4599] } ]

def exampleExchanges : List Exchange :=
  [ ⟨exampleProvider, ascii "charge acme o1 500\n", ascii "paid\n"⟩,
    ⟨exampleProvider, ascii "charge acme o1 500\n", ascii "paid\n"⟩,
    ⟨exampleProvider, ascii "charge acme o1 500\n", []⟩ ]

/-! ## It is a run -/

def afterLogin : State := { sessions := <[ascii "t1" := .of (ascii "ann") 4600]> ∅ }

def afterPlace : State :=
  { afterLogin with orders := <[(ascii "acme", ascii "o1") := ⟨ascii "500", .placed⟩]> ∅ }

def afterSettle : State :=
  { afterLogin with
    orders := <[(ascii "acme", ascii "o1") := ⟨ascii "500", .settled .paid⟩]> afterPlace.orders }

/-- The session has ended. -/
def afterEnd : State := { afterSettle with sessions := <[ascii "t1" := .ended]> afterSettle.sessions }

theorem afterLogin_tenant {now : Seconds} (notOver : now < 4600) :
    afterLogin.tenantOf exampleSettings (ascii "t1") now = some (ascii "acme") :=
  State.tenantOf_eq.2
    ⟨ascii "ann", 4600, GMap.lookup_insert _ _ _, notOver, by simp [exampleSettings]⟩

theorem afterPlace_tenant {now : Seconds} (notOver : now < 4600) :
    afterPlace.tenantOf exampleSettings (ascii "t1") now = some (ascii "acme") :=
  afterLogin_tenant notOver

theorem afterPlace_order :
    afterPlace.orders !! (ascii "acme", ascii "o1") = some ⟨ascii "500", .placed⟩ :=
  GMap.lookup_insert _ _ _

theorem annPlaces_procedure : (app exampleSettings exampleProvider).procedure annPlaces =
    placeProcedure exampleProvider (ascii "t1") (ascii "o1") (ascii "500") := by
  have token : tokenOf annPlaces = ascii "t1" := by decide
  refine (procedure_place (request := annPlaces) (key := ascii "o1") (by rfl) (by decide)
    (by decide)).trans ?_
  unfold withToken
  rw [token, ite_eq_right (by decide)]
  exact ite_eq_left (by decide)

theorem annLogsIn_procedure : (app exampleSettings exampleProvider).procedure annLogsIn =
    actOnce (.login (ascii "ann") (ascii "secret") ·) :=
  procedure_login (provider := exampleProvider) (request := annLogsIn) (by rfl) (by decide)
    (by decide)

theorem annReads_procedure : (app exampleSettings exampleProvider).procedure annReads =
    actOnce (.read (ascii "t1") (ascii "o1") ·) := by
  have token : tokenOf annReads = ascii "t1" := by decide
  refine (procedure_read (provider := exampleProvider) (request := annReads) (key := ascii "o1")
    (by rfl) (by decide) (by decide)).trans ?_
  unfold withToken
  rw [token, ite_eq_right (by decide)]
  exact ite_eq_left (by decide)

theorem annLists_procedure : (app exampleSettings exampleProvider).procedure annLists =
    actOnce (.list (ascii "t1") ⟨[], 10⟩ ·) := by
  have token : tokenOf annLists = ascii "t1" := by decide
  have isPage : pageOf annLists = some ⟨[], 10⟩ := by rfl
  refine (procedure_list (provider := exampleProvider) (request := annLists) (by rfl)
    (by decide)).trans ?_
  unfold withToken
  rw [token, ite_eq_right (by decide), isPage]

theorem afterEnd_refuses {now : Seconds} :
    Refuses exampleSettings afterEnd (.read (ascii "t1") (ascii "o1") now) :=
  fun _ _ session => by cases (GMap.lookup_insert _ _ _).symm.trans session

theorem numbers_differ : (numbered 2 = numbered 3) = False ∧ (numbered 3 = numbered 2) = False := by
  decide

/-- One more thing in a run. What is left to do for the request is looked up. -/
local macro "next_is" : tactic =>
  `(tactic| (simp only [App.Pending.set, numbers_differ, reduceIte]; rfl))

theorem example_serves :
    Serves exampleSettings exampleProvider exampleHistory exampleExchanges := by
  refine ⟨(wf_wire _).2 (by simp [Wf, WfFrom, Allowed, Arrived, Responded, numbered]), ?_⟩
  have run := App.Run.requestArrives (numbered 0) annLogsIn
    (App.Run.start (A := app exampleSettings exampleProvider))
  rw [annLogsIn_procedure] at run
  replace run := run.actionHappens (requestId := numbered 0) (by next_is)
    (.own ⟨.clock (now := 1000), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 0) (by next_is)
    (.own (stateAfter := ⟨afterLogin, []⟩) ⟨.login (token := ascii "t1") (show _ ∧ _ from ⟨by rfl, by rfl⟩) rfl, rfl⟩)
  replace run := run.responseLeaves (requestId := numbered 0) (by next_is)
  -- the first `PUT`: the database fails when the order is to be settled
  replace run := run.requestArrives (numbered 1) annPlaces
  rw [annPlaces_procedure] at run
  replace run := run.actionHappens (requestId := numbered 1) (by next_is)
    (.own ⟨.clock (now := 1010), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 1) (by next_is)
    (.own (stateAfter := ⟨afterPlace, []⟩) ⟨.place (afterLogin_tenant (by decide)) rfl, rfl⟩)
  replace run := run.actionHappens (requestId := numbered 1) (by next_is) .started
  replace run := run.actionHappens (requestId := numbered 1) (by next_is)
    (.answered (answer := ascii "paid\n") rfl)
  replace run := run.actionHappens (requestId := numbered 1) (by next_is) (.own ⟨.unavailable, rfl⟩)
  replace run := run.responseLeaves (requestId := numbered 1) (by next_is)
  -- two more: both are placed, and ask
  replace run := run.requestArrives (numbered 2) annPlaces
  rw [annPlaces_procedure] at run
  replace run := run.requestArrives (numbered 3) annPlaces
  rw [annPlaces_procedure] at run
  replace run := run.actionHappens (requestId := numbered 2) (by next_is)
    (.own ⟨.clock (now := 1020), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 3) (by next_is)
    (.own ⟨.clock (now := 1019), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 2) (by next_is)
    (.own ⟨.placeAgain (afterPlace_tenant (by decide)) afterPlace_order, rfl⟩)
  replace run := run.actionHappens (requestId := numbered 3) (by next_is)
    (.own ⟨.placeAgain (afterPlace_tenant (by decide)) afterPlace_order, rfl⟩)
  replace run := run.actionHappens (requestId := numbered 2) (by next_is) .started
  replace run := run.actionHappens (requestId := numbered 3) (by next_is) .started
  -- the second is settled
  replace run := run.actionHappens (requestId := numbered 2) (by next_is)
    (.answered (answer := ascii "paid\n") rfl)
  replace run := run.actionHappens (requestId := numbered 2) (by next_is)
    (.own (stateAfter := ⟨afterSettle, []⟩) ⟨.settle afterPlace_order, rfl⟩)
  replace run := run.responseLeaves (requestId := numbered 2) (by next_is)
  -- the third gets no answer
  replace run := run.actionHappens (requestId := numbered 3) (by next_is) (.noAnswer rfl)
  replace run := run.responseLeaves (requestId := numbered 3) (by next_is)
  -- the session is over by one clock
  replace run := run.requestArrives (numbered 4) annReads
  rw [annReads_procedure] at run
  replace run := run.actionHappens (requestId := numbered 4) (by next_is)
    (.own ⟨.clock (now := 4600), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 4) (by next_is)
    (.own (stateAfter := ⟨afterEnd, []⟩)
      ⟨.expired (user := ascii "ann") (ends := 4600) rfl (GMap.lookup_insert _ _ _) (by decide),
        rfl⟩)
  replace run := run.responseLeaves (requestId := numbered 4) (by next_is)
  -- and then for all
  replace run := run.requestArrives (numbered 5) annReads
  rw [annReads_procedure] at run
  replace run := run.actionHappens (requestId := numbered 5) (by next_is)
    (.own ⟨.clock (now := 4599), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 5) (by next_is)
    (.own ⟨.refused afterEnd_refuses, rfl⟩)
  replace run := run.responseLeaves (requestId := numbered 5) (by next_is)
  refine ⟨_, _, _, run, rfl, .cons ?_ (.cons ?_ (.cons ?_ .nil))⟩
  · exact ⟨rfl, List.prefix_rfl, fun _ h => by cases h; exact ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, List.prefix_rfl, fun _ h => by cases h; exact ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, List.prefix_rfl, fun _ h => by cases h⟩

/-! ## An order that the shop goes on with by itself -/

def jobExampleHistory : List Event := wire
  [ .req (numbered 0) annLogsIn,
    .resp (numbered 0)
      { status := 200, body := ascii "Logged in\n"
        fields := [timeField 1000,
          ⟨ascii "set-cookie", ascii "token=t1; Path=/; HttpOnly; SameSite=Strict"⟩] },
    .req (numbered 1) annPlaces,
    .resp (numbered 1)
      { status := 202, body := ascii "pending\n", fields := [timeField 1010] },
    .req (numbered 2) annReads,
    .resp (numbered 2)
      { status := 200, body := ascii "paid 500\n", fields := [timeField 1050] },
    .req (numbered 3) annLists,
    .resp (numbered 3)
      { status := 200, body := ascii "/orders/o1 paid 500\n", fields := [timeField 1060] } ]

/-- The second connection is that of the job. -/
def jobExampleExchanges : List Exchange :=
  [ ⟨exampleProvider, ascii "charge acme o1 500\n", []⟩,
    ⟨exampleProvider, ascii "charge acme o1 500\n", ascii "paid\n"⟩ ]

theorem afterSettle_tenant {now : Seconds} (notOver : now < 4600) :
    afterSettle.tenantOf exampleSettings (ascii "t1") now = some (ascii "acme") :=
  afterLogin_tenant notOver

theorem afterSettle_order :
    afterSettle.orders !! (ascii "acme", ascii "o1") = some ⟨ascii "500", .settled .paid⟩ :=
  GMap.lookup_insert _ _ _

theorem afterSettle_page : afterSettle.IsPage (ascii "acme") ⟨[], 10⟩
    [(ascii "o1", ⟨ascii "500", .settled .paid⟩)] where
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

theorem job_example_serves :
    Serves exampleSettings exampleProvider jobExampleHistory jobExampleExchanges := by
  refine ⟨(wf_wire _).2 (by simp [Wf, WfFrom, Allowed, Arrived, Responded, numbered]), ?_⟩
  have run := App.Run.requestArrives (numbered 0) annLogsIn
    (App.Run.start (A := app exampleSettings exampleProvider))
  rw [annLogsIn_procedure] at run
  replace run := run.actionHappens (requestId := numbered 0) (by next_is)
    (.own ⟨.clock (now := 1000), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 0) (by next_is)
    (.own (stateAfter := ⟨afterLogin, []⟩) ⟨.login (token := ascii "t1") (show _ ∧ _ from ⟨by rfl, by rfl⟩) rfl, rfl⟩)
  replace run := run.responseLeaves (requestId := numbered 0) (by next_is)
  -- the provider does not answer
  replace run := run.requestArrives (numbered 1) annPlaces
  rw [annPlaces_procedure] at run
  replace run := run.actionHappens (requestId := numbered 1) (by next_is)
    (.own ⟨.clock (now := 1010), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 1) (by next_is)
    (.own (stateAfter := ⟨afterPlace, []⟩) ⟨.place (afterLogin_tenant (by decide)) rfl, rfl⟩)
  replace run := run.actionHappens (requestId := numbered 1) (by next_is) .started
  replace run := run.actionHappens (requestId := numbered 1) (by next_is) (.noAnswer rfl)
  replace run := run.responseLeaves (requestId := numbered 1) (by next_is)
  -- the job finds the order, asks again and settles it
  replace run := run.environmentActs (.starts (ascii "acme", ascii "o1"))
  replace run := run.environmentActs
    (.acts (number := 0) rfl rfl (.own (stateAfter := afterPlace) (.find afterPlace_order)))
  replace run := run.environmentActs (.acts (number := 0) rfl rfl .started)
  replace run := run.environmentActs
    (.acts (number := 0) rfl rfl (.answered (answer := ascii "paid\n") rfl))
  replace run := run.environmentActs
    (.acts (number := 0) rfl rfl (.own (stateAfter := afterSettle) (.settle afterPlace_order)))
  -- the user looks
  replace run := run.requestArrives (numbered 2) annReads
  rw [annReads_procedure] at run
  replace run := run.actionHappens (requestId := numbered 2) (by next_is)
    (.own ⟨.clock (now := 1050), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 2) (by next_is)
    (.own ⟨.read (afterSettle_tenant (by decide)) afterSettle_order, rfl⟩)
  replace run := run.responseLeaves (requestId := numbered 2) (by next_is)
  replace run := run.requestArrives (numbered 3) annLists
  rw [annLists_procedure] at run
  replace run := run.actionHappens (requestId := numbered 3) (by next_is)
    (.own ⟨.clock (now := 1060), rfl⟩)
  replace run := run.actionHappens (requestId := numbered 3) (by next_is)
    (.own ⟨.list (afterSettle_tenant (by decide)) afterSettle_page, rfl⟩)
  replace run := run.responseLeaves (requestId := numbered 3) (by next_is)
  refine ⟨_, _, _, run, rfl, .cons ?_ (.cons ?_ .nil)⟩
  · exact ⟨rfl, List.prefix_rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, List.prefix_rfl, fun _ h => by cases h; exact ⟨rfl, rfl⟩⟩

end Wandler.Shop
