/-
One run of the shop (`Wandler/Examples/Shop.lean`), to see that the theorems in
`Wandler/Examples/ShopHistory.lean` are about something, and what they do not say.

The user `ann` of the tenant `acme` logs in and places an order three times, with the same key.

1. The provider says `paid`, and then the database fails: `ann` gets 503. So 503 does not say that
   nothing has happened. The order is placed, and the provider has charged it.
2. `ann` sends the same `PUT` again. The shop asks the provider again, and answers `paid`.
3. Another copy of the `PUT` arrived before that answer, and the provider does not answer the shop.
   Its answer is `pending`, and it leaves after the answer `paid`.

So it is false that no answer after `paid` is `pending`. `settled_put_stays` and
`settled_order_stays` are about requests that arrive after the answer `paid` (`ArrivesAfter`).
-/
module

public import Wandler.Examples.ShopHistory

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## What clients and the provider see -/

def exampleSettings : Settings where
  passwordOf user := if user = ascii "ann" then some (ascii "secret") else none
  tenantOf user := if user = ascii "ann" then some (ascii "acme") else none

def exampleProvider : Bytes := ascii "localhost:8081"

def annLogsIn : Request :=
  { method := ascii "POST", target := ascii "/login/ann", fields := [], body := ascii "secret" }

def annPlaces : Request :=
  { method := ascii "PUT", target := ascii "/orders/o1"
    fields := [⟨ascii "cookie", ascii "token=t1"⟩], body := ascii "500" }

/-- The request with this number, each on a connection of its own. -/
def numbered (number : Nat) : ReqId := ⟨⟨⟨0, 0⟩, BitVec.ofNat 64 number⟩, 0⟩

def exampleHistory : List Event := wire
  [ .req (numbered 0) annLogsIn,
    .resp (numbered 0)
      { status := 200, body := ascii "Logged in\n"
        fields := [⟨ascii "set-cookie", ascii "token=t1; Path=/; HttpOnly; SameSite=Strict"⟩] },
    .req (numbered 1) annPlaces,
    .resp (numbered 1) { status := 503, body := ascii "Service Unavailable\n" },
    .req (numbered 2) annPlaces,
    .req (numbered 3) annPlaces,
    .resp (numbered 2) { status := 200, body := ascii "paid\n" },
    .resp (numbered 3) { status := 202, body := ascii "pending\n" } ]

def exampleExchanges : List Exchange :=
  [ ⟨exampleProvider, ascii "charge acme o1 500\n", ascii "paid\n"⟩,
    ⟨exampleProvider, ascii "charge acme o1 500\n", ascii "paid\n"⟩,
    ⟨exampleProvider, ascii "charge acme o1 500\n", []⟩ ]

/-! ## It is a run -/

def afterLogin : State := { sessions := <[ascii "t1" := .of (ascii "ann")]> ∅ }

def afterPlace : State :=
  { afterLogin with orders := <[(ascii "acme", ascii "o1") := ⟨ascii "500", .placed⟩]> ∅ }

def afterSettle : State :=
  { afterLogin with
    orders := <[(ascii "acme", ascii "o1") := ⟨ascii "500", .settled .paid⟩]> afterPlace.orders }

theorem afterLogin_tenant :
    afterLogin.tenantOf exampleSettings (ascii "t1") = some (ascii "acme") :=
  State.tenantOf_eq.2 ⟨ascii "ann", GMap.lookup_insert _ _ _, by simp [exampleSettings]⟩

theorem afterPlace_tenant :
    afterPlace.tenantOf exampleSettings (ascii "t1") = some (ascii "acme") := afterLogin_tenant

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
    actOnce (.login (ascii "ann") (ascii "secret")) :=
  procedure_login (provider := exampleProvider) (request := annLogsIn) (by rfl) (by decide)
    (by decide)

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
    (.own (stateAfter := afterLogin) (.login (token := ascii "t1") (by rfl) rfl))
  replace run := run.responseLeaves (requestId := numbered 0) (by next_is)
  -- the first `PUT`: the database fails when the order is to be settled
  replace run := run.requestArrives (numbered 1) annPlaces
  rw [annPlaces_procedure] at run
  replace run := run.actionHappens (requestId := numbered 1) (by next_is)
    (.own (stateAfter := afterPlace) (.place afterLogin_tenant rfl))
  replace run := run.actionHappens (requestId := numbered 1) (by next_is) .started
  replace run := run.actionHappens (requestId := numbered 1) (by next_is)
    (.answered (answer := ascii "paid\n") rfl)
  replace run := run.actionHappens (requestId := numbered 1) (by next_is) (.own .unavailable)
  replace run := run.responseLeaves (requestId := numbered 1) (by next_is)
  -- two more: both are placed, and ask
  replace run := run.requestArrives (numbered 2) annPlaces
  rw [annPlaces_procedure] at run
  replace run := run.requestArrives (numbered 3) annPlaces
  rw [annPlaces_procedure] at run
  replace run := run.actionHappens (requestId := numbered 2) (by next_is)
    (.own (.placeAgain afterPlace_tenant afterPlace_order))
  replace run := run.actionHappens (requestId := numbered 3) (by next_is)
    (.own (.placeAgain afterPlace_tenant afterPlace_order))
  replace run := run.actionHappens (requestId := numbered 2) (by next_is) .started
  replace run := run.actionHappens (requestId := numbered 3) (by next_is) .started
  -- the second is settled
  replace run := run.actionHappens (requestId := numbered 2) (by next_is)
    (.answered (answer := ascii "paid\n") rfl)
  replace run := run.actionHappens (requestId := numbered 2) (by next_is)
    (.own (stateAfter := afterSettle) (.settle afterPlace_order))
  replace run := run.responseLeaves (requestId := numbered 2) (by next_is)
  -- the third gets no answer
  replace run := run.actionHappens (requestId := numbered 3) (by next_is) (.noAnswer rfl)
  replace run := run.responseLeaves (requestId := numbered 3) (by next_is)
  refine ⟨_, _, _, run, rfl, .cons ?_ (.cons ?_ (.cons ?_ .nil))⟩
  · exact ⟨rfl, List.prefix_rfl, fun _ h => by cases h; exact ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, List.prefix_rfl, fun _ h => by cases h; exact ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, List.prefix_rfl, fun _ h => by cases h⟩

end Wandler.Shop
