/-
How a database holds the state of the shop.

`Stores settings store state` says which rows the tables of the database `store` have when the shop
is in the state `state`: one row for each token that was issued, and two for each order. So the
database is the state, and a row that means nothing to the shop is in no table of it.

It holds when the server first starts, for a database with nothing but users and their tenants
(`stores_start`), and it is kept by what each transaction of the server writes: a session
(`Stores.setSession`), and an order (`Stores.setOrder`, `Stores.settleOrder`).
-/
module

public import Perennial.Ghost.GhostMap
public import Wandler.Dial.App
public import Wandler.Examples.Shop
public import Wandler.Kv.App

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## The database -/

/-- What the table `sessions` has for a token. -/
def Session.stored : Session → Bytes
  | .of user => ascii "+" ++ user
  | .ended => []

/-- The database `store` holds the state `state`. The tables are:

    passwords        USER     the password of the user
    tenants          USER     the tenant of the user
    sessions         TOKEN    `+` and the name of the user, or nothing after a logout
    amounts/TENANT   KEY      the amount of the order
    states/TENANT    KEY      `placed`, `paid` or `declined` -/
structure Stores (settings : Settings) (store : KvStore) (state : State) : Prop where
  password (user : UserName) : store !! (ascii "passwords", user) = settings.passwordOf user
  tenant (user : UserName) : store !! (ascii "tenants", user) = settings.tenantOf user
  session (token : Token) :
    store !! (ascii "sessions", token) = (state.sessions !! token).map Session.stored
  amount (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "amounts/" ++ tenant, key) = (state.orders !! (tenant, key)).map Order.amount
  state (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "states/" ++ tenant, key) =
      (state.orders !! (tenant, key)).map (·.state.text)

end Wandler.Shop
