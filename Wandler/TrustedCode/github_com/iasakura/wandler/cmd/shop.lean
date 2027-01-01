/-
Trusted Go model of the seven functions of `cmd/shop/main.go` that use the standard library or
choose the database.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.cmd.shop
section shop
variable [GooseExts] [GoGlobalContext]

/-- Any number. The model does not say that it is hard to guess, or that it differs from earlier
ones. Type: func() uint64 -/
def random.impl : val := λ: <>, ArbitraryInt

/-- It may return at any time. Type: func() -/
def waitForSignal.impl : val := λ: <>, #()

/-- It may return at any time: the model has no time. Type: func() -/
def waitForBalancers.impl : val := λ: <>, #()

/-- It may return at any time: the model has no time. Type: func() -/
def pause.impl : val := λ: <>, #()

/-- In Go it never returns. The model lets it return, and says no more. Type: func(string) -/
def fail.impl : val := λ: "message", #()

/-- In Go it ends the process. In the model it runs forever and does nothing. What a process does
until it ends is the start of what this model does, so what holds at every moment of every
execution of the model holds of the process. Type: func() -/
def halt.impl : val := rec: "halt" <> := "halt" #()

/-- In Go it tells package kv which database to use, before any transaction. In the model it does
nothing: the model has one database, which holds anything when the program starts. Type: func() -/
def connect.impl : val := λ: <>, #()

end shop
end github_com.iasakura.wandler.cmd.shop

end Perennial
