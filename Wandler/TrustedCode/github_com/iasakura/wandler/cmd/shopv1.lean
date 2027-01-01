/-
Trusted Go model of the six functions of `cmd/shopv1/main.go` that use the standard library or
choose the database.
-/
module

public import Perennial.Golang.Defn
public import Perennial.TrustedCode.arbitraryString

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.cmd.shopv1
section shopv1
variable [GooseExts] [GoGlobalContext]

/-- Any number. The model does not say that it is hard to guess, or that it differs from earlier
ones. Type: func() uint64 -/
def random.impl : val := λ: <>, ArbitraryInt

/-- It may return at any time. Type: func() -/
def waitForSignal.impl : val := λ: <>, #()

/-- It may return at any time: the model has no time. Type: func() -/
def waitForBalancers.impl : val := λ: <>, #()

/-- In Go it never returns. The model lets it return, and says no more. Type: func(string) -/
def fail.impl : val := λ: "message", #()

/-- In Go it ends the process. In the model it runs forever and does nothing. What a process does
until it ends is the start of what this model does, so what holds at every moment of every
execution of the model holds of the process. Type: func() -/
def halt.impl : val := rec: "halt" <> := "halt" #()

/-- In Go it reads the flags, tells package kv which database to use, before any transaction, and
returns the address to listen on and that for metrics. In the model it returns any two strings, and does
nothing else: the model has one database, which holds anything when the program starts.
Type: func() (string, string) -/
noncomputable def connect.impl : val := λ: <>,
  Pair (App (Val fmt.arbitraryString) (Val #())) (App (Val fmt.arbitraryString) (Val #()))

end shopv1
end github_com.iasakura.wandler.cmd.shopv1

end Perennial
