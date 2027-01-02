/-
Trusted Go model of the five functions of `kv/serve/serve.go` that use the standard library or
choose the database.
-/
module

public import Perennial.Golang.Defn
public import Perennial.TrustedCode.arbitraryString

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.kv.serve
section serve
variable [GooseExts] [GoGlobalContext]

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
returns the address to listen on. In the model it returns any string, and does nothing else: the model
has one database, which holds anything when the program starts. Type: func([]Row) string -/
noncomputable def configure.impl : val := λ: "first", (App (Val fmt.arbitraryString) (Val #()))

end serve
end github_com.iasakura.wandler.kv.serve

end Perennial
