/-
Trusted Go model of the two functions of `cmd/expiry/main.go` that use `time` and `log`.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.cmd.expiry
section expiry
variable [GooseExts] [GoGlobalContext]

/-- It returns at any time: the model has no clock. Type: func() -/
def waitAnHour.impl : val := λ: <>, #()

/-- In Go it never returns. The model lets it return, and says no more. Type: func(string) -/
def fail.impl : val := λ: "message", #()

end expiry
end github_com.iasakura.wandler.cmd.expiry

end Perennial
