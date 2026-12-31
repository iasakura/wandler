/-
Go model of the function of `wandler.go` that uses the standard library.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler
section wandler
variable [GooseExts] [GoGlobalContext]

/-- A call is stuck, and a proof of a program shows that it never gets stuck. So nothing is trusted
about `logPanic`: `Serve` is proved never to call it. Type: func(any) -/
def logPanic.impl : val := λ: "p", Panic "logPanic has no model"

end wandler
end github_com.iasakura.wandler

end Perennial
