/-
Go models of the functions of this package that use the standard library: `logPanic` in `wandler.go`,
`unixTime` in `date.go` and `ticks` in `exchange.go`.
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

/-- Any number: nothing is said of the time that a response takes. Type: func() uint64 -/
def ticks.impl : val := λ: <>, ArbitraryInt

/-- Any number: nothing is said of whether the computer's clock is right. Type: func() uint64 -/
def unixTime.impl : val := λ: <>, ArbitraryInt

end wandler
end github_com.iasakura.wandler

end Perennial
