/-
Trusted Go model of the two functions of `cmd/tickets/main.go` that use the standard library.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.cmd.tickets
section tickets
variable [GooseExts] [GoGlobalContext]

/-- Any number. The model does not say that it is hard to guess, or that it differs from earlier
ones. Type: func() uint64 -/
def random.impl : val := λ: <>, ArbitraryInt

/-- In Go it never returns. The model lets it return, and says no more. Type: func(string) -/
def fail.impl : val := λ: "message", #()

end tickets
end github_com.iasakura.wandler.cmd.tickets

end Perennial
