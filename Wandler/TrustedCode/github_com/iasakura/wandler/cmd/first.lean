/-
Trusted Go model of the function of `cmd/first/main.go` that uses `log`.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.cmd.first
section first
variable [GooseExts] [GoGlobalContext]

/-- In Go it never returns. The model lets it return, and says no more. Type: func(string) -/
def fail.impl : val := λ: "message", #()

end first
end github_com.iasakura.wandler.cmd.first

end Perennial
