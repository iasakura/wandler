/-
Trusted Go model of the function of `cmd/gate/main.go` that uses `log`.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.cmd.gate
section gate
variable [GooseExts] [GoGlobalContext]

/-- In Go it never returns. The model lets it return, and says no more. Type: func(string) -/
def fail.impl : val := λ: "message", #()

end gate
end github_com.iasakura.wandler.cmd.gate

end Perennial
