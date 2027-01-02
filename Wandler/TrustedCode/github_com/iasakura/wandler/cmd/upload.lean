/-
Trusted Go model of the function of `cmd/upload/main.go` that uses `log`.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.cmd.upload
section upload
variable [GooseExts] [GoGlobalContext]

/-- In Go it never returns. The model lets it return, and says no more. Type: func(string) -/
def fail.impl : val := λ: "message", #()

end upload
end github_com.iasakura.wandler.cmd.upload

end Perennial
