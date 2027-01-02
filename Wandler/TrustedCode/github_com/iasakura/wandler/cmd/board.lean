/-
Trusted Go model of the function of `cmd/board/main.go` that returns the file which go:embed has put into the program.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.cmd.board
section board
variable [GooseExts] [GoGlobalContext]

/-- The content of `cmd/board/style.css`. The model says only that it is always the same. -/
opaque styleContent : GoString

/-- Type: func() string -/
def styleSheet.impl : val := λ: <>, #styleContent

end board
end github_com.iasakura.wandler.cmd.board

end Perennial
