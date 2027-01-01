/-
Trusted Go model of the two functions of `cmd/news/main.go` that use `time` and `log`.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.cmd.news
section news
variable [GooseExts] [GoGlobalContext]

/-- It returns at any time: the model has no clock. Type: func() -/
def waitAWhile.impl : val := λ: <>, #()

/-- In Go it never returns. The model lets it return, and says no more. Type: func(string) -/
def fail.impl : val := λ: "message", #()

end news
end github_com.iasakura.wandler.cmd.news

end Perennial
