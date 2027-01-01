/-
Trusted Go model of `github.com/iasakura/wandler/observe`: its functions return, and do nothing that a
program or its clients could see. `observe/` must do nothing else, such as change what the program has in
its memory, or send something on the connections of its clients.

The model leaves out what the functions do outside of the program: they write to standard error, and
`Serve` opens a port and answers on it.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.observe
section observe
variable [GooseExts] [GoGlobalContext]

/-- Type: func(wandler.LogEntry) -/
def Count.impl : val := λ: "e", #()

/-- Type: func(wandler.LogEntry) -/
def Print.impl : val := λ: "e", #()

/-- Type: func(string) -/
def Event.impl : val := λ: "name", #()

/-- It can fail, if the address is in use. Type: func(string) bool -/
def Serve.impl : val := λ: "addr", ArbitraryInt =⟨go.uint64⟩ #(W64 0)

end observe
end github_com.iasakura.wandler.observe

end Perennial
