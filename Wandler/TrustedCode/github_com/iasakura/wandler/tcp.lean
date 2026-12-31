/-
Trusted Go model of `github.com/iasakura/wandler/tcp`: each function is the operation of the TCP
extension (`Wandler/Net/Impl.lean`) with its name, except `CloseListener`. `tcp/tcp.go` must do nothing
that this model does not allow; its header says what that leaves it.
-/
module

public import Perennial.Golang.Defn
public import Wandler.Net.Impl

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial
open Wandler (tcpExt)

namespace github_com.iasakura.wandler.tcp
section tcp
variable [GooseExts] [GoGlobalContext]

/-- Type: func(string) (uint64, bool) -/
def Listen.impl : val := λ: "addr", ExternalOp tcpExt.name "Listen" "addr"

/-- It does nothing that the model could show: `Accept` may fail and may wait, whether the listener is
closed or not. Type: func(uint64) -/
def CloseListener.impl : val := λ: "l", #()

/-- Type: func(uint64) (uint64, bool) -/
def Accept.impl : val := λ: "l", ExternalOp tcpExt.name "Accept" "l"

/-- Type: func(uint64, uint64) (string, bool) -/
def Read.impl : val := λ: "c" "max", ExternalOp tcpExt.name "Read" ("c", "max")

/-- Type: func(uint64, string) bool -/
def Write.impl : val := λ: "c" "data", ExternalOp tcpExt.name "Write" ("c", "data")

/-- Type: func(uint64) string -/
def RemoteAddr.impl : val := λ: "c", ExternalOp tcpExt.name "RemoteAddr" "c"

/-- Type: func(uint64) -/
def Close.impl : val := λ: "c", ExternalOp tcpExt.name "Close" "c"

end tcp
end github_com.iasakura.wandler.tcp

end Perennial
