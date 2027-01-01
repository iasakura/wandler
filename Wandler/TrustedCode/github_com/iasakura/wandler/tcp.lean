/-
Trusted Go model of `github.com/iasakura/wandler/tcp`: each function is the operation of the TCP
extension (`Wandler/Net/Impl.lean`) with its name, except `CloseListener`, `Wait`, `SetReadDeadline`
and `SetIdleTimeout`.
`tcp/tcp.go` must do nothing that this model does not allow; its header says what that leaves it.
The last four functions, of `tcp/dial.go`, are the operations of another extension
(`Wandler/Dial/Impl.lean`).
-/
module

public import Perennial.Golang.Defn
public import Wandler.Net.Impl
public import Wandler.Dial.Impl

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial
open Wandler (tcpExt dialExt)

namespace github_com.iasakura.wandler.tcp
section tcp
variable [GooseExts] [GoGlobalContext]

/-- Type: func(string) (uint64, bool) -/
def Listen.impl : val := λ: "addr", ExternalOp tcpExt.name "Listen" "addr"

/-- It does nothing that the model could show: `Accept` may fail and may wait, whether the listener is
closed or not. Type: func(uint64) -/
def CloseListener.impl : val := λ: "l", #()

/-- The second argument limits how many connections are open. The model does not show when `Accept` waits
for that: it may wait at any time, and as long as it likes. Type: func(uint64, uint64) (uint64, bool) -/
def Accept.impl : val := λ: "l" "max", ExternalOp tcpExt.name "Accept" "l"

/-- Type: func(uint64, uint64) (string, bool) -/
def Read.impl : val := λ: "c" "max", ExternalOp tcpExt.name "Read" ("c", "max")

/-- It does nothing that the model could show: `Read` may wait as long as it likes, and not at all. What
`Wait` reads ahead, the program has not received: it is received when `Read` returns it.
Type: func(uint64, uint64) -/
def Wait.impl : val := λ: "c" "max", #()

/-- It does nothing that the model could show: `Read` may fail at any time, with a deadline or without.
Type: func(uint64, uint64) -/
def SetReadDeadline.impl : val := λ: "c" "seconds", #()

/-- As `SetReadDeadline`: `Read` may fail at any time, and may wait as long as it likes.
Type: func(uint64, uint64) -/
def SetIdleTimeout.impl : val := λ: "c" "seconds", #()

/-- Type: func(uint64, string) bool -/
def Write.impl : val := λ: "c" "data", ExternalOp tcpExt.name "Write" ("c", "data")

/-- Type: func(uint64) string -/
def RemoteAddr.impl : val := λ: "c", ExternalOp tcpExt.name "RemoteAddr" "c"

/-- Type: func(uint64) -/
def Close.impl : val := λ: "c", ExternalOp tcpExt.name "Close" "c"

/-- Type: func(string) (uint64, bool) -/
def Dial.impl : val := λ: "addr", ExternalOp dialExt.name "Dial" "addr"

/-- Type: func(uint64, uint64) (string, bool) -/
def ReadDialed.impl : val := λ: "c" "max", ExternalOp dialExt.name "Read" ("c", "max")

/-- Type: func(uint64, string) bool -/
def WriteDialed.impl : val := λ: "c" "data", ExternalOp dialExt.name "Write" ("c", "data")

/-- Type: func(uint64) -/
def CloseDialed.impl : val := λ: "c", ExternalOp dialExt.name "Close" "c"

end tcp
end github_com.iasakura.wandler.tcp

end Perennial
