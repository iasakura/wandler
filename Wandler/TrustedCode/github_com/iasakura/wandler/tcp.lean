/-
Trusted Go model of `github.com/iasakura/wandler/tcp`: each function is the operation of the TCP
extension (`Wandler/Net/Impl.lean`) with its name, except `CloseListener`, `Wait`, `SetReadDeadline`
and `SetIdleTimeout`.
`tcp/tcp.go` must do nothing that this model does not allow; its header says what that leaves it.
The functions of `tcp/dial.go` are the operations of another extension (`Wandler/Dial/Impl.lean`),
except `EndedDialed`, `LostDialed` and `LimitDialed`. `DialTLS` and `DialKept` are its `Dial`, and
`KeepDialed` is its `Close`.

Connections inside TLS (`tcp/tls.go`) are connections as any other: the history has the data inside TLS.
It does not say which connections these are, and nothing here says that others cannot read or change
what is sent on them.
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

/-- `Listen` for clients that speak TLS. The files have the certificate and the key. It may fail as `Listen`
may, whatever they have. Type: func(string, string, string) (uint64, bool) -/
def ListenTLS.impl : val := λ: "addr" "certificateFile" "keyFile",
  ExternalOp tcpExt.name "Listen" "addr"

/-- It does nothing that the model could show: `Accept` may fail and may wait, whether the listener is
closed or not. Type: func(uint64) -/
def CloseListener.impl : val := λ: "l", #()

/-- The second argument limits how many connections are open. The model does not show when `Accept` waits
for that: it may wait at any time, and as long as it likes. Type: func(uint64, uint64) (uint64, bool) -/
def Accept.impl : val := λ: "l" "max", ExternalOp tcpExt.name "Accept" "l"

/-- Type: func(uint64, uint64) (string, bool) -/
def Read.impl : val := λ: "c" "max", ExternalOp tcpExt.name "Read" ("c", "max")

/-- `Read` with the limit `n`. So the model does not say that `n` bytes have come: fewer may have.
The bytes are received at one moment, when `ReadFull` returns them, although they have come one after
the other.
Type: func(uint64, uint64) (string, bool) -/
def ReadFull.impl : val := λ: "c" "n", ExternalOp tcpExt.name "Read" ("c", "n")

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

/-- `Write` of the three strings as one: what leaves of them may end at any place.
Type: func(uint64, string, string, string) bool -/
def WriteParts.impl : val := λ: "c" "head" "body" "tail",
  ExternalOp tcpExt.name "Write" ("c", "head" +⟨go.string⟩ "body" +⟨go.string⟩ "tail")

/-- Type: func(uint64) string -/
def RemoteAddr.impl : val := λ: "c", ExternalOp tcpExt.name "RemoteAddr" "c"

/-- Type: func(uint64) -/
def Close.impl : val := λ: "c", ExternalOp tcpExt.name "Close" "c"

/-- Type: func(string) (uint64, bool) -/
def Dial.impl : val := λ: "addr", ExternalOp dialExt.name "Dial" "addr"

/-- `Dial` for a server that speaks TLS and has a certificate for the host of the address. The model
says neither. Type: func(string) (uint64, bool) -/
def DialTLS.impl : val := λ: "addr", ExternalOp dialExt.name "Dial" "addr"

/-- `Dial` on a TCP connection that `KeepDialed` has kept. The model says neither that there was one, nor
that an earlier connection of the history was on it (`DialEvent` in `Wandler/Dial/History.lean`).
Type: func(string, bool) (uint64, bool) -/
def DialKept.impl : val := λ: "addr" "tls", ExternalOp dialExt.name "Dial" "addr"

/-- Type: func(uint64, uint64) (string, bool) -/
def ReadDialed.impl : val := λ: "c" "max", ExternalOp dialExt.name "Read" ("c", "max")

/-- Any answer: the history does not have the end of what the other server sends.
Type: func(uint64) bool -/
def EndedDialed.impl : val := λ: "c", ArbitraryInt =⟨go.uint64⟩ #(W64 0)

/-- Any answer, as for `EndedDialed`. Type: func(uint64) bool -/
def LostDialed.impl : val := λ: "c", ArbitraryInt =⟨go.uint64⟩ #(W64 0)

/-- It does nothing that the model could show: `ReadDialed` and `WriteDialed` may fail at any time.
Type: func(uint64, uint64) -/
def LimitDialed.impl : val := λ: "c" "seconds", #()

/-- Type: func(uint64, string) bool -/
def WriteDialed.impl : val := λ: "c" "data", ExternalOp dialExt.name "Write" ("c", "data")

/-- Type: func(uint64) -/
def CloseDialed.impl : val := λ: "c", ExternalOp dialExt.name "Close" "c"

/-- `CloseDialed`, as far as the connection `c` of the history goes: nothing is sent or received on it any
more. That its TCP connection goes on, for `DialKept`, is not in the model.

So the model allows a program to call it at any time. But then the history may mean less than it seems to:
if the server sends more on that TCP connection than the program has read, a later connection of the
history has this as the first that it received, though the server sent it for an earlier one. A program is
to call this function only when that cannot be. `tcp.wp_KeepDialed` in `Wandler/Proof/Keep.lean` is the
rule for it, and has this as a condition. Type: func(uint64) -/
def KeepDialed.impl : val := λ: "c", ExternalOp dialExt.name "Close" "c"

end tcp
end github_com.iasakura.wandler.tcp

end Perennial
