/-
Trusted Go model of `github.com/iasakura/wandler/kv`: each function is the operation of the
database extension (`Wandler/Kv/Impl.lean`) with its name, and `GetForUpdate` is `Get`. `kv/`, with the database behind
it, must do nothing that this model does not allow; its header says what that leaves it.
-/
module

public import Perennial.Golang.Defn
public import Wandler.Kv.Impl

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial
open Wandler (kvExt)

namespace github_com.iasakura.wandler.kv
section kv
variable [GooseExts] [GoGlobalContext]

/-- Type: func() uint64 -/
def Begin.impl : val := λ: <>, ExternalOp kvExt.name "Begin" #()

/-- Type: func(uint64, string, string) (string, bool) -/
def Get.impl : val := λ: "t" "table" "key", ExternalOp kvExt.name "Get" ("t", "table", "key")

/-- Type: func(uint64, string, string) (string, bool)

The lock that it takes is not in the model: it is the same operation as `Get`. -/
def GetForUpdate.impl : val := λ: "t" "table" "key", ExternalOp kvExt.name "Get" ("t", "table", "key")

/-- Type: func(uint64, string, string, uint64) uint64 -/
def list.impl : val :=
  λ: "t" "table" "after" "limit",
    ExternalOp kvExt.name "list" ("t", "table", "after", "limit")

/-- Type: func(uint64, uint64) (string, string) -/
def row.impl : val := λ: "t" "i", ExternalOp kvExt.name "row" ("t", "i")

/-- Type: func(uint64, string, string, string) -/
def Put.impl : val :=
  λ: "t" "table" "key" "value", ExternalOp kvExt.name "Put" ("t", "table", "key", "value")

/-- Type: func(uint64, string, string) -/
def Delete.impl : val :=
  λ: "t" "table" "key", ExternalOp kvExt.name "Delete" ("t", "table", "key")

/-- Type: func(uint64) uint64 -/
def Commit.impl : val := λ: "t", ExternalOp kvExt.name "Commit" "t"

/-- Type: func(uint64) -/
def Abort.impl : val := λ: "t", ExternalOp kvExt.name "Abort" "t"

/-- Type: func() uint64 -/
def beginView.impl : val := λ: <>, ExternalOp kvExt.name "beginView" #()

/-- Type: func(uint64, string, string) (string, bool) -/
def getIn.impl : val := λ: "v" "table" "key", ExternalOp kvExt.name "getIn" ("v", "table", "key")

/-- Type: func(uint64, string, string, uint64) uint64 -/
def listIn.impl : val :=
  λ: "v" "table" "after" "limit",
    ExternalOp kvExt.name "listIn" ("v", "table", "after", "limit")

/-- Type: func(uint64, uint64) (string, string) -/
def rowIn.impl : val := λ: "v" "i", ExternalOp kvExt.name "rowIn" ("v", "i")

/-- Type: func(uint64) bool -/
def endView.impl : val := λ: "v", ExternalOp kvExt.name "endView" "v"

end kv
end github_com.iasakura.wandler.kv

end Perennial
