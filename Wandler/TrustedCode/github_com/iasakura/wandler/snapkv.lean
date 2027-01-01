/-
Trusted Go model of `github.com/iasakura/wandler/snapkv`: each function is the operation of the
extension (`Wandler/SnapKv/Impl.lean`) with its name. `snapkv/`, with the database behind it,
must do nothing that this model does not allow; its header says what that leaves it.
-/
module

public import Perennial.Golang.Defn
public import Wandler.SnapKv.Impl

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial
open Wandler (snapExt)

namespace github_com.iasakura.wandler.snapkv
section snapkv
variable [GooseExts] [GoGlobalContext]

/-- Type: func() uint64 -/
def Begin.impl : val := λ: <>, ExternalOp snapExt.name "Begin" #()

/-- Type: func(uint64, string, string) (string, bool) -/
def Get.impl : val := λ: "t" "table" "key", ExternalOp snapExt.name "Get" ("t", "table", "key")

/-- Type: func(uint64, string, string, string) -/
def Put.impl : val :=
  λ: "t" "table" "key" "value", ExternalOp snapExt.name "Put" ("t", "table", "key", "value")

/-- Type: func(uint64, string, string) -/
def Delete.impl : val :=
  λ: "t" "table" "key", ExternalOp snapExt.name "Delete" ("t", "table", "key")

/-- Type: func(uint64) uint64 -/
def Commit.impl : val := λ: "t", ExternalOp snapExt.name "Commit" "t"

/-- Type: func(uint64) -/
def Abort.impl : val := λ: "t", ExternalOp snapExt.name "Abort" "t"

end snapkv
end github_com.iasakura.wandler.snapkv

end Perennial
