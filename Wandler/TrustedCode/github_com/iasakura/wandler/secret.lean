/-
Trusted Go model of `github.com/iasakura/wandler/secret`: `Fits` is the operation of the extension for
passwords (`Wandler/Secret/Impl.lean`). `secret/` must do nothing that this model does not allow.

The model leaves out the time that `Fits` takes, and that calls wait for each other.
-/
module

public import Perennial.Golang.Defn
public import Wandler.Secret.Impl

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial
open Wandler (secretExt)

namespace github_com.iasakura.wandler.secret
section secret
variable [GooseExts] [GoGlobalContext]

/-- Type: func(string, string) bool -/
def Fits.impl : val :=
  λ: "stored" "password", ExternalOp secretExt.name "Fits" ("stored", "password")

end secret
end github_com.iasakura.wandler.secret

end Perennial
