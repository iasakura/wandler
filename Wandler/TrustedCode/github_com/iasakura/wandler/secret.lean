/-
Trusted Go model of `github.com/iasakura/wandler/secret`: `Fits`, `Hash`, `Digest` and `NewToken` are the
operations of the extension for passwords and tokens (`Wandler/Secret/Impl.lean`). `secret/` must do nothing
that this model does not allow.

The model leaves out the time that `Fits` and `Hash` take, and that calls wait for each other.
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

/-- Type: func(string) string -/
def Hash.impl : val :=
  λ: "password", ExternalOp secretExt.name "Hash" (Var "password")

/-- Type: func() string -/
def NewToken.impl : val :=
  λ: <>, ExternalOp secretExt.name "NewToken" (Val #())

/-- Type: func(string) string -/
def Digest.impl : val :=
  λ: "token", ExternalOp secretExt.name "Digest" (Var "token")

end secret
end github_com.iasakura.wandler.secret

end Perennial
