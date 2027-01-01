/-
Passwords and tokens, and what is kept instead of them: a GooseLang extension [Trusted definitions!].

A program that lets users log in need not keep their passwords. It keeps for each user a text from
which the password cannot be found, and asks whether a password that somebody sends fits the text.

This is a specification of what package `secret` may do: `Fits(stored, password)` returns
`Secret.fits stored password`, and changes nothing. `Secret.fits` is a function from the two strings
to a Boolean, and nothing else is known of it. So a theorem that says that a password fits a text
says only that. That the password from which a text was made fits it, and that others do not, is not
in the model. The tests of package `secret` check it for some passwords.

In the same way it need not keep the tokens that it hands out, but their digests. `Digest(token)`
returns `Secret.digest token`, and changes nothing. Nothing else is known of `Secret.digest`, also not
that two tokens have two digests. A program whose proof needs that has to say so in its theorems.

The extension has no state.
-/
module

public import Perennial.GooseLang.Lang

@[expose] public section

namespace Wandler
open Perennial

/-- Whether `password` fits the text `stored`, which is kept instead of a password. A proof knows of
it only that it is a function: it has the same value for the same arguments every time. -/
opaque Secret.fits (stored password : GoString) : Bool

/-- The digest of `token`. A proof knows of it only that it is a function. Two tokens may have the same
digest. -/
opaque Secret.digest (token : GoString) : GoString

@[reducible] def secretExt : GooseExt where
  name := "github.com/iasakura/wandler/secret"
  Val := Empty
  LocalState := Unit
  GlobalState := Unit

section secret
variable [GooseExts] [GoGlobalContext]

/-- The step of the operation `op` with argument `v`. -/
def SecretStep (op : String) (v : val) (e' : Expr) : Prop :=
  match op with
  | "Fits" => ∃ stored password : GoString,
      v = PairV #stored #password ∧ e' = Val #(Secret.fits stored password)
  | "Digest" => ∃ token : GoString, v = #token ∧ e' = Val #(Secret.digest token)
  | _ => False

end secret

/-- The extension's semantics. It changes nothing. -/
instance secret_semantics : ExtSemantics secretExt where
  step := fun _ op v σ l g e' σ' l' g' => σ' = σ ∧ l' = l ∧ g' = g ∧ SecretStep op v e'
  crash _ _ := True

end Wandler
