/-
Passwords and tokens, and what is kept instead of them: a GooseLang extension [Trusted definitions!].

A program that lets users log in need not keep their passwords. It keeps for each user a text from
which the password cannot be found, and asks whether a password that somebody sends fits the text.

This is a specification of what package `secret` may do:

* `Fits(stored, password)` returns `Secret.fits stored password`, a function from the two strings to a
  Boolean.
* `Hash(password)` returns a text that `password` fits. It may be another one each time.
* `Digest(token)` returns `Secret.digest token`. A program keeps it instead of a token that it hands out.
* `NewToken()` returns a text of 26 letters and digits (`Secret.IsToken`). It may be any one, also one that
  it has returned before.

Nothing else is known of them. So a theorem can say that somebody has sent a password that fits the text of a
user. What is not in the model, and is in no theorem:

* that other passwords do not fit a text. The tests of package `secret` check it for some passwords.
* that two tokens have two digests. A program whose proof needs that has to say so in its theorems.
* that nobody guesses a token, or finds the password from the text or the token from the digest.

The extension has no state.
-/
module

public import Perennial.GooseLang.Lang

@[expose] public section

namespace Wandler
open Perennial

/-- Some function that says whether a password fits a text. For each password there is a text that it fits. -/
opaque Secret.someFits :
    { fits : (stored password : GoString) → Bool // ∀ password, ∃ stored, fits stored password = true } :=
  ⟨fun _ _ => true, fun _ => ⟨[], rfl⟩⟩

/-- Whether `password` fits the text `stored`, which is kept instead of a password. A proof knows of
it only that it is a function, which has the same value for the same arguments every time, and
`Secret.exists_fits`. -/
def Secret.fits (stored password : GoString) : Bool := Secret.someFits.val stored password

/-- There is a text that `Hash` can return. -/
theorem Secret.exists_fits (password : GoString) : ∃ stored, Secret.fits stored password = true :=
  Secret.someFits.property password

/-- The digest of `token`. A proof knows of it only that it is a function. Two tokens may have the same
digest. -/
opaque Secret.digest (token : GoString) : GoString

/-- The form of what `NewToken` returns: 26 characters, each a letter from A to Z or a digit from 2 to 7. -/
def Secret.IsToken (token : GoString) : Prop :=
  token.length = 26 ∧ ∀ c ∈ token, 65 ≤ c.toNat ∧ c.toNat ≤ 90 ∨ 50 ≤ c.toNat ∧ c.toNat ≤ 55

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
  | "Hash" => ∃ password stored : GoString,
      v = #password ∧ Secret.fits stored password = true ∧ e' = Val #stored
  | "NewToken" => ∃ token : GoString, v = #() ∧ Secret.IsToken token ∧ e' = Val #token
  | "Digest" => ∃ token : GoString, v = #token ∧ e' = Val #(Secret.digest token)
  | _ => False

end secret

/-- The extension's semantics. It changes nothing. -/
instance secret_semantics : ExtSemantics secretExt where
  step := fun _ op v σ l g e' σ' l' g' => σ' = σ ∧ l' = l ∧ g' = g ∧ SecretStep op v e'
  crash _ _ := True

end Wandler
