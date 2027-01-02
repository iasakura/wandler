/-
The requests about accounts, their responses, and what an application with its state in a database says to have them.

    POST /users/NAME     the body is the password; 201, 409 if somebody has the name
    POST /login/NAME     the body is the password; the response sets the cookie `token`
    POST /logout         ends the session of the request
    POST /logout-all     ends all sessions of its user
    POST /password/NAME  the body is a form with the passwords `current` and `new`; ends all sessions of the user

After too many wrong passwords for a user, 429 answers the second and the last.

The paths are for the application to choose. `registers`, `logsIn`, `logsOut`, `logsOutAll` and `changesPassword` are
what the handlers of package `account` do with a request (`Wandler/Proof/Account.lean`).
-/
module

public import Wandler.Account.Stores
public import Wandler.App.Stored
public import Wandler.Http.Request

@[expose] public section

noncomputable section

namespace Wandler.Account

open Perennial

/-! ## Requests -/

/-- The token that came with a request: that of the field `Authorization: Bearer TOKEN`, or else that of the cookie
`token`. Without one it is `[]`. -/
def tokenOf (request : Request) : Token :=
  match cutByte Byte.space ((request.header (ascii "authorization")).headD []) with
  | some (scheme, token) => if scheme = ascii "Bearer" then token else request.cookie (ascii "token")
  | none => request.cookie (ascii "token")

/-- How many bytes a new password must have. -/
def minPassword : Nat := 8

/-- The value of the field `name` of the form in the body. It is `[]` without one, or if the body is no form. -/
def formValue (request : Request) (name : Bytes) : Bytes := segmentOf (request.form.getD []) name

/-! ## Responses -/

/-- The cookie that a login sets. If `isSecure`, a browser sends it only over TLS. -/
def sessionCookie (isSecure : Bool) (token : Token) : Field :=
  ⟨ascii "set-cookie", ascii "token=" ++ token ++ (ascii "; Path=/; HttpOnly; SameSite=Strict" ++
    if isSecure then ascii "; Secure" else [])⟩

/-- When the session will be over. -/
def endsField (ends : Seconds) : Field := ⟨ascii "session-ends", Bytes.ofNat ends⟩

def Result.response (isSecure : Bool) (lifetime : Nat) : Result → Response
  | .registered => { status := 201, body := ascii "Registered\n" }
  | .taken => { status := 409, body := ascii "Taken\n" }
  | .issued token _ now =>
    { status := 200, fields := [sessionCookie isSecure token, endsField (now + lifetime)], body := ascii "Logged in\n" }
  | .loggedOut => { status := 200, body := ascii "Logged out\n" }
  | .changed => { status := 200, body := ascii "Password changed\n" }
  | .refused => { status := 403, body := ascii "Forbidden\n" }
  | .limited =>
    { status := 429, fields := [⟨ascii "retry-after", ascii "60"⟩], body := ascii "Too Many Requests\n" }
  | .unavailable => { status := 503, body := ascii "Service Unavailable\n" }

/-- The status that says so, which is also what `Register`, `Login`, `Logout` and `ChangePassword` of package account
return. -/
def Result.status : Result → Nat
  | .registered => 201
  | .taken => 409
  | .issued _ _ _ => 200
  | .loggedOut => 200
  | .changed => 200
  | .refused => 403
  | .limited => 429
  | .unavailable => 503

/-- Somebody may register with this name and this password. -/
def IsAccount (user : UserName) (password : Password) : Prop := IsName user ∧ minPassword ≤ password.length

instance (user : UserName) (password : Password) : Decidable (IsAccount user password) := by
  unfold IsAccount; infer_instance

def badAccount : Response := { status := 400, body := ascii "Bad name or password\n" }

def badNewPassword : Response := { status := 400, body := ascii "Bad new password\n" }

theorem trim_ends {first last : Byte} {middle : Bytes} (isFirst : Byte.isBlank first = false)
    (isLast : Byte.isBlank last = false) :
    Bytes.trim (first :: (middle ++ [last])) = first :: (middle ++ [last]) := by
  simp [Bytes.trim, isFirst, isLast]

theorem sessionCookie_valid (isSecure : Bool) {token : Token} (isToken : Secret.IsToken token) :
    (sessionCookie isSecure token).Addable := by
  have field : ∀ c : Byte, 65 ≤ c.toNat ∧ c.toNat ≤ 90 ∨ 50 ≤ c.toNat ∧ c.toNat ≤ 55 → Byte.isFieldValue c = true := by
    decide +kernel
  refine ⟨⟨List.cons_ne_nil _ _, rfl, ?_, ?_⟩, rfl⟩
  · simp only [sessionCookie, List.all_append, Bool.and_eq_true]
    refine ⟨⟨rfl, List.all_eq_true.2 fun c h => field c (isToken.2 c h)⟩, rfl, ?_⟩
    cases isSecure <;> rfl
  · unfold sessionCookie
    dsimp only
    cases isSecure with
    | false =>
      rw [show ascii "token=" ++ token ++ (ascii "; Path=/; HttpOnly; SameSite=Strict" ++
          if false = true then ascii "; Secure" else []) =
        116 :: ((ascii "oken=" ++ token ++ ascii "; Path=/; HttpOnly; SameSite=Stric") ++ [116]) by
          simp [ascii]]
      exact trim_ends rfl rfl
    | true =>
      rw [show ascii "token=" ++ token ++ (ascii "; Path=/; HttpOnly; SameSite=Strict" ++
          if true = true then ascii "; Secure" else []) =
        116 :: ((ascii "oken=" ++ token ++ ascii "; Path=/; HttpOnly; SameSite=Strict; Secur") ++ [101]) by
          simp [ascii]]
      exact trim_ends rfl rfl

theorem endsField_valid (ends : Seconds) : (endsField ends).Addable := by
  refine ⟨⟨List.cons_ne_nil _ _, rfl, List.all_eq_true.2 fun byte mem => ?_,
    trim_digits fun _ => Bytes.ofNat_digit⟩, rfl⟩
  have digit := Bytes.ofNat_digit mem
  simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at digit
  simp only [Byte.isFieldValue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem Result.response_valid (isSecure : Bool) (lifetime : Nat) (result : Result) :
    (result.response isSecure lifetime).Valid := by
  cases result with
  | issued token isToken now =>
    refine ⟨by simp [Result.response, Response.noBody], fun field mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨sessionCookie_valid isSecure isToken, rfl⟩
    · obtain rfl := List.mem_singleton.1 mem
      exact ⟨endsField_valid _, rfl⟩
  | _ => simp only [Result.response]; decide

theorem badAccount_valid : badAccount.Valid := by decide

theorem badNewPassword_valid : badNewPassword.Valid := by decide

end Wandler.Account

namespace Wandler
open Account Perennial

/-- The application `S`, with its state in a database, keeps accounts. The sessions last `lifetime` seconds.

To have them, an application takes `Account.State` into its state, `Account.Action` and `Account.Result` into its
actions and results, and a case for `Account.Step` and one for `Account.Expires` into its steps. Then
`App.HasAccounts` is a matter of looking at each case, and `commits` is so if the application keeps its own rows in
other tables (`Account.Stores.congr`, `Account.Commits.others`). -/
structure StoredApp.KeepsAccounts (S : StoredApp) (lifetime : Nat) where
  app : S.app.HasAccounts lifetime
  /-- If a transaction does an action on accounts, the application takes it. -/
  commits : ∀ {txn : KvTxn} {did : Account.Action} {got : Account.Result}, Account.Commits lifetime txn did got →
    S.app.Commits S.Stores txn (app.action did) (app.result got)
  unavailable : app.result .unavailable = S.unavailable

/-- The application keeps accounts, and answers the requests about them as the handlers of package account do. One with
pages answers itself, and needs only `StoredApp.KeepsAccounts`. -/
structure StoredApp.HasAccounts (S : StoredApp) (isSecure : Bool) (lifetime : Nat) extends
    S.KeepsAccounts lifetime where
  response : ∀ (did : Account.Action) (got : Account.Result),
    S.response (app.action did) (app.result got) = got.response isSecure lifetime

section requests
variable {S : StoredApp} {isSecure : Bool} {lifetime : Nat} (has : S.HasAccounts isSecure lifetime)

/-- What a request does that wants the name `name` of its path. -/
def StoredApp.HasAccounts.registers (request : Request) (values : List Param) :
    Procedure S.app.Action S.app.Result :=
  let user := segmentOf values (ascii "user")
  if IsAccount user request.body then S.act (has.app.action (.register user request.body))
  else .respond badAccount

def StoredApp.HasAccounts.logsIn (request : Request) (values : List Param) : Procedure S.app.Action S.app.Result :=
  S.act (has.app.action (.login (segmentOf values (ascii "user")) request.body))

def StoredApp.HasAccounts.logsOut (request : Request) (_ : List Param) : Procedure S.app.Action S.app.Result :=
  S.act (has.app.action (.logout (tokenOf request)))

def StoredApp.HasAccounts.logsOutAll (request : Request) (_ : List Param) : Procedure S.app.Action S.app.Result :=
  S.act (has.app.action (.logoutAll (tokenOf request)))

def StoredApp.HasAccounts.changesPassword (request : Request) (values : List Param) :
    Procedure S.app.Action S.app.Result :=
  if minPassword ≤ (formValue request (ascii "new")).length then
    S.act (has.app.action (.changePassword (segmentOf values (ascii "user")) (formValue request (ascii "current"))
      (formValue request (ascii "new"))))
  else .respond badNewPassword

end requests

end Wandler
