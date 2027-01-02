/-
The model of accounts: users register, log in with a password, and have sessions, for any application.

    register NAME PASSWORD     a new account, unless somebody has the name
    login NAME PASSWORD        a session: the client gets a token
    logout TOKEN               ends the session
    logoutAll TOKEN            ends all sessions of the user
    changePassword NAME CURRENT NEXT     NEXT is the password from now on, and all sessions of the user end

An application has accounts as a part of its state (`App.HasAccounts`). Its other actions ask who has sent a
request: `state.userAt settings token now`, where `token` came with the request and `now` is what the clock of the
node shows.

What the state has, and has not:

* Instead of a password it has a text that the password fits (`Secret.fits`). So "the right password" of a user is one
  that fits the text of the user. That others do not fit it is not in the model.
* Instead of a token it has the digest of the token (`Secret.digest`). Two tokens may have one digest. Then they are
  the same to the application. So the theorems say "a token with the same digest".
* A session ends with a logout, or with time. A login says when the session will be over, by the clock of the node
  that handles it, and every node compares that with its own clock. The model promises nothing of the clocks: they may
  disagree, be wrong and go back. The first node that finds a session over ends it for all.
* Each user has a number, the generation, and a session has the one that its user had at the login. A session with
  another generation is no good. So `logoutAll` and `changePassword` only have to change one number.
* After many wrong passwords for a user the server may answer `limited` instead of telling whether the next one is
  right. The model does not say when, as it says nothing of when the database fails.

The first part of this file is the model. The second part has what holds in every run of an application with accounts,
whatever else it does:

* `App.HasAccounts.logged_in`: whoever is taken for a user has a token from a login as this user with a password that
  fits, and the session is not over;
* `App.HasAccounts.text_from`: the text of a user is from the registration, or from a change of the password, and the
  password of that fits it;
* `App.HasAccounts.changed_by_owner`: the text of a user stays until somebody changes the password who has sent one that
  fits this text;
* `App.HasAccounts.login_after_change`: after a change, a login needs a password that fits the text of the new one, or
  that of a later change;
* `App.HasAccounts.registered_once`: no name is registered twice;
* `App.HasAccounts.no_user_after_logout`, `no_user_after_logoutAll` and `no_user_after_change`.
-/
module

public import Perennial.Std.GMap
public import Wandler.App.Facts
public import Wandler.Secret.Impl

@[expose] public section

noncomputable section

namespace Wandler.Account

open Perennial

abbrev UserName : Type := Bytes
abbrev Password : Type := Bytes
/-- What is kept instead of a password. -/
abbrev Text : Type := Bytes
abbrev Token : Type := Bytes
/-- What is kept instead of a token. -/
abbrev Digest : Type := Bytes

/-- A time, as the clock of a node shows it: the seconds since the start of 1970. -/
abbrev Seconds : Type := Nat

/-! ## The state -/

inductive Session where
  /-- `user` has logged in. The session is over for a node whose clock shows `ends` or later, and when the user has
  another generation than `generation`. -/
  | of (user : UserName) (ends : Seconds) (generation : Nat)
  /-- The user logged out, or some node found that the session was over. The digest stays, so that no login gives out
  the token again. -/
  | ended

structure State where
  texts : GMap UserName Text := ∅
  /-- A user without an entry has the generation 0. -/
  generations : GMap UserName Nat := ∅
  sessions : GMap Digest Session := ∅

def State.generation (state : State) (user : UserName) : Nat := (state.generations !! user).getD 0

/-- The user for whom a request with `token` is taken, when the clock of the node shows `now`. -/
def State.userAt (state : State) (token : Token) (now : Seconds) : Option UserName :=
  match state.sessions !! Secret.digest token with
  | some (.of user ends generation) =>
    if now < ends ∧ generation = state.generation user then some user else none
  | _ => none

/-! ## The actions -/

inductive Action where
  | register (user : UserName) (password : Password)
  | login (user : UserName) (password : Password)
  | logout (token : Token)
  | logoutAll (token : Token)
  | changePassword (user : UserName) (current next : Password)

/-- The action comes with `password` for `user`, and is refused if it does not fit. -/
def Action.Shows (action : Action) (user : UserName) (password : Password) : Prop :=
  action = .login user password ∨ ∃ next : Password, action = .changePassword user password next

/-- `now` is what the clock of the node showed. -/
inductive Result where
  | registered
  /-- Somebody has the name. -/
  | taken
  | issued (token : Token) (isToken : Secret.IsToken token) (now : Seconds)
  | loggedOut
  | changed
  /-- The password does not fit, or the token is not one of a session. -/
  | refused
  /-- Too many passwords for the user were wrong. The answer does not tell whether this one fits. -/
  | limited
  /-- The database has failed. -/
  | unavailable

/-- What the actions do in the state `state`. A session lasts `lifetime` seconds. The server chooses the text for a
password, among those that it fits, which token a login gives, among those whose digest was never in use, what the
clock shows, and when an action is `unavailable`. -/
inductive Step (lifetime : Nat) (state : State) : (action : Action) → (result : Result) → (after : State) → Prop
  | register {user : UserName} {password : Password} {text : Text} :
      state.texts !! user = none → Secret.fits text password = true →
      Step lifetime state (.register user password) .registered { state with texts := <[user := text]> state.texts }
  | taken {user : UserName} {password : Password} {text : Text} :
      state.texts !! user = some text → Step lifetime state (.register user password) .taken state
  | login {user : UserName} {password : Password} {text : Text} {token : Token} {isToken : Secret.IsToken token}
      {now : Seconds} :
      state.texts !! user = some text → Secret.fits text password = true →
      state.sessions !! Secret.digest token = none →
      Step lifetime state (.login user password) (.issued token isToken now)
        { state with sessions :=
            <[Secret.digest token := .of user (now + lifetime) (state.generation user)]> state.sessions }
  | logout {token : Token} {user : UserName} {now : Seconds} :
      state.userAt token now = some user →
      Step lifetime state (.logout token) .loggedOut
        { state with sessions := <[Secret.digest token := .ended]> state.sessions }
  | logoutAll {token : Token} {user : UserName} {now : Seconds} :
      state.userAt token now = some user →
      Step lifetime state (.logoutAll token) .loggedOut
        { state with generations := <[user := state.generation user + 1]> state.generations }
  | changePassword {user : UserName} {current next : Password} {text nextText : Text} :
      state.texts !! user = some text → Secret.fits text current = true → Secret.fits nextText next = true →
      Step lifetime state (.changePassword user current next) .changed
        { state with texts := <[user := nextText]> state.texts
                     generations := <[user := state.generation user + 1]> state.generations }
  | wrongPassword {action : Action} {user : UserName} {password : Password} :
      action.Shows user password → (∀ text, state.texts !! user = some text → Secret.fits text password = false) →
      Step lifetime state action .refused state
  | limited {action : Action} {user : UserName} {password : Password} :
      action.Shows user password → Step lifetime state action .limited state
  | noSession {action : Action} {token : Token} {now : Seconds} :
      action = .logout token ∨ action = .logoutAll token → state.userAt token now = none →
      Step lifetime state action .refused state
  | unavailable {action : Action} : Step lifetime state action .unavailable state

/-- A node finds that a session is over, and ends it for all nodes. Every action that comes with a token may do so. -/
inductive Expires (state : State) : (after : State) → Prop
  | ends {token : Token} {user : UserName} {ends now : Seconds} {generation : Nat} :
      state.sessions !! Secret.digest token = some (.of user ends generation) → ends ≤ now →
      Expires state { state with sessions := <[Secret.digest token := .ended]> state.sessions }

end Wandler.Account

namespace Wandler
open Account Perennial

/-- The application `A` has accounts, whose sessions last `lifetime` seconds: they are a part of its state, and its
actions have the actions on accounts among them. Only these change the accounts, but each action may find that a
session is over. -/
structure App.HasAccounts (A : App) (lifetime : Nat) where
  accounts : A.State → Account.State
  action : Account.Action → A.Action
  result : Account.Result → A.Result
  result_injective : ∀ {one other : Account.Result}, result one = result other → one = other
  own : ∀ {state after : A.State} {did : Account.Action} {got : A.Result}, A.step state (action did) got after →
    ∃ ownResult : Account.Result, got = result ownResult ∧
      (Step lifetime (accounts state) did ownResult (accounts after) ∨
        ownResult = .refused ∧ Expires (accounts state) (accounts after))
  others : ∀ {state after : A.State} {did : A.Action} {got : A.Result}, (∀ own, did ≠ action own) →
    A.step state did got after → Expires (accounts state) (accounts after) ∨ accounts after = accounts state
  environment : ∀ {state after : A.State}, A.environment state after → accounts after = accounts state

/-! ## What one step does -/

namespace Account

variable {lifetime : Nat} {before after : State}

/-- The accounts change in one of these ways. -/
inductive Moves (lifetime : Nat) (before after : State) : Prop
  | step {action : Action} {result : Result} : Step lifetime before action result after → Moves lifetime before after
  | expires : Expires before after → Moves lifetime before after
  | same : after = before → Moves lifetime before after

/-- A text stays, or somebody changes the password with one that fits it. -/
theorem Step.text {action : Action} {result : Result} (step : Step lifetime before action result after)
    {user : UserName} {text : Text} (has : before.texts !! user = some text) :
    after.texts !! user = some text ∨ ∃ current next : Password,
      action = .changePassword user current next ∧ result = .changed ∧ Secret.fits text current = true := by
  cases step with
  | @register other _ _ new _ =>
    refine .inl ((GMap.lookup_insert_ne _ _ ?_).trans has)
    rintro rfl; rw [new] at has; cases has
  | @changePassword other current next _ _ hasText fits _ =>
    by_cases same : other = user
    · subst same; cases hasText.symm.trans has; exact .inr ⟨_, _, rfl, rfl, fits⟩
    · exact .inl ((GMap.lookup_insert_ne _ _ same).trans has)
  | _ => exact .inl has

/-- A user who has a text goes on to have one. -/
theorem Moves.hasText (moves : Moves lifetime before after) {user : UserName}
    (has : ∃ text, before.texts !! user = some text) : ∃ text, after.texts !! user = some text := by
  obtain ⟨text, has⟩ := has
  cases moves with
  | step step =>
    rcases step.text has with has | ⟨_, _, rfl, rfl, -⟩
    · exact ⟨_, has⟩
    · cases step with
      | changePassword _ _ _ => exact ⟨_, GMap.lookup_insert _ _ _⟩
  | expires expires => cases expires; exact ⟨_, has⟩
  | same same => exact ⟨_, same ▸ has⟩

theorem Moves.generation_le (moves : Moves lifetime before after) (user : UserName) :
    before.generation user ≤ after.generation user := by
  cases moves with
  | step step =>
    cases step with
    | @logoutAll _ other _ _ =>
      unfold State.generation
      dsimp only
      rw [GMap.lookup_insert_eq_iff]
      split
      · next same => subst same; exact Nat.le_succ _
      · exact Nat.le_refl _
    | @changePassword other _ _ _ _ _ _ _ =>
      unfold State.generation
      dsimp only
      rw [GMap.lookup_insert_eq_iff]
      split
      · next same => subst same; exact Nat.le_succ _
      · exact Nat.le_refl _
    | _ => exact Nat.le_refl _
  | expires expires => cases expires; exact Nat.le_refl _
  | same same => exact same ▸ Nat.le_refl _

/-- A session that is there stays as it is, or ends. -/
theorem Moves.session (moves : Moves lifetime before after) {digest : Digest} {session : Session}
    (has : before.sessions !! digest = some session) :
    after.sessions !! digest = some session ∨ after.sessions !! digest = some .ended := by
  have insert (other : Digest) (new : Session) (isNew : other = digest → new = .ended) :
      (<[other := new]> before.sessions : GMap Digest Session) !! digest = some session ∨
        (<[other := new]> before.sessions : GMap Digest Session) !! digest = some .ended := by
    rw [GMap.lookup_insert_eq_iff]
    split
    · next same => exact .inr (congrArg some (isNew same))
    · exact .inl has
  cases moves with
  | step step =>
    cases step with
    | login _ _ unused => exact insert _ _ fun same => by rw [same, has] at unused; cases unused
    | logout _ => exact insert _ _ fun _ => rfl
    | _ => exact .inl has
  | expires expires => cases expires; exact insert _ _ fun _ => rfl
  | same same => exact .inl (same ▸ has)

/-- An ended session stays so. -/
theorem Moves.ended (moves : Moves lifetime before after) {digest : Digest}
    (has : before.sessions !! digest = some .ended) : after.sessions !! digest = some .ended :=
  (moves.session has).elim id id

/-- A session is from before, or from a login with this step. -/
theorem Step.session_from {action : Action} {result : Result} (step : Step lifetime before action result after)
    {digest : Digest} {user : UserName} {ends : Seconds} {generation : Nat}
    (has : after.sessions !! digest = some (.of user ends generation)) :
    before.sessions !! digest = some (.of user ends generation) ∨
    ∃ (password : Password) (text : Text) (token : Token) (isToken : Secret.IsToken token) (now : Seconds),
      action = .login user password ∧ result = .issued token isToken now ∧ Secret.digest token = digest ∧
      before.texts !! user = some text ∧
      Secret.fits text password = true ∧ ends = now + lifetime := by
  cases step with
  | login hasText fits _ =>
    dsimp only at has
    rw [GMap.lookup_insert_eq_iff] at has
    split at has
    · next same => cases has; exact .inr ⟨_, _, _, _, _, rfl, rfl, same, hasText, fits, rfl⟩
    · exact .inl has
  | logout _ =>
    dsimp only at has
    rw [GMap.lookup_insert_eq_iff] at has
    split at has
    · cases has
    · exact .inl has
  | _ => exact .inl has

/-- The action gives the user `user` the password `password`: it registers them, or changes their password. -/
inductive Sets (user : UserName) (password : Password) : Action → Result → Prop
  | register : Sets user password (.register user password) .registered
  | changePassword {current : Password} : Sets user password (.changePassword user current password) .changed

/-- A text is from before, or from a registration or a change with this step. -/
theorem Step.text_from {action : Action} {result : Result} (step : Step lifetime before action result after)
    {user : UserName} {text : Text} (has : after.texts !! user = some text) :
    before.texts !! user = some text ∨
    ∃ password : Password, Sets user password action result ∧ Secret.fits text password = true := by
  cases step with
  | register _ fits =>
    dsimp only at has
    rw [GMap.lookup_insert_eq_iff] at has
    split at has
    · next same => cases has; subst same; exact .inr ⟨_, .register, fits⟩
    · exact .inl has
  | changePassword _ _ fits =>
    dsimp only at has
    rw [GMap.lookup_insert_eq_iff] at has
    split at has
    · next same => cases has; subst same; exact .inr ⟨_, .changePassword, fits⟩
    · exact .inl has
  | _ => exact .inl has

theorem Expires.texts (expires : Expires before after) : after.texts = before.texts := by cases expires; rfl

theorem Step.registered {user : UserName} {password : Password}
    (step : Step lifetime before (.register user password) .registered after) :
    before.texts !! user = none ∧ ∃ text : Text, after.texts !! user = some text := by
  cases step with
  | register new _ => exact ⟨new, _, GMap.lookup_insert _ _ _⟩

theorem Step.changed {user : UserName} {current next : Password}
    (step : Step lifetime before (.changePassword user current next) .changed after) :
    (∃ text : Text, before.texts !! user = some text ∧ Secret.fits text current = true) ∧
    ∃ text : Text, after.texts !! user = some text ∧ Secret.fits text next = true := by
  cases step with
  | changePassword has fits fitsNext => exact ⟨⟨_, has, fits⟩, _, GMap.lookup_insert _ _ _, fitsNext⟩

theorem Step.issued {user : UserName} {password : Password} {token : Token} {isToken : Secret.IsToken token}
    {now : Seconds} (step : Step lifetime before (.login user password) (.issued token isToken now) after) :
    ∃ text : Text, before.texts !! user = some text ∧ Secret.fits text password = true := by
  cases step with
  | login has fits _ => exact ⟨_, has, fits⟩

/-- An action with the result `limited` changes nothing. -/
theorem Step.limited_same {action : Action} (step : Step lifetime before action .limited after) : after = before := by
  cases step; rfl

theorem Step.loggedOut {token : Token} (step : Step lifetime before (.logout token) .loggedOut after) :
    after.sessions !! Secret.digest token = some .ended := by
  cases step with
  | logout _ => exact GMap.lookup_insert _ _ _

theorem Expires.session_from (expires : Expires before after) {digest : Digest} {user : UserName} {ends : Seconds}
    {generation : Nat} (has : after.sessions !! digest = some (.of user ends generation)) :
    before.sessions !! digest = some (.of user ends generation) := by
  cases expires
  dsimp only at has
  rw [GMap.lookup_insert_eq_iff] at has
  split at has
  · cases has
  · exact has

theorem State.userAt_iff {state : State} {token : Token} {now : Seconds} {user : UserName} :
    state.userAt token now = some user ↔ ∃ ends : Seconds, now < ends ∧
      state.sessions !! Secret.digest token = some (.of user ends (state.generation user)) := by
  unfold State.userAt
  split
  · next other ends generation has =>
    rw [has]
    constructor
    · intro h
      split at h
      · next good => cases h; exact ⟨ends, good.1, by rw [good.2]⟩
      · cases h
    · rintro ⟨_, early, same⟩
      cases same
      exact ite_eq_left ⟨early, rfl⟩
  · next no =>
    exact ⟨nofun, fun ⟨_, _, has⟩ => absurd has (no _ _ _)⟩

/-- `token` is not one of a session of `user` which is good now or later. -/
def State.Gone (state : State) (digest : Digest) (user : UserName) : Prop :=
  state.sessions !! digest = some .ended ∨ ∃ (ends : Seconds) (generation : Nat),
    state.sessions !! digest = some (.of user ends generation) ∧ generation < state.generation user

theorem Moves.gone (moves : Moves lifetime before after) {digest : Digest} {user : UserName}
    (gone : before.Gone digest user) : after.Gone digest user := by
  rcases gone with ended | ⟨ends, generation, has, less⟩
  · exact .inl (moves.ended ended)
  · rcases moves.session has with has | ended
    · exact .inr ⟨ends, generation, has, Nat.lt_of_lt_of_le less (moves.generation_le user)⟩
    · exact .inl ended

theorem State.Gone.userAt {state : State} {token : Token} {user : UserName}
    (gone : state.Gone (Secret.digest token) user) (now : Seconds) : state.userAt token now = none := by
  cases h : state.userAt token now with
  | none => rfl
  | some other =>
    obtain ⟨_, _, has⟩ := State.userAt_iff.1 h
    rcases gone with ended | ⟨_, _, has', less⟩
    · cases ended.symm.trans has
    · cases has'.symm.trans has
      exact absurd less (Nat.lt_irrefl _)

/-- After a `logoutAll` no session that its user had is good again. -/
theorem Step.loggedOutAll {token other : Token} {user : UserName} {time otherTime : Seconds}
    (step : Step lifetime before (.logoutAll token) .loggedOut after) (isUser : before.userAt token time = some user)
    (wasUser : before.userAt other otherTime = some user) : after.Gone (Secret.digest other) user := by
  obtain ⟨_, _, session⟩ := State.userAt_iff.1 isUser
  obtain ⟨_, _, otherSession⟩ := State.userAt_iff.1 wasUser
  cases step with
  | logoutAll isUser' =>
    obtain ⟨_, _, session'⟩ := State.userAt_iff.1 isUser'
    cases session.symm.trans session'
    refine .inr ⟨_, _, otherSession, ?_⟩
    unfold State.generation
    dsimp only
    rw [GMap.lookup_insert]
    exact Nat.lt_succ_self _

/-- After a change of the password no session that the user had is good again. -/
theorem Step.changed_gone {user : UserName} {current next : Password} {token : Token} {time : Seconds}
    (step : Step lifetime before (.changePassword user current next) .changed after)
    (wasUser : before.userAt token time = some user) : after.Gone (Secret.digest token) user := by
  obtain ⟨_, _, session⟩ := State.userAt_iff.1 wasUser
  cases step with
  | changePassword _ _ _ =>
    refine .inr ⟨_, _, session, ?_⟩
    unfold State.generation
    dsimp only
    rw [GMap.lookup_insert]
    exact Nat.lt_succ_self _

end Account

/-! ## What holds in every run -/

namespace App.HasAccounts

variable {A : App} {lifetime : Nat} (has : A.HasAccounts lifetime)
include has

theorem moves {state after : A.State} {did : A.Action} {got : A.Result} (step : A.step state did got after) :
    Moves lifetime (has.accounts state) (has.accounts after) := by
  by_cases isOwn : ∃ own, did = has.action own
  · obtain ⟨_, rfl⟩ := isOwn
    obtain ⟨_, _, step | ⟨_, expires⟩⟩ := has.own step
    · exact .step step
    · exact .expires expires
  · exact (has.others (fun own same => isOwn ⟨own, same⟩) step).elim .expires .same

/-- What a step of the accounts keeps holds until the end of a run. -/
theorem stable (Q : Account.State → Prop)
    (keep : ∀ {before after : Account.State}, Moves lifetime before after → Q before → Q after)
    {trace rest : List (TraceItem A)} (here : ∀ state pending, A.Run trace state pending → Q (has.accounts state))
    {state : A.State} {pending : A.Pending} (run : A.Run (trace ++ rest) state pending) : Q (has.accounts state) :=
  run.stable (fun state => Q (has.accounts state)) (fun _ _ _ _ step => keep (has.moves step)) here
    fun _ _ change => keep (.same (has.environment change))

/-- Whoever is taken for a user has a token from a login as this user, with a password that fits the text which the
user had then, and `lifetime` has not passed since, by what the two nodes' clocks showed. Or the session was there at
the start. -/
theorem logged_in {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run trace state pending)
    {token : Token} {now : Seconds} {user : UserName} (isUser : (has.accounts state).userAt token now = some user) :
    (∃ (ends : Seconds) (generation : Nat), now < ends ∧
      (has.accounts A.initial).sessions !! Secret.digest token = some (.of user ends generation)) ∨
    ∃ (requestId : ReqId) (password : Password) (text : Text) (issued : Token) (isToken : Secret.IsToken issued)
      (loginTime : Seconds) (before : A.State),
      .action requestId (has.action (.login user password)) (has.result (.issued issued isToken loginTime)) before ∈
        trace ∧
      (has.accounts before).texts !! user = some text ∧ Secret.fits text password = true ∧
      Secret.digest issued = Secret.digest token ∧ now < loginTime + lifetime := by
  obtain ⟨ends, early, session⟩ := State.userAt_iff.1 isUser
  clear isUser
  generalize (has.accounts state).generation user = generation at session
  induction trace using snocInduction generalizing state pending with
  | nil =>
    generalize hU : ([] : List (TraceItem A)) = U at run
    cases run with
    | start => exact .inl ⟨ends, generation, early, session⟩
    | _ => simp at hU
  | snoc trace item ih =>
    obtain ⟨before, _, run, itemMoves⟩ := run.snoc
    have origin : (has.accounts before).sessions !! Secret.digest token = some (.of user ends generation) ∨
        ∃ (i : ReqId) (password : Password) (text : Text) (issued : Token) (isToken : Secret.IsToken issued)
          (loginTime : Seconds),
          item = .action i (has.action (.login user password)) (has.result (.issued issued isToken loginTime)) before ∧
          (has.accounts before).texts !! user = some text ∧ Secret.fits text password = true ∧
          Secret.digest issued = Secret.digest token ∧ ends = loginTime + lifetime := by
      cases item with
      | http _ => cases itemMoves; exact .inl session
      | action i did got _ =>
        obtain ⟨rfl, step⟩ := itemMoves
        by_cases isOwn : ∃ own, did = has.action own
        · obtain ⟨own, rfl⟩ := isOwn
          obtain ⟨_, rfl, step | ⟨_, expires⟩⟩ := has.own step
          · refine (step.session_from session).imp id ?_
            rintro ⟨password, text, issued, isToken, loginTime, rfl, rfl, same, hasText, fits, ends⟩
            exact ⟨i, password, text, issued, isToken, loginTime, rfl, hasText, fits, same, ends⟩
          · exact .inl (expires.session_from session)
        · exact .inl ((has.others (fun own same => isOwn ⟨own, same⟩) step).elim (·.session_from session)
            (· ▸ session))
      | environment _ _ =>
        obtain ⟨rfl, rfl, change⟩ := itemMoves
        exact .inl (has.environment change ▸ session)
    rcases origin with session | ⟨i, password, text, issued, isToken, loginTime, rfl, hasText, fits, same, rfl⟩
    · exact (ih run session).imp id fun ⟨i, p, t, k, f, l, s, h, rest⟩ =>
        ⟨i, p, t, k, f, l, s, List.mem_append_left _ h, rest⟩
    · exact .inr ⟨i, password, text, issued, isToken, loginTime, before,
        List.mem_append_right _ (List.mem_singleton.2 rfl), hasText, fits, same, early⟩

/-- A text was there before the last item of a run, or this item is a registration or a change that gave it. -/
theorem text_from_item {trace : List (TraceItem A)} {item : TraceItem A} {state : A.State} {pending : A.Pending}
    (run : A.Run (trace ++ [item]) state pending) {user : UserName} {text : Text}
    (hasText : (has.accounts state).texts !! user = some text) :
    ∃ (before : A.State) (pendingBefore : A.Pending), A.Run trace before pendingBefore ∧
      ((has.accounts before).texts !! user = some text ∨
        ∃ (i : ReqId) (password : Password) (did : Account.Action) (got : Account.Result),
          item = .action i (has.action did) (has.result got) before ∧ Sets user password did got ∧
          Secret.fits text password = true ∧ Step lifetime (has.accounts before) did got (has.accounts state)) := by
  obtain ⟨before, pendingBefore, run, itemMoves⟩ := run.snoc
  refine ⟨before, pendingBefore, run, ?_⟩
  cases item with
  | http _ => cases itemMoves; exact .inl hasText
  | action i did got _ =>
    obtain ⟨rfl, step⟩ := itemMoves
    by_cases isOwn : ∃ own, did = has.action own
    · obtain ⟨own, rfl⟩ := isOwn
      obtain ⟨_, rfl, step | ⟨_, expires⟩⟩ := has.own step
      · refine (step.text_from hasText).imp id ?_
        rintro ⟨password, sets, fits⟩
        exact ⟨i, password, _, _, rfl, sets, fits, step⟩
      · exact .inl (expires.texts ▸ hasText)
    · exact .inl ((has.others (fun own same => isOwn ⟨own, same⟩) step).elim (·.texts ▸ hasText) (· ▸ hasText))
  | environment _ _ =>
    obtain ⟨rfl, rfl, change⟩ := itemMoves
    exact .inl (has.environment change ▸ hasText)

/-- The text of a user is from a registration or a change of the password, and this password fits it. Or it was there at
the start. -/
theorem text_from {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run trace state pending)
    {user : UserName} {text : Text} (hasText : (has.accounts state).texts !! user = some text) :
    (has.accounts A.initial).texts !! user = some text ∨
    ∃ (requestId : ReqId) (password : Password) (did : Account.Action) (got : Account.Result) (before : A.State),
      .action requestId (has.action did) (has.result got) before ∈ trace ∧ Sets user password did got ∧
      Secret.fits text password = true := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    generalize hU : ([] : List (TraceItem A)) = U at run
    cases run with
    | start => exact .inl hasText
    | _ => simp at hU
  | snoc trace item ih =>
    obtain ⟨before, _, run, hasText | ⟨i, password, did, got, rfl, sets, fits, -⟩⟩ := has.text_from_item run hasText
    · exact (ih run hasText).imp id fun ⟨i, p, d, g, s, h, rest⟩ => ⟨i, p, d, g, s, List.mem_append_left _ h, rest⟩
    · exact .inr ⟨i, password, did, got, before, List.mem_append_right _ (List.mem_singleton.2 rfl), sets, fits⟩

/-- Only somebody who has sent a password that fits the text of a user changes this text: if the user has the text
`text` at some moment (`had`) and no longer has it at the end, there was such a change in between. -/
theorem changed_by_owner {earlier later : List (TraceItem A)} {firstId : ReqId} {firstAction : A.Action}
    {firstResult : A.Result} {firstState state : A.State} {pending : A.Pending}
    (run : A.Run (earlier ++ .action firstId firstAction firstResult firstState :: later) state pending)
    {user : UserName} {text : Text} (had : (has.accounts firstState).texts !! user = some text)
    (hasNot : (has.accounts state).texts !! user ≠ some text) :
    ∃ (requestId : ReqId) (current next : Password) (before : A.State),
      .action requestId (has.action (.changePassword user current next)) (has.result .changed) before ∈
        .action firstId firstAction firstResult firstState :: later ∧
      Secret.fits text current = true := by
  -- what one action does
  have moves {before after : A.State} {i : ReqId} {did : A.Action} {got : A.Result} (step : A.step before did got after)
      (hasText : (has.accounts before).texts !! user = some text) : (has.accounts after).texts !! user = some text ∨
      ∃ current next : Password, TraceItem.action (A := A) i did got before =
        .action i (has.action (.changePassword user current next)) (has.result .changed) before ∧
        Secret.fits text current = true := by
    by_cases isOwn : ∃ own, did = has.action own
    · obtain ⟨own, rfl⟩ := isOwn
      obtain ⟨_, rfl, step | ⟨_, expires⟩⟩ := has.own step
      · refine (step.text hasText).imp id ?_
        rintro ⟨current, next, rfl, rfl, fits⟩
        exact ⟨current, next, rfl, fits⟩
      · exact .inl (expires.texts ▸ hasText)
    · exact .inl ((has.others (fun own same => isOwn ⟨own, same⟩) step).elim (·.texts ▸ hasText) (· ▸ hasText))
  induction later using snocInduction generalizing state pending with
  | nil =>
    obtain ⟨_, _, _, rfl, step⟩ := run.snoc
    rcases moves step had with hasText | ⟨current, next, same, fits⟩
    · exact absurd hasText hasNot
    · exact ⟨firstId, current, next, _, List.mem_singleton.2 same.symm, fits⟩
  | snoc later item ih =>
    rw [← List.cons_append, ← List.append_assoc] at run
    obtain ⟨before, _, run, itemMoves⟩ := run.snoc
    have wider {found : TraceItem A} (mem : found ∈ .action firstId firstAction firstResult firstState :: later) :
        found ∈ .action firstId firstAction firstResult firstState :: (later ++ [item]) :=
      (List.cons_append .. ▸ List.mem_append_left [item] mem)
    by_cases hasText : (has.accounts before).texts !! user = some text
    case neg =>
      obtain ⟨i, current, next, s, mem, fits⟩ := ih run hasText
      exact ⟨i, current, next, s, wider mem, fits⟩
    cases item with
    | http _ => cases itemMoves; exact absurd hasText hasNot
    | environment _ _ =>
      obtain ⟨rfl, rfl, change⟩ := itemMoves
      exact absurd (has.environment change ▸ hasText) hasNot
    | action i did got here =>
      obtain ⟨rfl, step⟩ := itemMoves
      rcases moves (i := i) step hasText with hasText | ⟨current, next, same, fits⟩
      · exact absurd hasText hasNot
      · refine ⟨i, current, next, here, ?_, fits⟩
        rw [← List.cons_append, ← same]
        exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- The state after an action on accounts with a result that is not `refused`. -/
theorem after_action {before : List (TraceItem A)} {state stateBefore : A.State} {pending : A.Pending}
    {requestId : ReqId} {did : Account.Action} {got : Account.Result}
    (run : A.Run (before ++ [.action requestId (has.action did) (has.result got) stateBefore]) state pending)
    (notRefused : got ≠ .refused := by simp) :
    Step lifetime (has.accounts stateBefore) did got (has.accounts state) := by
  obtain ⟨_, _, _, rfl, step⟩ := run.snoc
  obtain ⟨_, same, step | ⟨rfl, _⟩⟩ := has.own step
  · exact has.result_injective same ▸ step
  · exact absurd (has.result_injective same) notRefused

/-- No name is registered twice. -/
theorem registered_once {before between later : List (TraceItem A)} {state firstState secondState : A.State}
    {pending : A.Pending} {firstId secondId : ReqId} {user : UserName} {password other : Password}
    (run : A.Run (before ++
      .action firstId (has.action (.register user password)) (has.result .registered) firstState :: (between ++
        .action secondId (has.action (.register user other)) (has.result .registered) secondState :: later))
      state pending) : False := by
  rw [List.append_cons, ← List.append_assoc] at run
  rw [List.append_cons] at run
  obtain ⟨_, _, run⟩ := run.prefix
  have new := (has.after_action run).registered.1
  obtain ⟨_, _, run, rfl, _⟩ := run.snoc
  obtain ⟨text, hasText⟩ := has.stable (fun accounts => ∃ text, accounts.texts !! user = some text)
    (fun moves => moves.hasText) (fun _ _ run => (has.after_action run).registered.2) run
  rw [new] at hasText; cases hasText

/-- After a logout nobody is taken for a user because of the token, at any time. -/
theorem no_user_after_logout {before later : List (TraceItem A)} {state stateBefore : A.State} {pending : A.Pending}
    {requestId : ReqId} {token : Token}
    (run : A.Run (before ++ .action requestId (has.action (.logout token)) (has.result .loggedOut) stateBefore ::
      later) state pending) (now : Seconds) : (has.accounts state).userAt token now = none := by
  rw [List.append_cons] at run
  have ended := has.stable (fun accounts => accounts.sessions !! Secret.digest token = some .ended)
    (fun moves => moves.ended) (fun _ _ run => (has.after_action run).loggedOut) run
  exact State.Gone.userAt (user := []) (.inl ended) now

/-- After a `logoutAll` nobody is taken for the user because of a token that was good before, be it the one that came
with the request or another one. -/
theorem no_user_after_logoutAll {before later : List (TraceItem A)} {state stateBefore : A.State} {pending : A.Pending}
    {requestId : ReqId} {token other : Token} {user : UserName} {time otherTime : Seconds}
    (run : A.Run (before ++ .action requestId (has.action (.logoutAll token)) (has.result .loggedOut) stateBefore ::
      later) state pending) (isUser : (has.accounts stateBefore).userAt token time = some user)
    (wasUser : (has.accounts stateBefore).userAt other otherTime = some user) (now : Seconds) :
    (has.accounts state).userAt other now = none := by
  rw [List.append_cons] at run
  exact State.Gone.userAt (has.stable (fun accounts => accounts.Gone (Secret.digest other) user)
    (fun moves => moves.gone) (fun _ _ run => (has.after_action run).loggedOutAll isUser wasUser) run) now

/-- So it is after a change of the password, with all tokens that were good for the user before. -/
theorem no_user_after_change {before later : List (TraceItem A)} {state stateBefore : A.State} {pending : A.Pending}
    {requestId : ReqId} {user : UserName} {current next : Password} {token : Token} {time : Seconds}
    (run : A.Run (before ++ .action requestId (has.action (.changePassword user current next)) (has.result .changed)
      stateBefore :: later) state pending)
    (wasUser : (has.accounts stateBefore).userAt token time = some user) (now : Seconds) :
    (has.accounts state).userAt token now = none := by
  rw [List.append_cons] at run
  exact State.Gone.userAt (has.stable (fun accounts => accounts.Gone (Secret.digest token) user)
    (fun moves => moves.gone) (fun _ _ run => (has.after_action run).changed_gone wasUser) run) now

/-- Whoever changes the password of a user has sent one that fits the text which the user had. -/
theorem change_needs_password {before later : List (TraceItem A)} {state stateBefore : A.State} {pending : A.Pending}
    {requestId : ReqId} {user : UserName} {current next : Password}
    (run : A.Run (before ++ .action requestId (has.action (.changePassword user current next)) (has.result .changed)
      stateBefore :: later) state pending) :
    ∃ text : Text, (has.accounts stateBefore).texts !! user = some text ∧ Secret.fits text current = true := by
  rw [List.append_cons] at run
  obtain ⟨_, _, run⟩ := run.prefix
  exact (has.after_action run).changed.1

/-- After a change of the password to `next`, the text of the user is one that `next` fits, or the password of a later
change. -/
theorem text_after_change {before between : List (TraceItem A)} {state changeState : A.State} {pending : A.Pending}
    {changeId : ReqId} {user : UserName} {current next : Password}
    (run : A.Run (before ++ [.action changeId (has.action (.changePassword user current next)) (has.result .changed)
      changeState] ++ between) state pending)
    {text : Text} (hasText : (has.accounts state).texts !! user = some text) :
    ∃ last : Password, Secret.fits text last = true ∧
      (last = next ∨ ∃ (requestId : ReqId) (former : Password) (stateBefore : A.State),
        .action requestId (has.action (.changePassword user former last)) (has.result .changed) stateBefore ∈
          between) := by
  induction between using snocInduction generalizing state pending with
  | nil =>
    rw [List.append_nil] at run
    obtain ⟨other, hasOther, fits⟩ := (has.after_action run).changed.2
    cases hasOther.symm.trans hasText
    exact ⟨next, fits, .inl rfl⟩
  | snoc between item ih =>
    rw [← List.append_assoc] at run
    obtain ⟨stateBefore, _, runBefore, hasText | ⟨i, password, did, got, rfl, sets, fits, step⟩⟩ :=
      has.text_from_item run hasText
    · obtain ⟨last, fits, origin⟩ := ih runBefore hasText
      exact ⟨last, fits, origin.imp id fun ⟨i, former, s, h⟩ => ⟨i, former, s, List.mem_append_left _ h⟩⟩
    cases sets with
    | register =>
      -- the user has a text since the change
      obtain ⟨_, hasBefore⟩ := has.stable (fun accounts => ∃ text, accounts.texts !! user = some text)
        (fun moves => moves.hasText) (fun _ _ run => (has.after_action run).changed.2.imp fun _ => And.left) runBefore
      cases step.registered.1.symm.trans hasBefore
    | changePassword => exact ⟨password, fits, .inr ⟨i, _, _, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩⟩

/-- A login after a change of the password needs the new one, `next`, or that of a later change: the password of the
login fits a text which that one fits too. So the password from before the change is of no use, unless the two fit one
text. -/
theorem login_after_change {before between later : List (TraceItem A)} {state changeState loginState : A.State}
    {pending : A.Pending} {changeId loginId : ReqId} {user : UserName} {current next password : Password}
    {token : Token} {isToken : Secret.IsToken token} {now : Seconds}
    (run : A.Run (before ++
      .action changeId (has.action (.changePassword user current next)) (has.result .changed) changeState ::
      (between ++ .action loginId (has.action (.login user password)) (has.result (.issued token isToken now))
        loginState :: later)) state pending) :
    ∃ (last : Password) (text : Text), Secret.fits text last = true ∧ Secret.fits text password = true ∧
      (last = next ∨ ∃ (requestId : ReqId) (former : Password) (stateBefore : A.State),
        .action requestId (has.action (.changePassword user former last)) (has.result .changed) stateBefore ∈
          between) := by
  rw [List.append_cons, ← List.append_assoc] at run
  rw [List.append_cons] at run
  obtain ⟨_, _, run⟩ := run.prefix
  obtain ⟨text, hasText, fits⟩ := (has.after_action run).issued
  obtain ⟨_, _, run, rfl, _⟩ := run.snoc
  obtain ⟨last, fitsLast, origin⟩ := has.text_after_change run hasText
  exact ⟨last, text, fitsLast, fits, origin⟩

end App.HasAccounts

end Wandler
