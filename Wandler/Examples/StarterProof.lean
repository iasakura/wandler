/-
The handlers of examples/starter/starter.go follow the model of `Wandler/Examples/Starter.lean`.

The server keeps nothing in memory. The state of the model is in an invariant with what the database holds, and
`Starter.Stores` says how the two agree (`Starter.stored`, a `StoredApp` of `Wandler/App/Stored.lean`).

* A `GET` takes its action when its view begins. Its result is the one that the model gives for the state that the view
  sees (`Starter.look`).
* A `PUT` takes its action when its transaction commits.
* If the database fails, the request takes the action with the result `unavailable`.

`serveX_does` says for each route that its function does what the model says, and `wp_New` that the handler that `New`
makes follows the model.
-/
module

public import Wandler.App.Stored
public import Wandler.Examples.StarterStores
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Health
public import Wandler.Proof.Input
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Http
public import Wandler.Proof.Json.Init
public import Wandler.Proof.Json.Lists
public import Wandler.Proof.Kv
public import Wandler.Proof.Program
public import Wandler.Proof.Request
public import Wandler.Proof.Retry
public import Wandler.Proof.Url
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.starter

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.Starter

open Perennial

/-! ## The application with its state in the database -/

instance : Pos.Countable Item :=
  .ofInjective (fun x => Pos.Countable.encode (x.name, x.value)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; simpa using h

/-- A result as numbers, to show that there are countably many. -/
def Result.code : Result → Nat × Bytes
  | .kept value => (0, value)
  | .missing => (1, [])
  | .healthy => (2, [])
  | .unavailable => (3, [])

instance : Pos.Countable Result :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun s t h => by
    have h := Pos.encode_inj h
    cases s <;> cases t <;> simp_all [Result.code]

instance : Pos.Countable app.State := inferInstanceAs (Pos.Countable (List Item))
instance : Pos.Countable app.Result := inferInstanceAs (Pos.Countable Result)

/-- The application, with its state in the database. -/
abbrev stored : StoredApp where
  app := app
  Stores := Stores
  response _ result := result.response
  response_valid _ result := by cases result <;> exact Response.json_valid (by omega) (by omega)
  unavailable := .unavailable
  refuses _ _ := .unavailable

/-- What a `GET` finds: the result of the action as a function of the state. -/
def look (items : Items) (name : Bytes) : Result :=
  match items.find? fun item => item.name = name with
  | some item => .kept item.value
  | none => .missing

theorem step_look (items : Items) (name : Bytes) : Step items (.get name) (look items name) items := by
  unfold look
  split
  · next item found =>
    obtain rfl : item.name = name := by simpa using List.find?_some found
    exact .get (List.mem_of_find?_eq_some found)
  · next missing => exact .getMissing fun item mem => by simpa using List.find?_eq_none.1 missing item mem

/-- What a `GET` finds is what it reads in the database. -/
theorem look_eq {store : KvStore} {items : Items} (stores : Stores store items) (name : Bytes) :
    look items name = match store !! (ascii "items", name) with
      | some value => .kept value
      | none => .missing := by
  unfold look
  split
  · next item found =>
    obtain rfl : item.name = name := by simpa using List.find?_some found
    rw [stores.lookup.2 (List.mem_of_find?_eq_some found)]
  · next missing =>
    cases row : store !! (ascii "items", name) with
    | none => rfl
    | some value => have other := List.find?_eq_none.1 missing _ (stores.lookup.1 row); simp at other

end Wandler.Starter

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.starter

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.starter.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.examples.starter

variable (names : AppNames)

/-- The functions of the server at `s` may be called. -/
def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : server),
    "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.starter ∗
    "#Hs" ∷ s ↦□ server ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hdb" ∷ Starter.stored.inDatabase names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) names s) := by
  unfold isServer named; infer_instance

/-! ## Reading and answering -/

/-- `readValue` returns what `valueOf?` is. -/
theorem wp_readValue (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }} (App (Val (@! readValue)) (Val #r))
    {{ (value : GoString) (ok : Bool), RET (PairV #value #ok);
        ⌜Starter.valueOf? request = if ok then some value else none⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply json.wp_Body $$ [$Hr] as %body %isJson ⟨-, Hbody⟩
  cases Hjson : request.json with
  | none =>
    icases Hbody with %Hbody
    subst Hbody
    wp_auto
    iapply HΦ $$ %([]) %false
    ipureintro
    unfold Starter.valueOf?; rw [Hjson]; rfl
  | some value =>
    icases Hbody with ⟨%Hok, #Hbody⟩
    subst Hok
    wp_auto
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member #Hmember
    wp_apply json.wp_Value_AsString $$ [$Hmember] as %text %isText %same
    iapply HΦ $$ %text %isText
    ipureintro
    unfold Starter.valueOf?; rw [Hjson]; exact same

theorem wp_respondValue (w : Loc) (value : GoString) :
    {{ (ownWriter w .initial : IProp GF) }} (App (App (Val (@! respondValue)) (Val #w)) (Val #value))
    {{ RET #(); ownWriter w (Starter.Result.kept value).response }} := by
  wp_start as Hw
  wp_auto
  wp_apply json.wp_String as %text #Htext
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply json.wp_Object _ _ _ [(go!"value", .string value)] $$ [$Hsl] as %object #Hobject
  · iapply json.areMembers_cons
    iframe Htext
    iapply json.areMembers_nil
  wp_apply json.wp_Respond w 200 object _ (by omega) $$ [$Hw $Hobject] as Hw
  iapply HΦ
  rw [show (Starter.Result.kept value).response = .json 200 (.object [(go!"value", .string value)]) from rfl]
  iexact Hw

theorem wp_unavailable (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w Starter.Result.unavailable.response }} := by
  wp_start as Hw
  wp_auto
  wp_apply json.wp_RespondError w 503 _ (by omega) $$ [$Hw] as Hw
  iapply HΦ
  rw [show Starter.Result.unavailable.response = Wandler.errorResponse 503 go!"try again" from rfl]
  iexact Hw

/-! ## The requests -/

/-- `GET /items/NAME` -/
theorem wp_get (w : Loc) (name : GoString) :
    Starter.stored.Answers (GF := GF) names pkg_id.github_com.iasakura.wandler.examples.starter w (.get name)
      (App (App (Val (@! get)) (Val #w)) (Val #name)) := by
  intro requestId
  wp_start as ⟨#Hdb, Hw, Hleft⟩
  wp_auto
  wp_apply Starter.stored.wp_BeginView names requestId _ (Starter.look · name)
    (fun items => Starter.step_look items name) $$ [$Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply kv.wp_View_Get $$ [$Hv] as %row ⟨Hv, %isRow⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  cases sees with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer Starter.stored (.get name) .unavailable
  | some store =>
  icases Hleft with ⟨%items, %stores, Hleft⟩
  have looked := Starter.look_eq stores name
  rw [show store !! (ascii "items", name) = row from (isRow store rfl).symm] at looked
  rw [Option.isSome_some, looked]
  wp_auto
  cases row with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply json.wp_RespondError w 404 _ (by omega) $$ [$Hw] as Hw
    stored_answer Starter.stored (.get name) .missing
  | some value =>
    rw [Option.isSome_some, Option.getD_some]
    wp_auto
    wp_apply wp_respondValue $$ [$Hw] as Hw
    stored_answer Starter.stored (.get name) (.kept value)

/-- `PUT /items/NAME`, when the request is as it has to be. -/
theorem wp_put (s w : Loc) (name value : GoString) (requestId : ReqId) :
    {{ isServer (GF := GF) names s ∗ ownWriter w .initial ∗
        Starter.stored.left names requestId (.put ⟨name, value⟩) }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"put")) (Val #w)) (Val #name)) (Val #value))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        Starter.stored.app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  ipersist name
  ipersist value
  wp_apply Starter.stored.wp_DoOrStop names requestId (.put ⟨name, value⟩) _ _ _ iprop(True)
    (fun result => iprop(⌜result = .kept value⌝)) (fun _ => by iintro -; itrivial) $$ [$Hdb $Hstop $Hleft] as %committed Hout
  · isplitr
    · itrivial
    -- The transaction puts the row, and the model takes the action when it commits.
    iintro !> %t %Ψ !> ⟨-, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply kv.wp_Put $$ [$Ht] as Ht
    iapply HΨ $$ %true
    iframe Ht
    simp only [↓reduceIte]
    iexists .kept value
    ipureintro
    refine ⟨fun store items stores current => ⟨_, .put, ?_⟩, rfl⟩
    simp only [KvTxn.apply_put]
    exact stores.put ⟨name, value⟩
  cases committed with
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isResult⟩
    subst isResult
    wp_auto
    wp_apply wp_respondValue $$ [$Hw] as Hw
    stored_answer Starter.stored (.put ⟨name, value⟩) (.kept value)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer Starter.stored (.put ⟨name, value⟩) .unavailable

/-! ## The functions of the routes -/

theorem servePut_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Starter.app.does names (methods (go.GoType.PointerType server.ty) go!"servePut" #s)
        fun request values => match Starter.valueOf? request with
          | some value =>
            if IsName (segmentOf values (ascii "name")) then
              Starter.act (.put ⟨segmentOf values (ascii "name"), value⟩)
            else .respond Starter.badItem
          | none => .respond Starter.badItem := by
  iintro #Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  generalize segmentOf values (ascii "name") = name
  wp_apply wp_readValue $$ [$Hr] as %value %ok %isValue
  rw [isValue]
  cases ok with
  | false =>
    wp_auto
    wp_apply json.wp_RespondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Starter.badItem
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; exact Response.json_valid (by omega) (by omega)
  | true =>
    wp_auto
    wp_apply input.wp_IsName
    simp only [↓reduceIte]
    by_cases isName : IsName name
    · rw [decide_true_of isName, ite_eq_left isName]
      wp_auto
      wp_apply wp_put names s w name value requestId $$ [$Hserver $Hw $Hleft] as %response Hanswer
      iapply HΦ $$ Hanswer
    · rw [decide_false_of isName, ite_eq_right isName]
      wp_auto
      wp_apply json.wp_RespondError w 400 _ (by omega) $$ [$Hw] as Hw
      iapply HΦ $$ %Starter.badItem
      iframe
      ipureintro; exact Response.json_valid (by omega) (by omega)

theorem serveGet_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Starter.app.does names (methods (go.GoType.PointerType server.ty) go!"serveGet" #s)
        fun _ values => Starter.act (.get (segmentOf values (ascii "name"))) := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  wp_apply wp_get $$ [$Hpkg $Hdb $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-- `serveHealth` answers 200 or 503, as `Serving` says. The model allows both. -/
theorem serveHealth_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Starter.app.does names (methods (go.GoType.PointerType server.ty) go!"serveHealth" #s)
        fun _ _ => Starter.act .health := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_route
  iapply wp_fupd
  wp_apply json.wp_RespondHealth $$ [$Hhealth $Hw] as %serving Hw
  let result : Starter.Result := if serving then .healthy else .unavailable
  imod Starter.stored.take names requestId .health result (fun _ => by cases serving <;> constructor)
    $$ Hdb Hleft with Hleft
  imodintro
  rw [show healthResponse serving = result.response by cases serving <;> rfl]
  stored_answer Starter.stored .health result

/-! ## The handler -/

/-- `New` makes a handler that follows the model, if the database holds its state. -/
theorem wp_New (stop : GoFunc) (health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.starter ∗
        isStop stop ∗ wandler.isHealth health ∗ Starter.stored.inDatabase names }}
      (App (App (Val (@! New)) (Val #stop)) (Val #health))
    {{ (m : Loc), RET #m; Starter.app.serves names m }} := by
  wp_start as ⟨#Hstop, #Hhealth, #Hdb⟩
  wp_auto
  irename «$r0» => Hs
  generalize «$r0_ptr» = s at *
  ipersist Hs
  iapply wp_fupd
  wp_apply wandler.wp_NewMux as %m Hmux
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType server.ty) name #s
  let functions := [method go!"servePut", method go!"serveGet", method go!"serveHealth"]
  wp_add_routes m functions Starter.routes
  imod Starter.app.serves_of_routes names m functions Starter.routes rfl (isServer names s)
    (each_does [servePut_does names s, serveGet_does names s, serveHealth_does names s]) $$ Hmux [] with #Hserves
  · unfold isServer
    iexists _
    iframe #
  imodintro
  iapply HΦ $$ Hserves

end proof

end github_com.iasakura.wandler.examples.starter

end Perennial
