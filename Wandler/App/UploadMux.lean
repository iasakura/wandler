/-
The rule to prove a server that uses an `UploadMux` against a model with a procedure for each route.

Each route is proved on its own, as for a `Mux` (`Wandler/App/Mux.lean`):

* a function that was added with `Handle` has to do its procedure for complete requests (`App.does`), as in a
  `Mux`. In the model the procedure of its route is `takesUpTo maxBody procedure`;
* a function that was added with `HandleUpload` reads the body while it arrives. `App.doesUpload` says what it
  has to do.

`App.servesUploads_of_routes` puts them together. `App.wp_ServeUploads` is the rule for the call of
`ServeUploads`, and `App.wp_ServeAllUploads` that for the call of `ServeAllUploads`.
-/
module

public import Wandler.App.Mux
public import Wandler.App.RouteTable
public import Wandler.App.UploadApp
public import Wandler.Proof.StreamApp
public import Wandler.Proof.ServeAllUploads
public import Wandler.Proof.UploadMux
public import Wandler.Proof.Uploads

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section rule
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

open github_com.iasakura.wandler

/-- `f(w, r, values, body)` does `procedure` for a request of which the head has arrived. It gets the request
`r` without its body, and may read the body with `canRead`. The model does `procedure` for the whole request,
whatever its body will be. When `f` returns, one of three is the case:

* it has read the whole body, `got`, has taken the actions of the procedure, and gives its response;
* it has read only `got`, and gives a response all the same. It is that of the procedure for every request
  that begins with this, and the procedure takes no action for them;
* the rest of the body does not come, or the client is gone. -/
def App.doesUpload (f : GoFunc) (procedure : RouteProcedure A.Action A.Result) : IProp GF :=
  iprop(□ ∀ (w p body : Loc) (requestId : ReqId) (request : Request) (s : GoSlice) (values : List Param)
      (reading : Bytes → IProp GF) (taken : Bytes → Option Response → IProp GF) (lost : IProp GF),
    {{ ⌜∀ whole : Request, request.Begins whole → A.procedure whole = procedure whole values⌝ ∗
        ownRequest p request ∗ ⌜request.body = []⌝ ∗ ownWriter w .initial ∗ s ↦* values.map Param.toGo ∗
        reading [] ∗ canRead (UploadContract.ofApp A names) requestId request reading taken lost w body }}
      (Expr.App (Expr.App (Expr.App (Expr.App (Val #f) (Val #w)) (Val #p)) (Val #s)) (Val #body))
    {{ RET #();
        (∃ (got : Bytes) (response : Response) (flushed : Bool),
          ownStreamWriter (taken got) flushed w response ∗ ⌜response.Valid⌝ ∗
            A.remaining names requestId (.respond response)) ∨
        (∃ (got : Bytes) (response : Response),
          reading got ∗ ownWriter w response ∗ ⌜response.Valid⌝ ∗
            ⌜∀ whole : Request, { request with body := got }.Begins whole →
              procedure whole values = .respond response⌝) ∨
        lost }})

instance App.doesUpload_persistent (f : GoFunc) (procedure : RouteProcedure A.Action A.Result) :
    Persistent (A.doesUpload (GF := GF) names f procedure) := by
  unfold App.doesUpload; infer_instance

/-- What is left to do when the whole body has been read, `got`, is the procedure. -/
theorem App.doesUpload_pre {procedure : RouteProcedure A.Action A.Result} {request : Request}
    {values : List Param}
    (model : ∀ whole : Request, request.Begins whole → A.procedure whole = procedure whole values)
    (noBody : request.body = []) (requestId : ReqId) (got : Bytes) :
    (UploadContract.ofApp (GF := GF) A names).pre requestId { request with body := got } =
      A.remaining names requestId (procedure { request with body := got } values) := by
  rw [← model { request with body := got } ⟨rfl, by rw [noBody]; exact List.nil_prefix⟩]
  rfl

theorem App.answersEarly_mayGiveEarly {seen : Request} {response : Response}
    (right : A.AnswersEarly seen response) (i : ReqId) :
    ⊢ (UploadContract.ofApp (GF := GF) A names).mayGiveEarly i seen response := by
  show ⊢ iprop(⌜∃ answer : Response,
    A.AnswersEarly seen answer ∧ response.onWire seen.method = answer.onWire seen.method⌝)
  ipureintro; exact ⟨response, right, rfl⟩

/-- The procedure that the model has for a route: that of its function, for all bodies or for those that are not too
long. -/
def RouteFunc.inModel (maxBody : Nat) (handler : RouteFunc × RouteProcedure A.Action A.Result) :
    RouteProcedure A.Action A.Result :=
  match handler with
  | (.whole _, procedure) => takesUpTo maxBody procedure
  | (.upload _, procedure) => procedure

/-- The function of a route does its procedure. -/
def App.doesRoute (handler : RouteFunc × RouteProcedure A.Action A.Result) : IProp GF :=
  match handler with
  | (.whole f, procedure) => A.does names f procedure
  | (.upload f, procedure) => A.doesUpload names f procedure

instance App.doesRoute_persistent (handler : RouteFunc × RouteProcedure A.Action A.Result) :
    Persistent (A.doesRoute (GF := GF) names handler) := by
  obtain ⟨f | f, procedure⟩ := handler <;> unfold App.doesRoute <;> dsimp only <;> infer_instance

/-- The `UploadMux` at `m` is a handler for `ServeUploads` that follows the model `A`. -/
def App.servesUploads (m : Loc) : IProp GF :=
  isUploadHandler (fun _ => iprop(True)) (UploadContract.ofApp A names)
    (interface.mk (go.PointerType UploadMux.ty) #m)

instance App.servesUploads_persistent (m : Loc) : Persistent (A.servesUploads (GF := GF) names m) := by
  unfold App.servesUploads; infer_instance

/-- An `UploadMux` follows the model if the function of each route does the procedure of that route. -/
theorem App.uploadMux_isUploadHandler (m : Loc) (maxBody : w64)
    (routes : List (Route (RouteFunc × RouteProcedure A.Action A.Result)))
    (model : A.procedure =
      routedProcedure (routes.map (Route.map (RouteFunc.inModel A (uint.nat maxBody))))) :
    ⊢ isUploadMux m maxBody (routes.map (Route.map (·.1))) -∗
      ([∗list] route ∈ routes, A.doesRoute (GF := GF) names route.handler) -∗
      A.servesUploads names m := by
  have follows (request : Request) : A.procedure request =
      match routing routes request with
      | .found handler values => RouteFunc.inModel A (uint.nat maxBody) handler request values
      | .refused response => .respond response := by
    rw [model, routedProcedure, routing_map]
    cases routing routes request <;> rfl
  have same (seen whole : Request) (begins : seen.Begins whole) :
      routing routes whole = routing routes seen := by rw [← begins.1]; rfl
  have found {request : Request} {f : RouteFunc} {values : List Param}
      (h : routing (routes.map (Route.map (·.1))) request = .found f values) :
      ∃ procedure, routing routes request = .found (f, procedure) values := by
    rw [routing_map] at h
    cases hr : routing routes request with
    | found handler _ =>
      rw [hr] at h
      simp only [Routing.map, Routing.found.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨handler.2, rfl⟩
    | refused _ => rw [hr] at h; cases h
  iintro #Hmux #Hroutes
  unfold App.servesUploads
  iapply isUploadMux_isUploadHandler (fun _ => iprop(True)) (UploadContract.ofApp A names) m maxBody _ ?_ ?_
    $$ Hmux
  · -- no function gets the request
    intro i seen response h
    refine A.answersEarly_mayGiveEarly names (fun whole begins => ?_) i
    rw [routing_map] at h
    have h : routing routes seen = .refused response := by
      cases hr : routing routes seen with
      | found _ _ => rw [hr] at h; cases h
      | refused _ => rw [hr] at h; cases h; rfl
    rw [follows, same seen whole begins, h]
  · -- the body is too long
    intro i seen f values h long
    refine A.answersEarly_mayGiveEarly names (fun whole begins => ?_) i
    obtain ⟨procedure, h⟩ := found h
    rw [follows, same seen whole begins, h]
    have : ¬ whole.body.length ≤ uint.nat maxBody := by have := begins.2.length_le; omega
    simp only [RouteFunc.inModel, takesUpTo, ite_eq_right this]
  · iintro !> %route %mem
    have does {request : Request} {f : RouteFunc} {procedure : RouteProcedure A.Action A.Result}
        {values : List Param} (h : routing routes request = .found (f, procedure) values) :
        ([∗list] route ∈ routes, A.doesRoute (GF := GF) names route.handler) ⊢
          A.doesRoute names (f, procedure) := by
      obtain ⟨route, mem, handler, -⟩ := routing_found h
      rw [← handler]
      exact BigSepL.bigSepL_mem (Φ := fun route : Route (RouteFunc × RouteProcedure A.Action A.Result) =>
        A.doesRoute (GF := GF) names route.handler) mem
    have answered (i : ReqId) (request : Request) (response : Response) :
        A.remaining (GF := GF) names i (.respond response) ⊢
          (UploadContract.ofApp A names).mayGive i request response true :=
      ofApp_mayGive A names i request response
    obtain ⟨method, pattern, f | f⟩ := route
    · rw [show handlesRouteOf (fun _ => iprop(True)) (UploadContract.ofApp A names) (uint.nat maxBody)
          (routes.map (Route.map (·.1))) (.whole f) = handlesWhole (fun _ => iprop(True))
          (UploadContract.ofApp A names) (uint.nat maxBody) (routes.map (Route.map (·.1))) f from rfl]
      unfold handlesWhole
      iintro !> %w %p %i %r %s %values %q %taken %lost %Φ !> ⟨⟨%h, %short⟩, Hr, Hw, -, Hs, Hpre, -⟩ HΦ
      obtain ⟨procedure, h⟩ := found h
      have model : A.procedure r = procedure r values := by
        rw [follows, h]; simp only [RouteFunc.inModel, takesUpTo, ite_eq_left short]
      rw [show (UploadContract.ofApp (GF := GF) A names).pre i r = A.remaining names i (A.procedure r)
        from rfl, model]
      ihave #Hdoes : A.does names f procedure $$ []
      · rw [show A.does names f procedure = A.doesRoute names (.whole f, procedure) from rfl]
        iapply does h $$ Hroutes
      unfold App.does
      icases (ownStreamWriter_false taken w _).1 $$ Hw with ⟨Hw, Htaken⟩
      wp_apply Hdoes $$ [$Hr $Hw $Hs $Hpre] as %response ⟨Hw, %valid, Hleft⟩
      iapply HΦ
      isplitl
      · ileft
        iexists response, false
        isplitl [Hw Htaken]
        · iapply (ownStreamWriter_false taken w _).2
          iframe
        isplitr
        · ipureintro; exact valid
        · iapply answered i r response $$ Hleft
      · itrivial
    · rw [show handlesRouteOf (fun _ => iprop(True)) (UploadContract.ofApp A names) (uint.nat maxBody)
          (routes.map (Route.map (·.1))) (.upload f) = handlesUpload (fun _ => iprop(True))
          (UploadContract.ofApp A names) (routes.map (Route.map (·.1))) f from rfl]
      unfold handlesUpload
      iintro !> %w %p %body %i %r %s %values %q %reading %taken %lost %Φ !>
        ⟨%h, Hr, %noBody, Hw, Hs, Hreading, #Hread, -⟩ HΦ
      obtain ⟨procedure, h⟩ := found h
      have model (whole : Request) (begins : r.Begins whole) :
          A.procedure whole = procedure whole values := by
        rw [follows, same r whole begins, h]; rfl
      ihave #Hdoes : A.doesUpload names f procedure $$ []
      · rw [show A.doesUpload names f procedure = A.doesRoute names (.upload f, procedure) from rfl]
        iapply does h $$ Hroutes
      unfold App.doesUpload
      wp_apply Hdoes $$ [$Hr $Hw $Hs $Hreading $Hread] as Hend
      · ipureintro; exact ⟨model, noBody⟩
      iapply HΦ
      isplitl
      · icases Hend with (⟨%got, %response, %flushed, Hw, %valid, Hleft⟩ |
          ⟨%got, %response, Hreading, Hw, %valid, %right⟩ | Hlost)
        · ileft
          iexists got, response, flushed
          iframe Hw
          isplitr
          · ipureintro; exact valid
          · iapply answered i _ response $$ Hleft
        · iright; ileft
          iexists got, response
          iframe Hreading Hw
          isplitr
          · ipureintro; exact valid
          · iapply A.answersEarly_mayGiveEarly names (fun whole begins => ?_) i
            rw [← right whole begins]
            refine model whole ⟨?_, ?_⟩
            · rw [← begins.1]
            · rw [noBody]; exact List.nil_prefix
        · iright; iright; iexact Hlost
      · itrivial

/-! ## From the functions of the routes -/

/-- The table of an `UploadMux` that has the routes of the model, in their order, with these functions. -/
def uploadTable {Procedure : Type} (functions : List RouteFunc) (routes : List (Route Procedure)) :
    List (Route RouteFunc) :=
  List.zipWith (fun f route => ⟨route.method, route.pattern, f⟩) functions routes

/-- If `P` holds, each of the functions does the procedure of its route in the model: the first function that of the
first route, and so on. A function that was added with `Handle` does it for bodies of at most `maxBody` bytes. -/
def App.EachServes (maxBody : Nat) (P : IProp GF) :
    List RouteFunc → List (Route (RouteProcedure A.Action A.Result)) → Prop
  | [], [] => True
  | .whole f :: functions, route :: routes =>
    (∃ procedure, route.handler = takesUpTo maxBody procedure ∧ (P ⊢ A.does names f procedure)) ∧
      App.EachServes maxBody P functions routes
  | .upload f :: functions, route :: routes =>
    (P ⊢ A.doesUpload names f route.handler) ∧ App.EachServes maxBody P functions routes
  | _, _ => False

/-- Each function with the procedure that it does, as `App.uploadMux_isUploadHandler` needs them. -/
theorem App.EachServes.handlers {maxBody : Nat} {P : IProp GF} [Persistent P] :
    ∀ {functions : List RouteFunc} {routes : List (Route (RouteProcedure A.Action A.Result))},
      A.EachServes names maxBody P functions routes →
      ∃ handlers : List (Route (RouteFunc × RouteProcedure A.Action A.Result)),
        handlers.map (Route.map (RouteFunc.inModel A maxBody)) = routes ∧
        handlers.map (Route.map (·.1)) = uploadTable functions routes ∧
        (P ⊢ [∗list] route ∈ handlers, A.doesRoute names route.handler)
  | [], [], _ => ⟨[], rfl, rfl, by iintro -; iapply BigSepL.bigSepL_nil.2; iempintro⟩
  | .whole f :: functions, ⟨method, pattern, _⟩ :: routes, ⟨⟨procedure, same, first⟩, rest⟩ => by
    obtain ⟨handlers, model, table, each⟩ := App.EachServes.handlers rest
    dsimp only at same
    subst same
    refine ⟨⟨method, pattern, (.whole f, procedure)⟩ :: handlers, ?_, ?_, ?_⟩
    · rw [List.map_cons, model]; rfl
    · rw [List.map_cons, table]; rfl
    · iintro #HP
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · rw [show A.doesRoute names (RouteFunc.whole f, procedure) = A.does names f procedure from rfl]
        iapply first $$ HP
      · iapply each $$ HP
  | .upload f :: functions, ⟨method, pattern, procedure⟩ :: routes, ⟨first, rest⟩ => by
    obtain ⟨handlers, model, table, each⟩ := App.EachServes.handlers rest
    refine ⟨⟨method, pattern, (.upload f, procedure)⟩ :: handlers, ?_, ?_, ?_⟩
    · rw [List.map_cons, model]; rfl
    · rw [List.map_cons, table]; rfl
    · iintro #HP
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · rw [show A.doesRoute names (RouteFunc.upload f, procedure) = A.doesUpload names f procedure
          from rfl]
        iapply first $$ HP
      · iapply each $$ HP

/-- An `UploadMux` with a function for each route of the model follows the model. -/
theorem App.servesUploads_of_routes (m : Loc) (maxBody : w64) (functions : List RouteFunc)
    (routes : List (Route (RouteProcedure A.Action A.Result)))
    (model : A.procedure = routedProcedure routes) (P : IProp GF) [Persistent P]
    (serves : A.EachServes names (uint.nat maxBody) P functions routes) :
    ⊢ ownUploadMux m maxBody (uploadTable functions routes) -∗ P ={⊤}=∗ A.servesUploads names m := by
  obtain ⟨handlers, sameModel, sameTable, each⟩ := serves.handlers
  iintro Hmux #HP
  imod ownUploadMux_isUploadMux $$ Hmux with #Hmux
  imodintro
  rw [← sameTable]
  iapply A.uploadMux_isUploadHandler names m maxBody handlers (by rw [model, sameModel]) $$ Hmux
  iapply each $$ HP

/-- `m.Handle(method, text, f)` adds the next route of a table. -/
theorem wp_UploadMux_Handle_next (m : Loc) (maxBody : w64) (table : List (Route RouteFunc)) (n : Nat)
    (ok : Unambiguous table ∧ MethodsAreTokens table) (method text : GoString) (f : GoFunc)
    (pattern : Pattern) (next : table[n]? = some ⟨method, pattern, .whole f⟩)
    (parses : Pattern.parse text = some pattern) :
    {{ (ownUploadMux m maxBody (table.take n) : IProp GF) }}
      (Expr.App (Expr.App (Expr.App
        (Val (m @!! go.GoType.PointerType UploadMux.ty @!! go!"Handle")) (Val #method)) (Val #text)) (Val #f))
    {{ RET #(); ownUploadMux m maxBody (table.take (n + 1)) }} := by
  have taken : table.take (n + 1) = table.take n ++ [⟨method, pattern, .whole f⟩] := by
    rw [List.take_add_one, next]; rfl
  rw [taken]
  refine wp_UploadMux_Handle m maxBody (table.take n) method text f pattern parses ?_ ?_
  · rw [← taken]; exact ok.1.sublist (List.take_sublist _ _)
  · intro route mem
    obtain rfl := List.mem_singleton.1 mem
    exact ok.2 _ (List.mem_of_getElem? next)

/-- `m.HandleUpload(method, text, f)` adds the next route of a table. -/
theorem wp_UploadMux_HandleUpload_next (m : Loc) (maxBody : w64) (table : List (Route RouteFunc))
    (n : Nat) (ok : Unambiguous table ∧ MethodsAreTokens table) (method text : GoString) (f : GoFunc)
    (pattern : Pattern) (next : table[n]? = some ⟨method, pattern, .upload f⟩)
    (parses : Pattern.parse text = some pattern) :
    {{ (ownUploadMux m maxBody (table.take n) : IProp GF) }}
      (Expr.App (Expr.App (Expr.App
        (Val (m @!! go.GoType.PointerType UploadMux.ty @!! go!"HandleUpload")) (Val #method)) (Val #text))
        (Val #f))
    {{ RET #(); ownUploadMux m maxBody (table.take (n + 1)) }} := by
  have taken : table.take (n + 1) = table.take n ++ [⟨method, pattern, .upload f⟩] := by
    rw [List.take_add_one, next]; rfl
  rw [taken]
  refine wp_UploadMux_HandleUpload m maxBody (table.take n) method text f pattern parses ?_ ?_
  · rw [← taken]; exact ok.1.sublist (List.take_sublist _ _)
  · intro route mem
    obtain rfl := List.mem_singleton.1 mem
    exact ok.2 _ (List.mem_of_getElem? next)

end rule

section meta_part
open Lean Elab Meta Tactic

/-- The arguments of the first call `m.Handle(method, text, f)` or `m.HandleUpload(method, text, f)` of an
`UploadMux` in an expression. -/
meta partial def findUploadHandleCall? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
  call? e <|>
    if e.isAppOf ``Expr.Val then none
    else if let .const name _ := e.getAppFn then
      if name.getPrefix == ``Perennial.Expr then e.getAppArgs.findSome? findUploadHandleCall? else none
    else none
where
  call? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) := do
    let app (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
      if e.isAppOf ``Expr.App then some (e.appFn!.appArg!, e.appArg!) else none
    let value (e : Lean.Expr) : Option Lean.Expr :=
      if e.isAppOf ``Expr.Val && e.appArg!.isApp then some e.appArg!.appArg! else none
    let (call, f) ← app e
    let (call, text) ← app call
    let (call, method) ← app call
    let called ← value call
    guard (called.find? (·.isConstOf ``github_com.iasakura.wandler.UploadMux.ty)).isSome
    return (← value method, ← value text, ← value f)

/-- `wp_add_upload_routes m maxBody functions routes` is `wp_add_routes` for a new `UploadMux` at `m`, with
`Hmux : ownUploadMux m maxBody []`: it runs the calls of `m.Handle` and `m.HandleUpload` that are next. They have to
add `functions`, in this order, with the methods and the patterns of `routes`. It leaves
`Hmux : ownUploadMux m maxBody (uploadTable functions routes)`. -/
elab "wp_add_upload_routes " m:term:max maxBody:term:max functions:term:max routes:term:max : tactic =>
    withMainContext do
  let Hmux := mkIdent `Hmux
  let ok := mkIdent `routesOk
  let table ← `(term| uploadTable $functions $routes)
  evalTactic (← `(tactic|
    have $ok : Unambiguous ($table) ∧ MethodsAreTokens ($table) := of_decide_eq_true rfl))
  evalTactic (← `(tactic|
    (irevert $Hmux:ident; rw [show ([] : List (Route RouteFunc)) = ($table).take 0 from rfl]
     iintro $Hmux:ident)))
  let mut n : Nat := 0
  repeat
    let call? ← withMainContext do
      let some wp ← parseGooseWp? (← instantiateMVars (← getMainTarget)).consumeMData.appArg! | return none
      let some (method, text, f) := findUploadHandleCall? wp.e | return none
      return some (← Term.exprToSyntax method, ← Term.exprToSyntax text, ← Term.exprToSyntax f)
    let some (method, text, f) := call? | break
    let whole ← `(term|
      wp_UploadMux_Handle_next $m $maxBody ($table) $(quote n) $ok $method $text $f _ rfl rfl)
    let upload ← `(term|
      wp_UploadMux_HandleUpload_next $m $maxBody ($table) $(quote n) $ok $method $text $f _ rfl rfl)
    evalTactic (← `(tactic| first
      | wp_apply $whole:term $$ $Hmux:ident as $Hmux:ident
      | wp_apply $upload:term $$ $Hmux:ident as $Hmux:ident))
    n := n + 1
  evalTactic (← `(tactic|
    (irevert $Hmux:ident; rw [show ($table).take $(quote n) = $table from rfl]; iintro $Hmux:ident)))

end meta_part

/-! ## The server -/

section server
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

open github_com.iasakura.wandler

/-- `ServeUploads(l, m, config)`, with an `UploadMux` that follows the model. -/
theorem App.wp_ServeUploads (l : w64) (m : Loc) (config : Config) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        uploadInv (limitsOf config) (UploadContract.ofApp A names) ∗ isLog config.Log' ∗
        A.servesUploads names m }}
      (Expr.App (Expr.App (Expr.App (Val (@! ServeUploads)) (Val #l))
        (Val #(interface.ok (interface.mk (go.PointerType UploadMux.ty) #m)))) (Val #config))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, #Hhttp, #Hlog, #Hserves⟩ HΦ
  unfold App.servesUploads
  wp_apply github_com.iasakura.wandler.wp_ServeUploads (fun _ => iprop(True)) (UploadContract.ofApp A names) l
    (interface.mk (go.PointerType UploadMux.ty) #m) config $$ []
  · iframe #
  iapply HΦ; itrivial

/-- `ServeAllUploads(l, m, config)`, with an `UploadMux` that follows the model. What `m` does is the same as for
`ServeUploads`. -/
theorem App.wp_ServeAllUploads (l : w64) (m : Loc) (config : Config) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        uploadInvAll (limitsOf config) (UploadAllContract.ofApp A names) ∗ isLog config.Log' ∗
        A.servesUploads names m }}
      (Expr.App (Expr.App (Expr.App (Val (@! ServeAllUploads)) (Val #l))
        (Val #(interface.ok (interface.mk (go.PointerType UploadMux.ty) #m)))) (Val #config))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, #Hhttp, #Hlog, #Hserves⟩ HΦ
  unfold App.servesUploads UploadContract.ofApp
  wp_apply github_com.iasakura.wandler.wp_ServeAllUploads (fun _ => iprop(True))
    (UploadAllContract.ofApp A names) l (interface.mk (go.PointerType UploadMux.ty) #m) config $$ []
  · iframe #
  iapply HΦ; itrivial

end server

end Wandler
