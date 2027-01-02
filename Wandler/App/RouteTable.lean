/-
A server whose handler is a `Mux`, with a function for each route of the model.

The function `New` of such a program makes the `Mux`, adds the routes, and returns it. For its proof:

* each function of a route does what the model says of its route (`App.does`, `Wandler/App/Mux.lean`), if `P`
  holds of the program. `P` is what the functions share, such as the database;
* `wp_add_routes` runs the calls of `Handle`;
* `App.serves_of_routes` puts them together: the `Mux` is a handler for the model (`App.serves`).
-/
module

public import Wandler.App.Mux
public import Perennial.Golang.Theory.Auto
public meta import Perennial.Golang.Theory.Auto

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- The table of a `Mux` that has the routes of the model, in their order, with these functions. -/
def routeTable [GooseExts] {Procedure : Type} (functions : List GoFunc) (routes : List (Route Procedure)) :
    List (Route GoFunc) :=
  List.zipWith (fun f route => ⟨route.method, route.pattern, f⟩) functions routes

section rule
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

open github_com.iasakura.wandler (Mux.ty isMux ownMux ownMux_isMux wp_Mux_Handle)

/-- The `Mux` at `m` is a handler that follows the model `A`. -/
def App.serves (m : Loc) : IProp GF :=
  isHandler (Contract.ofApp (GF := GF) A names).pre (Contract.ofApp (GF := GF) A names).post
    (interface.mk (go.PointerType Mux.ty) #m)

instance App.serves_persistent (m : Loc) : Persistent (A.serves (GF := GF) names m) := by
  unfold App.serves isHandler; infer_instance

/-- If `P` holds, each of the functions does the procedure of its route: the first function that of the first
route, and so on. -/
def App.EachDoes (P : IProp GF) :
    List GoFunc → List (Route (RouteProcedure A.Action A.Result)) → Prop
  | [], [] => True
  | f :: functions, route :: routes =>
    (P ⊢ A.does names f route.handler) ∧ App.EachDoes P functions routes
  | _, _ => False

/-- `each_does [h1, …, hn]` proves `A.EachDoes names P [f1, …, fn] [route1, …, routen]` from
`hi : P ⊢ A.does names fi routei.handler`. -/
syntax "each_does " "[" term,* "]" : term

macro_rules
  | `(each_does []) => `(True.intro)
  | `(each_does [$h]) => `(And.intro $h True.intro)
  | `(each_does [$h, $hs,*]) => `(And.intro $h (each_does [$hs,*]))

/-- A `Mux` with a function for each route of the model follows the model. -/
theorem App.serves_of_routes (m : Loc) (functions : List GoFunc)
    (routes : List (Route (RouteProcedure A.Action A.Result)))
    (model : A.procedure = routedProcedure routes) (P : IProp GF) [Persistent P]
    (does : A.EachDoes names P functions routes) :
    ⊢ ownMux m (routeTable functions routes) -∗ P ={⊤}=∗ A.serves names m := by
  have tables : ∀ (functions : List GoFunc) (routes : List (Route (RouteProcedure A.Action A.Result))),
      A.EachDoes names P functions routes →
      (List.zipWith (fun f route => route.map (f, ·)) functions routes).map (Route.map (·.2)) = routes ∧
      (List.zipWith (fun f route => route.map (f, ·)) functions routes).map (Route.map (·.1)) =
        routeTable functions routes ∧
      (P ⊢ [∗list] route ∈ List.zipWith (fun f route => route.map (f, ·)) functions routes,
        A.does names route.handler.1 route.handler.2) := by
    intro functions
    induction functions with
    | nil =>
      intro routes does
      cases routes with
      | nil =>
        refine ⟨rfl, rfl, ?_⟩
        rw [List.zipWith_nil_left]
        iintro -
        iapply BigSepL.bigSepL_nil.2
        iempintro
      | cons _ _ => exact does.elim
    | cons f functions ih =>
      intro routes does
      cases routes with
      | nil => exact does.elim
      | cons route routes =>
        obtain ⟨first, does⟩ := does
        obtain ⟨model, table, rest⟩ := ih routes does
        refine ⟨?_, ?_, ?_⟩
        · rw [List.zipWith_cons_cons, List.map_cons, model]; rfl
        · rw [List.zipWith_cons_cons, List.map_cons, table]; rfl
        · rw [List.zipWith_cons_cons]
          iintro #HP
          iapply BigSepL.bigSepL_cons.2
          isplitl []
          · dsimp only [Route.map]; iapply first $$ HP
          · iapply rest $$ HP
  obtain ⟨sameModel, sameTable, each⟩ := tables functions routes does
  iintro Hmux #HP
  imod ownMux_isMux $$ Hmux with #Hmux
  imodintro
  unfold App.serves
  rw [← sameTable]
  iapply A.mux_isHandler names m _ (by rw [model, sameModel]) $$ Hmux
  iapply each $$ HP

/-- `m.Handle(method, text, f)` adds the next route of a table. -/
theorem wp_Mux_Handle_next (m : Loc) (table : List (Route GoFunc)) (n : Nat)
    (ok : Unambiguous table ∧ MethodsAreTokens table) (method text : GoString) (f : GoFunc)
    (pattern : Pattern) (next : table[n]? = some ⟨method, pattern, f⟩)
    (parses : Pattern.parse text = some pattern) :
    {{ (ownMux m (table.take n) : IProp GF) }}
      (Expr.App (Expr.App (Expr.App
        (Val (m @!! go.GoType.PointerType Mux.ty @!! go!"Handle")) (Val #method)) (Val #text)) (Val #f))
    {{ RET #(); ownMux m (table.take (n + 1)) }} := by
  have taken : table.take (n + 1) = table.take n ++ [⟨method, pattern, f⟩] := by
    rw [List.take_add_one, next]; rfl
  rw [taken]
  refine wp_Mux_Handle m (table.take n) text ⟨method, pattern, f⟩ parses ?_ ?_
  · rw [← taken]; exact ok.1.sublist (List.take_sublist _ _)
  · intro route mem
    obtain rfl := List.mem_singleton.1 mem
    exact ok.2 _ (List.mem_of_getElem? next)

end rule

section meta_part
open Lean Elab Meta Tactic

/-- The arguments of the call `m.Handle(method, text, f)`, if `e` is one. -/
meta def handleCall? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let app (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
    if e.isAppOf ``Expr.App then some (e.appFn!.appArg!, e.appArg!) else none
  let value (e : Lean.Expr) : Option Lean.Expr :=
    if e.isAppOf ``Expr.Val && e.appArg!.isApp then some e.appArg!.appArg! else none
  let (call, f) ← app e
  let (call, text) ← app call
  let (call, method) ← app call
  let called ← value call
  guard (called.find? (·.isConstOf ``github_com.iasakura.wandler.Mux.ty)).isSome
  return (← value method, ← value text, ← value f)

/-- The first call `m.Handle(method, text, f)` in an expression, with its arguments. -/
meta partial def findHandleCall? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
  handleCall? e <|>
    if e.isAppOf ``Expr.Val then none
    else if let .const name _ := e.getAppFn then
      if name.getPrefix == ``Perennial.Expr then e.getAppArgs.findSome? findHandleCall? else none
    else none

/-- `wp_add_routes m functions routes` runs the calls of `m.Handle(method, pattern, f)` that are next, for a new
`Mux` at `m` with `Hmux : ownMux m []`. They have to add `functions`, in this order, with the methods and the
patterns of `routes`. It leaves `Hmux : ownMux m (routeTable functions routes)`. -/
elab "wp_add_routes " m:term:max functions:term:max routes:term:max : tactic => withMainContext do
  let Hmux := mkIdent `Hmux
  let ok := mkIdent `routesOk
  let table ← `(term| routeTable $functions $routes)
  evalTactic (← `(tactic|
    have $ok : Unambiguous ($table) ∧ MethodsAreTokens ($table) := of_decide_eq_true rfl))
  evalTactic (← `(tactic|
    (irevert $Hmux:ident; rw [show ([] : List (Route GoFunc)) = ($table).take 0 from rfl]; iintro $Hmux:ident)))
  let mut n : Nat := 0
  repeat
    let call? ← withMainContext do
      let some wp ← parseGooseWp? (← instantiateMVars (← getMainTarget)).consumeMData.appArg! | return none
      let some (method, text, f) := findHandleCall? wp.e | return none
      return some (← Term.exprToSyntax method, ← Term.exprToSyntax text, ← Term.exprToSyntax f)
    let some (method, text, f) := call? | break
    let spec ← `(term| wp_Mux_Handle_next $m ($table) $(quote n) $ok $method $text $f _ rfl rfl)
    evalTactic (← `(tactic| wp_apply $spec:term $$ $Hmux:ident as $Hmux:ident))
    n := n + 1
  evalTactic (← `(tactic|
    (irevert $Hmux:ident; rw [show ($table).take $(quote n) = $table from rfl]; iintro $Hmux:ident)))

/-- `wp_route` begins the proof of `A.does names f procedure` for a Go method `f`, with the writer `w`, the request
`r`, whose value is `request`, and the values `vs` of the named segments of the path: `Hr`, `Hw`, `Hvalues`, and
`Hleft`, what is left to do. -/
macro "wp_route" : tactic => do
  let ids := #[`w, `r, `requestId, `request, `vs, `values, `Φ].map mkIdent
  let hyps := #[`Hr, `Hw, `Hvalues, `Hleft, `HΦ].map mkIdent
  `(tactic| (
    unfold App.does
    iintro !> %$(ids[0]!) %$(ids[1]!) %$(ids[2]!) %$(ids[3]!) %$(ids[4]!) %$(ids[5]!) %$(ids[6]!) !>
      ⟨$(hyps[0]!):ident, $(hyps[1]!):ident, $(hyps[2]!):ident, $(hyps[3]!):ident⟩ $(hyps[4]!):ident
    wp_method_call
    wp_call
    wp_auto
    try dsimp only))

end meta_part

end Wandler
