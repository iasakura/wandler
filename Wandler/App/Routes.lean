/-
A model with a procedure for each route, and the rule to prove a server that uses a `Mux` against it.

In the model, `routedProcedure routes` sends a request to the procedure of its route, by the same function
`routing` that says what the `Mux` does. So each route is proved on its own: its Go function has to do
its procedure (`App.does`), and neither says anything of the other routes. `App.mux_isHandler` puts them
together.
-/
module

public import Wandler.App.Contract
public import Wandler.Proof.Mux

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- What a route does with a request and the values for the names in its pattern. -/
abbrev RouteProcedure (Action Result : Type) : Type :=
  (request : Request) → (values : List Param) → Procedure Action Result

/-- Do what the route of the request says. A request without a route is answered without an action. -/
def routedProcedure {Action Result : Type} (routes : List (Route (RouteProcedure Action Result)))
    (request : Request) : Procedure Action Result :=
  match routing routes request with
  | .found procedure values => procedure request values
  | .refused response => .respond response

/-- The order of the routes does not matter. -/
theorem routedProcedure_perm {Action Result : Type}
    {routes routes' : List (Route (RouteProcedure Action Result))} (perm : routes.Perm routes')
    (unambiguous : Unambiguous routes) : routedProcedure routes = routedProcedure routes' := by
  funext request
  rw [routedProcedure, routedProcedure, routing_perm perm unambiguous]

/-- What every route allows, the model allows. -/
theorem routedProcedure_allActions {Action Result : Type} {allowed : Request → Action → Prop}
    {routes : List (Route (RouteProcedure Action Result))}
    (each : ∀ route ∈ routes, ∀ request values,
      (route.handler request values).AllActions (allowed request)) (request : Request) :
    (routedProcedure routes request).AllActions (allowed request) := by
  rw [routedProcedure]
  split
  · next h =>
    obtain ⟨route, mem, rfl⟩ := routing_found h
    exact each route mem request _
  · exact trivial

section rule
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

open github_com.iasakura.wandler (Mux.ty isMux handlesRoute isMux_isHandler)

/-- The function `f(w, r, values)` does `procedure`: it takes the actions of the procedure and gives its
response. -/
def App.does (f : GoFunc) (procedure : RouteProcedure A.Action A.Result) : IProp GF :=
  iprop(□ ∀ (w p : Loc) (requestId : ReqId) (request : Request) (s : GoSlice) (values : List Param),
    {{ ownRequest p request ∗ ownWriter w .initial ∗ s ↦* values.map Param.toGo ∗
        A.remaining names requestId (procedure request values) }}
      (Expr.App (Expr.App (Expr.App (Val #f) (Val #w)) (Val #p)) (Val #s))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        A.remaining names requestId (.respond response) }})

instance App.does_persistent (f : GoFunc) (procedure : RouteProcedure A.Action A.Result) :
    Persistent (A.does (GF := GF) names f procedure) := by
  unfold App.does; infer_instance

/-- A `Mux` follows the model if the function of each route does the procedure of that route. -/
theorem App.mux_isHandler (m : Loc)
    (routes : List (Route (GoFunc × RouteProcedure A.Action A.Result)))
    (model : A.procedure = routedProcedure (routes.map (Route.map (·.2)))) :
    ⊢ isMux m (routes.map (Route.map (·.1))) -∗
      ([∗list] route ∈ routes, A.does names route.handler.1 route.handler.2) -∗
      isHandler (Contract.ofApp (GF := GF) A names) (interface.mk (go.PointerType Mux.ty) #m) := by
  have follows (request : Request) : A.procedure request =
      match routing routes request with
      | .found handler values => handler.2 request values
      | .refused response => .respond response := by
    rw [model, routedProcedure, routing_map]
    cases routing routes request <;> rfl
  iintro #Hmux #Hroutes
  iapply isMux_isHandler (Contract.ofApp A names) m _ ?_ $$ Hmux
  · intro requestId request response h
    rw [routing_map] at h
    have h : routing routes request = .refused response := by
      cases hr : routing routes request with
      | found _ _ => rw [hr] at h; cases h
      | refused _ => rw [hr] at h; cases h; rfl
    have hprocedure : A.procedure request = .respond response := by rw [follows, h]
    iintro Hpre
    imodintro
    rw [show (Contract.ofApp (GF := GF) A names).pre requestId request =
      A.remaining names requestId (A.procedure request) from rfl, hprocedure,
      show (Contract.ofApp (GF := GF) A names).post requestId request response =
      A.remaining names requestId (.respond response) from rfl]
    iexact Hpre
  · iintro !> %route -
    unfold handlesRoute
    iintro !> %w %p %requestId %request %s %values %Φ !> ⟨%Hrouting, Hr, Hw, Hs, Hpre⟩ HΦ
    rw [routing_map] at Hrouting
    obtain ⟨handler, hfound, hhandler⟩ : ∃ handler, routing routes request = .found handler values ∧
        handler.1 = route.handler := by
      cases hr : routing routes request with
      | found handler _ =>
        rw [hr] at Hrouting
        simp only [Routing.map, Routing.found.injEq] at Hrouting
        obtain ⟨h, rfl⟩ := Hrouting
        exact ⟨handler, rfl, h⟩
      | refused _ => rw [hr] at Hrouting; cases Hrouting
    have hprocedure : A.procedure request = handler.2 request values := by rw [follows, hfound]
    obtain ⟨found, hmem, rfl⟩ := routing_found hfound
    rw [show (Contract.ofApp (GF := GF) A names).pre requestId request =
      A.remaining names requestId (A.procedure request) from rfl, hprocedure, ← hhandler,
      show (Contract.ofApp (GF := GF) A names).post requestId request = fun response =>
      A.remaining names requestId (.respond response) from rfl]
    ihave #Hroute : A.does names found.handler.1 found.handler.2 $$ []
    · iapply BigSepL.bigSepL_mem (Φ := fun route : Route (GoFunc × RouteProcedure A.Action A.Result) =>
        A.does (GF := GF) names route.handler.1 route.handler.2) hmem $$ Hroutes
    unfold App.does
    wp_apply Hroute $$ [$Hr $Hw $Hs $Hpre] as %response Hanswer
    iapply HΦ $$ Hanswer

end rule

end Wandler
