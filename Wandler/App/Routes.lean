/-
Models with a procedure for each route.

`routedProcedure routes` sends a request to the procedure of its route, by the same function `routing`
that says what a `Mux` does. `App.mux_isHandler` (`Wandler/App/Mux.lean`) is the rule to prove a server
against such a model, one route at a time.
-/
module

public import Wandler.App.Facts
public import Wandler.Http.RoutesFacts

@[expose] public section

namespace Wandler

/-- What a route does with a request and the values for the names in its pattern. -/
abbrev RouteProcedure (Action Result : Type) : Type :=
  (request : Request) → (values : List Param) → Procedure Action Result

variable {Action Result : Type}

/-- Do what the route of the request says. A request without a route is answered without an action. -/
def routedProcedure (routes : List (Route (RouteProcedure Action Result))) (request : Request) :
    Procedure Action Result :=
  match routing routes request with
  | .found procedure values => procedure request values
  | .refused response => .respond response

/-- The order of the routes does not matter. -/
theorem routedProcedure_perm {routes routes' : List (Route (RouteProcedure Action Result))}
    (perm : routes.Perm routes') (unambiguous : Unambiguous routes) :
    routedProcedure routes = routedProcedure routes' := by
  funext request
  rw [routedProcedure, routedProcedure, routing_perm perm unambiguous]

/-- To know something of what a request does, look at each route, and at the responses of the `Mux`. -/
theorem routedProcedure_cases (routes : List (Route (RouteProcedure Action Result)))
    (request : Request) :
    (∃ route ∈ routes, ∃ values, route.Gets request values ∧
      routedProcedure routes request = route.handler request values) ∨
    ∃ response, IsMuxResponse response ∧ routedProcedure routes request = .respond response := by
  unfold routedProcedure
  cases h : routing routes request with
  | found handler values =>
    obtain ⟨route, mem, rfl, gets⟩ := routing_found h
    exact .inl ⟨route, mem, values, gets, rfl⟩
  | refused response => exact .inr ⟨response, routing_refused h, rfl⟩

end Wandler
