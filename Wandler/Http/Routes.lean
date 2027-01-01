/-
Which function answers a request: what a `Mux` of `mux.go` does.

A `Mux` has routes. A route is a method, a pattern for the path, and a handler. `routing routes request`
is the handler that gets the request, with the segments of the path that stand for the names in the
pattern, or the response of the `Mux` itself.

Two patterns may match the same path. Then the more specific one gets the request: the one that matches
fewer paths. `Unambiguous` says that this always decides. `Mux.Handle` ensures it, and then the order of
the routes does not matter (`routing_perm` in `Wandler/Http/RoutesFacts.lean`).

`Wandler/Http/RoutesTests.lean` has examples.
-/
module

public import Wandler.Http.Url

@[expose] public section

namespace Wandler

namespace Byte

abbrev openingBrace : Byte := 123
abbrev closingBrace : Byte := 125

end Byte

/-! ## Patterns -/

inductive PatternSegment where
  /-- Stands for itself. -/
  | constant (text : Bytes)
  /-- `{name}` stands for any segment that is not empty. -/
  | named (name : Bytes)
deriving DecidableEq

abbrev Pattern := List PatternSegment

def PatternSegment.matches : PatternSegment → Bytes → Bool
  | .constant text, segment => segment = text
  | .named _, segment => segment ≠ []

/-- The path with these segments, which are decoded, matches the pattern. -/
def Pattern.matches : Pattern → List Bytes → Bool
  | [], [] => true
  | part :: pattern, segment :: segments => part.matches segment && Pattern.matches pattern segments
  | _, _ => false

/-- The segments that stand for the names of the pattern, with these names. -/
def Pattern.values : Pattern → List Bytes → List Param
  | .named name :: pattern, segment :: segments => ⟨name, segment⟩ :: Pattern.values pattern segments
  | .constant _ :: pattern, _ :: segments => Pattern.values pattern segments
  | _, _ => []

def PatternSegment.parse (text : Bytes) : Option PatternSegment :=
  let isPlain (text : Bytes) : Prop := Byte.openingBrace ∉ text ∧ Byte.closingBrace ∉ text
  let name := (text.drop 1).dropLast
  if isPlain text then some (.constant text)
  else if text = [Byte.openingBrace] ++ name ++ [Byte.closingBrace] ∧ name ≠ [] ∧ isPlain name then
    some (.named name)
  else none

/-- The pattern that a text such as `/docs/{doc}/users` writes. -/
def Pattern.parse : (text : Bytes) → Option Pattern
  | first :: rest =>
    if first = Byte.slash then (Bytes.splitAt Byte.slash rest).mapM PatternSegment.parse else none
  | [] => none

/-- `p` is at least as specific as `q`: every path that matches `p` matches `q`. -/
def Pattern.Within (p q : Pattern) : Prop :=
  ∀ segments : List Bytes, p.matches segments → q.matches segments

/-- Some path matches both. -/
def Pattern.Overlaps (p q : Pattern) : Prop :=
  ∃ segments : List Bytes, p.matches segments ∧ q.matches segments

/-- Some path matches both, and neither is more specific than the other. -/
def Pattern.Conflicts (p q : Pattern) : Prop :=
  p.Overlaps q ∧ (p.Within q ↔ q.Within p)

/-! These are statements about all paths, but one look at the patterns decides them. -/

def PatternSegment.within : PatternSegment → PatternSegment → Bool
  | .constant text, .constant text' => text = text'
  | .constant text, .named _ => text ≠ []
  | .named _, .constant _ => false
  | .named _, .named _ => true

def Pattern.within : Pattern → Pattern → Bool
  | [], [] => true
  | a :: p, b :: q => a.within b && Pattern.within p q
  | _, _ => false

def PatternSegment.overlaps : PatternSegment → PatternSegment → Bool
  | .constant text, .constant text' => text = text'
  | .constant text, .named _ => text ≠ []
  | .named _, .constant text => text ≠ []
  | .named _, .named _ => true

def Pattern.overlaps : Pattern → Pattern → Bool
  | [], [] => true
  | a :: p, b :: q => a.overlaps b && Pattern.overlaps p q
  | _, _ => false

theorem PatternSegment.matches_within {a b : PatternSegment} (h : a.within b) {segment : Bytes}
    (hmatch : a.matches segment) : b.matches segment := by
  cases a <;> cases b <;>
    simp_all [PatternSegment.within, PatternSegment.matches]

theorem PatternSegment.exists_matches (a : PatternSegment) :
    ∃ segment : Bytes, a.matches segment := by
  cases a with
  | constant text => exact ⟨text, by simp [PatternSegment.matches]⟩
  | named _ => exact ⟨[0], by simp [PatternSegment.matches]⟩

theorem PatternSegment.exists_not_within {a b : PatternSegment} (h : a.within b = false) :
    ∃ segment : Bytes, a.matches segment ∧ b.matches segment = false := by
  cases a with
  | constant text =>
    exact ⟨text, by cases b <;> simp_all [PatternSegment.within, PatternSegment.matches]⟩
  | named _ =>
    cases b with
    | named _ => cases h
    | constant text =>
      by_cases h : text = [0]
      · exact ⟨[1], by subst h; simp [PatternSegment.matches]⟩
      · exact ⟨[0], by simpa [PatternSegment.matches] using fun h' => h h'.symm⟩

theorem PatternSegment.overlaps_iff {a b : PatternSegment} :
    a.overlaps b ↔ ∃ segment : Bytes, a.matches segment ∧ b.matches segment := by
  cases a <;> cases b <;> simp [PatternSegment.overlaps, PatternSegment.matches]
  exact ⟨[0], by simp⟩

theorem Pattern.exists_matches (p : Pattern) : ∃ segments : List Bytes, p.matches segments := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons a p ih =>
    obtain ⟨segment, h⟩ := a.exists_matches
    obtain ⟨segments, h'⟩ := ih
    exact ⟨segment :: segments, by simp [Pattern.matches, h, h']⟩

theorem Pattern.within_iff {p q : Pattern} : p.within q ↔ p.Within q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [Pattern.within, Pattern.Within]
    | cons b q =>
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      have := h [] rfl
      cases this
  | cons a p ih =>
    cases q with
    | nil =>
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      obtain ⟨segments, hs⟩ := Pattern.exists_matches (a :: p)
      have := h segments hs
      cases segments <;> simp_all [Pattern.matches]
    | cons b q =>
      constructor
      · intro h segments hs
        simp only [Pattern.within, Bool.and_eq_true] at h
        cases segments with
        | nil => cases hs
        | cons segment segments =>
          simp only [Pattern.matches, Bool.and_eq_true] at hs ⊢
          exact ⟨PatternSegment.matches_within h.1 hs.1, ih.1 h.2 _ hs.2⟩
      · intro h
        simp only [Pattern.within, Bool.and_eq_true]
        constructor
        · cases hab : a.within b with
          | true => rfl
          | false =>
            obtain ⟨segment, h1, h2⟩ := PatternSegment.exists_not_within hab
            obtain ⟨segments, h3⟩ := Pattern.exists_matches p
            have := h (segment :: segments) (by simp [Pattern.matches, h1, h3])
            simp [Pattern.matches, h2] at this
        · refine ih.2 fun segments hs => ?_
          obtain ⟨segment, h1⟩ := a.exists_matches
          have := h (segment :: segments) (by simp [Pattern.matches, h1, hs])
          simp only [Pattern.matches, Bool.and_eq_true] at this
          exact this.2

theorem Pattern.overlaps_iff {p q : Pattern} : p.overlaps q ↔ p.Overlaps q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact ⟨fun _ => ⟨[], rfl, rfl⟩, fun _ => rfl⟩
    | cons b q =>
      refine ⟨fun h => (by cases h), fun ⟨segments, h1, h2⟩ => ?_⟩
      cases segments <;> simp_all [Pattern.matches]
  | cons a p ih =>
    cases q with
    | nil =>
      refine ⟨fun h => (by cases h), fun ⟨segments, h1, h2⟩ => ?_⟩
      cases segments <;> simp_all [Pattern.matches]
    | cons b q =>
      simp only [Pattern.overlaps, Bool.and_eq_true, PatternSegment.overlaps_iff, ih]
      constructor
      · rintro ⟨⟨segment, h1, h2⟩, ⟨segments, h3, h4⟩⟩
        exact ⟨segment :: segments, by simp [Pattern.matches, h1, h3], by simp [Pattern.matches, h2, h4]⟩
      · rintro ⟨segments, h1, h2⟩
        cases segments with
        | nil => cases h1
        | cons segment segments =>
          simp only [Pattern.matches, Bool.and_eq_true] at h1 h2
          exact ⟨⟨segment, h1.1, h2.1⟩, ⟨segments, h1.2, h2.2⟩⟩

instance (p q : Pattern) : Decidable (p.Within q) := decidable_of_iff _ Pattern.within_iff
instance (p q : Pattern) : Decidable (p.Overlaps q) := decidable_of_iff _ Pattern.overlaps_iff
instance (p q : Pattern) : Decidable (p.Conflicts q) := by unfold Pattern.Conflicts; infer_instance

/-! ## Routes -/

/-- A `Handler` is a Go function in the theorem about a `Mux`, and what the function should do in a
model. -/
structure Route (Handler : Type) where
  method : Bytes
  pattern : Pattern
  handler : Handler

def Route.matches {Handler : Type} (route : Route Handler) (method : Bytes) (segments : List Bytes) :
    Bool :=
  route.method = method && route.pattern.matches segments

/-- For any request that matches two routes, one of the two is more specific. -/
def Unambiguous {Handler : Type} (routes : List (Route Handler)) : Prop :=
  routes.Pairwise fun a b => ¬ (a.method = b.method ∧ a.pattern.Conflicts b.pattern)

instance {Handler : Type} (routes : List (Route Handler)) : Decidable (Unambiguous routes) := by
  unfold Unambiguous; infer_instance

/-- The most specific of the routes that match. -/
def chosenRoute {Handler : Type} (routes : List (Route Handler)) (method : Bytes)
    (segments : List Bytes) : Option (Route Handler) :=
  let matching := routes.filter (·.matches method segments)
  matching.find? fun route => ∀ other ∈ matching, route.pattern.Within other.pattern

/-- The methods of the routes that match but for the method, each once, in alphabetical order. -/
def allowedMethods {Handler : Type} (routes : List (Route Handler)) (segments : List Bytes) :
    List Bytes :=
  (((routes.filter (·.pattern.matches segments)).map (·.method)).eraseDups).mergeSort (· ≤ ·)

/-- The segment that stands for `name`, among the values of a route. -/
def segmentOf (values : List Param) (name : Bytes) : Bytes := (Param.values values name).headD []

inductive Routing (Handler : Type) where
  /-- `handler` is called, with `values` for the names in its pattern. -/
  | found (handler : Handler) (values : List Param)
  /-- The `Mux` answers itself. -/
  | refused (response : Response)

/-- What a `Mux` with these routes does with a request. -/
def routing {Handler : Type} (routes : List (Route Handler)) (request : Request) : Routing Handler :=
  match request.pathSegments with
  | none => .refused { status := 400, body := ascii "Bad Request\n" }
  | some segments =>
    match chosenRoute routes request.method segments, allowedMethods routes segments with
    | some route, _ => .found route.handler (route.pattern.values segments)
    | none, [] => .refused { status := 404, body := ascii "Not Found\n" }
    | none, methods => .refused {
        status := 405
        fields := [⟨ascii "allow", (ascii ", ").intercalate methods⟩]
        body := ascii "Method Not Allowed\n" }

end Wandler
