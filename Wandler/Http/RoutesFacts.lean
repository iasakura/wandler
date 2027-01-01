/-
What `Unambiguous` routes give: some route is chosen if any matches, it is the most specific one, and
the order of the routes does not matter.
-/
module

public import Wandler.Http.History
public import Wandler.Http.Routes

@[expose] public section

namespace Wandler

variable {Handler : Type}

/-! ## Patterns -/

theorem Pattern.Within.refl (p : Pattern) : p.Within p := fun _ h => h

theorem Pattern.Within.trans {p q r : Pattern} (h : p.Within q) (h' : q.Within r) : p.Within r :=
  fun segments hs => h' segments (h segments hs)

theorem Pattern.Conflicts.symm {p q : Pattern} (h : p.Conflicts q) : q.Conflicts p :=
  ⟨let ⟨segments, h1, h2⟩ := h.1; ⟨segments, h2, h1⟩, h.2.symm⟩

theorem Route.matches_iff {route : Route Handler} {method : Bytes} {segments : List Bytes} :
    route.matches method segments ↔ route.method = method ∧ route.pattern.matches segments := by
  simp [Route.matches]

theorem Pattern.matches_length {p : Pattern} {segments : List Bytes} (h : p.length ≠ segments.length) :
    p.matches segments = false := by
  induction p generalizing segments with
  | nil => cases segments with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  | cons a p ih => cases segments with
    | nil => rfl
    | cons segment segments => rw [Pattern.matches, ih (fun h' => h (by simp [h'])), Bool.and_false]

theorem Pattern.within_length {p q : Pattern} (h : p.length ≠ q.length) : p.within q = false := by
  induction p generalizing q with
  | nil => cases q with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  | cons a p ih => cases q with
    | nil => rfl
    | cons b q => rw [Pattern.within, ih (fun h' => h (by simp [h'])), Bool.and_false]

theorem Pattern.overlaps_length {p q : Pattern} (h : p.length ≠ q.length) : p.overlaps q = false := by
  induction p generalizing q with
  | nil => cases q with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  | cons a p ih => cases q with
    | nil => rfl
    | cons b q => rw [Pattern.overlaps, ih (fun h' => h (by simp [h'])), Bool.and_false]

/-! ## Unambiguous routes -/

theorem unambiguous_perm {routes routes' : List (Route Handler)} (perm : routes.Perm routes') :
    Unambiguous routes ↔ Unambiguous routes' :=
  perm.pairwise_iff fun h h' => h ⟨h'.1.symm, h'.2.symm⟩

theorem unambiguous_snoc {routes : List (Route Handler)} {route : Route Handler} :
    Unambiguous (routes ++ [route]) ↔ Unambiguous routes ∧
      ∀ other ∈ routes, ¬ (other.method = route.method ∧ other.pattern.Conflicts route.pattern) := by
  simp [Unambiguous, List.pairwise_append]

/-- Only the methods and the patterns matter. -/
theorem unambiguous_map {Handler' : Type} {routes : List (Route Handler)}
    (f : Route Handler → Route Handler')
    (hf : ∀ route, (f route).method = route.method ∧ (f route).pattern = route.pattern) :
    Unambiguous (routes.map f) ↔ Unambiguous routes := by
  simp only [Unambiguous, List.pairwise_map, (hf _).1, (hf _).2]

/-- Of two routes that match, one is strictly more specific. -/
theorem Unambiguous.decides {routes : List (Route Handler)} (unambiguous : Unambiguous routes)
    {a b : Route Handler} (ha : a ∈ routes) (hb : b ∈ routes) {method : Bytes} {segments : List Bytes}
    (matchA : a.matches method segments) (matchB : b.matches method segments) :
    a = b ∨ ¬ (a.pattern.Within b.pattern ↔ b.pattern.Within a.pattern) := by
  obtain ⟨ma, pa⟩ := Route.matches_iff.1 matchA
  obtain ⟨mb, pb⟩ := Route.matches_iff.1 matchB
  have hsame : a.method = b.method := ma.trans mb.symm
  have decided : ∀ {x y : Route Handler}, x.pattern.matches segments → y.pattern.matches segments →
      x.method = y.method → ¬ (x.method = y.method ∧ x.pattern.Conflicts y.pattern) →
      ¬ (x.pattern.Within y.pattern ↔ y.pattern.Within x.pattern) :=
    fun hx hy hm h h' => h ⟨hm, ⟨segments, hx, hy⟩, h'⟩
  induction routes with
  | nil => cases ha
  | cons route routes ih =>
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.1 unambiguous
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact .inl rfl
    · exact .inr (decided pa pb hsame (hfirst b hb'))
    · exact .inr fun h => decided pb pa hsame.symm (hfirst a ha') h.symm
    · exact ih hrest ha' hb'

/-! ## The chosen route -/

/-- `route` matches, and is the most specific of the routes that do. -/
def IsChosen (routes : List (Route Handler)) (method : Bytes) (segments : List Bytes)
    (route : Route Handler) : Prop :=
  route ∈ routes ∧ route.matches method segments ∧
    ∀ other ∈ routes, other.matches method segments → route.pattern.Within other.pattern

theorem chosenRoute_spec {routes : List (Route Handler)} {method : Bytes} {segments : List Bytes}
    {route : Route Handler} (h : chosenRoute routes method segments = some route) :
    IsChosen routes method segments route := by
  rw [chosenRoute] at h
  have hmem := List.mem_filter.1 (List.mem_of_find?_eq_some h)
  have hmost := List.find?_some h
  simp only [decide_eq_true_eq] at hmost
  exact ⟨hmem.1, hmem.2, fun other ho hm => hmost other (List.mem_filter.2 ⟨ho, hm⟩)⟩

theorem IsChosen.unique {routes : List (Route Handler)} (unambiguous : Unambiguous routes)
    {method : Bytes} {segments : List Bytes} {a b : Route Handler}
    (ha : IsChosen routes method segments a) (hb : IsChosen routes method segments b) : a = b :=
  (unambiguous.decides ha.1 hb.1 ha.2.1 hb.2.1).resolve_right fun h =>
    h ⟨fun _ => hb.2.2 a ha.1 ha.2.1, fun _ => ha.2.2 b hb.1 hb.2.1⟩

theorem chosenRoute_eq_some {routes : List (Route Handler)} (unambiguous : Unambiguous routes)
    {method : Bytes} {segments : List Bytes} {route : Route Handler} :
    chosenRoute routes method segments = some route ↔ IsChosen routes method segments route := by
  refine ⟨chosenRoute_spec, fun h => ?_⟩
  cases hc : chosenRoute routes method segments with
  | some route' => rw [(chosenRoute_spec hc).unique unambiguous h]
  | none =>
    rw [chosenRoute, List.find?_eq_none] at hc
    refine absurd ?_ (hc route (List.mem_filter.2 ⟨h.1, h.2.1⟩))
    simp only [decide_eq_true_eq]
    exact fun other ho => h.2.2 other (List.mem_filter.1 ho).1 (List.mem_filter.1 ho).2

/-- One more route: it is chosen if it matches and is at least as specific as the choice so far. -/
theorem chosenRoute_snoc {routes : List (Route Handler)} {route : Route Handler}
    (unambiguous : Unambiguous (routes ++ [route])) {method : Bytes} {segments : List Bytes}
    (found : ∀ other ∈ routes, other.matches method segments →
      (chosenRoute routes method segments).isSome) :
    chosenRoute (routes ++ [route]) method segments =
      if route.matches method segments ∧ ∀ best, chosenRoute routes method segments = some best →
        route.pattern.Within best.pattern then some route
      else chosenRoute routes method segments := by
  have old := (unambiguous_snoc.1 unambiguous).1
  split
  · next h =>
    refine (chosenRoute_eq_some unambiguous).2 ⟨by simp, h.1, fun other ho hm => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨best, hbest⟩ := Option.isSome_iff_exists.1 (found other ho hm)
      exact (h.2 best hbest).trans ((chosenRoute_spec hbest).2.2 other ho hm)
    · rw [List.mem_singleton.1 ho]; exact .refl _
  · next h =>
    cases hc : chosenRoute routes method segments with
    | some best =>
      have hbest := chosenRoute_spec hc
      refine (chosenRoute_eq_some unambiguous).2
        ⟨List.mem_append_left _ hbest.1, hbest.2.1, fun other ho hm => ?_⟩
      rcases List.mem_append.1 ho with ho | ho
      · exact hbest.2.2 other ho hm
      · cases List.mem_singleton.1 ho
        have hnot : ¬ route.pattern.Within best.pattern := fun h' =>
          h ⟨hm, fun best' hb => by rw [hc] at hb; cases hb; exact h'⟩
        rcases unambiguous.decides (List.mem_append_left _ hbest.1)
          (List.mem_append_right _ (List.mem_singleton.2 rfl)) hbest.2.1 hm with rfl | hd
        · exact .refl _
        · exact Classical.byContradiction fun h' => hd ⟨fun h => absurd h h', fun h => absurd h hnot⟩
    | none =>
      cases hc' : chosenRoute (routes ++ [route]) method segments with
      | none => rfl
      | some best =>
        obtain ⟨hmem, hm, -⟩ := chosenRoute_spec hc'
        rcases List.mem_append.1 hmem with hmem | hmem
        · have := found best hmem hm
          rw [hc] at this; cases this
        · cases List.mem_singleton.1 hmem
          exact absurd ⟨hm, fun best' hb => by rw [hc] at hb; cases hb⟩ h

/-- If any route matches, one is chosen. -/
theorem chosenRoute_isSome {routes : List (Route Handler)} (unambiguous : Unambiguous routes)
    {method : Bytes} {segments : List Bytes} {route : Route Handler} (mem : route ∈ routes)
    (hmatch : route.matches method segments) : (chosenRoute routes method segments).isSome := by
  induction routes using snocInduction generalizing route with
  | nil => cases mem
  | snoc routes last ih =>
    have old := (unambiguous_snoc.1 unambiguous).1
    rw [chosenRoute_snoc unambiguous fun other ho hm => ih old ho hm]
    split
    · rfl
    · next h =>
      rcases List.mem_append.1 mem with mem | mem
      · exact ih old mem hmatch
      · cases List.mem_singleton.1 mem
        cases hc : chosenRoute routes method segments with
        | some _ => rfl
        | none => exact absurd ⟨hmatch, fun best' hb => by rw [hc] at hb; cases hb⟩ h

/-- The loop of `choose` in `mux.go`: whether one more route replaces the choice so far. -/
def replacesChoice (choice : Option (Route Handler)) (route : Route Handler) (method : Bytes)
    (segments : List Bytes) : Bool :=
  route.matches method segments && match choice with
    | none => true
    | some best => route.pattern.within best.pattern

theorem replacesChoice_of_method {choice : Option (Route Handler)} {route : Route Handler} {method : Bytes}
    {segments : List Bytes} (h : route.method ≠ method) :
    replacesChoice choice route method segments = false := by
  simp [replacesChoice, Route.matches, h]

theorem replacesChoice_of_pattern {choice : Option (Route Handler)} {route : Route Handler}
    {method : Bytes} {segments : List Bytes} (h : route.pattern.matches segments = false) :
    replacesChoice choice route method segments = false := by
  simp [replacesChoice, Route.matches, h]

theorem replacesChoice_of_matches {choice : Option (Route Handler)} {route : Route Handler}
    {method : Bytes} {segments : List Bytes} (h : route.method = method)
    (h' : route.pattern.matches segments = true) :
    replacesChoice choice route method segments = match choice with
      | none => true
      | some best => route.pattern.within best.pattern := by
  simp only [replacesChoice, Route.matches, h, h', decide_true, Bool.true_and]

theorem chosenRoute_step {routes : List (Route Handler)} {route : Route Handler}
    (unambiguous : Unambiguous (routes ++ [route])) (method : Bytes) (segments : List Bytes) :
    chosenRoute (routes ++ [route]) method segments =
      if replacesChoice (chosenRoute routes method segments) route method segments then some route
      else chosenRoute routes method segments := by
  have old := (unambiguous_snoc.1 unambiguous).1
  rw [chosenRoute_snoc unambiguous fun other ho hm => chosenRoute_isSome old ho hm]
  have same : (route.matches method segments ∧ ∀ best, chosenRoute routes method segments = some best →
      route.pattern.Within best.pattern) ↔
      replacesChoice (chosenRoute routes method segments) route method segments := by
    unfold replacesChoice
    cases chosenRoute routes method segments <;> simp [Pattern.within_iff]
  simp only [same]

theorem chosenRoute_eq_none {routes : List (Route Handler)} (unambiguous : Unambiguous routes)
    {method : Bytes} {segments : List Bytes} :
    chosenRoute routes method segments = none ↔
      ∀ route ∈ routes, route.matches method segments = false := by
  constructor
  · intro h route mem
    cases hm : route.matches method segments with
    | false => rfl
    | true => have := chosenRoute_isSome unambiguous mem hm; rw [h] at this; cases this
  · intro h
    cases hc : chosenRoute routes method segments with
    | none => rfl
    | some route =>
      obtain ⟨mem, hm, -⟩ := chosenRoute_spec hc
      rw [h route mem] at hm; cases hm

/-! ## The allowed methods -/

theorem mem_allowedMethods {routes : List (Route Handler)} {segments : List Bytes} {method : Bytes} :
    method ∈ allowedMethods routes segments ↔
      ∃ route ∈ routes, route.pattern.matches segments ∧ route.method = method := by
  rw [allowedMethods, (List.mergeSort_perm _ _).mem_iff, List.mem_eraseDups]
  simp [and_assoc]

/-- Two lists in strictly increasing order that have the same members are the same. -/
theorem increasing_unique {l l' : List Bytes} (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·))
    (same : ∀ method, method ∈ l ↔ method ∈ l') : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b l' => exact absurd ((same b).2 List.mem_cons_self) (List.not_mem_nil)
  | cons a l ih =>
    cases l' with
    | nil => exact absurd ((same a).1 List.mem_cons_self) (List.not_mem_nil)
    | cons b l' =>
      obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h
      obtain ⟨hb, hl'⟩ := List.pairwise_cons.1 h'
      have hab : a = b := by
        rcases List.mem_cons.1 ((same a).1 List.mem_cons_self) with h1 | h1
        · exact h1
        rcases List.mem_cons.1 ((same b).2 List.mem_cons_self) with h2 | h2
        · exact h2.symm
        · exact absurd (hb a h1) (List.lt_asymm (ha b h2))
      subst hab
      rw [ih hl hl' fun method => ⟨fun hm => ?_, fun hm => ?_⟩]
      · refine (List.mem_cons.1 ((same method).1 (List.mem_cons_of_mem _ hm))).resolve_left ?_
        rintro rfl; exact List.lt_irrefl _ (ha _ hm)
      · refine (List.mem_cons.1 ((same method).2 (List.mem_cons_of_mem _ hm))).resolve_left ?_
        rintro rfl; exact List.lt_irrefl _ (hb _ hm)

theorem nodup_eraseDups (l : List Bytes) : l.eraseDups.Nodup := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == a) l
      simp only [List.length_cons] at hn
      omega

theorem allowedMethods_increasing (routes : List (Route Handler)) (segments : List Bytes) :
    (allowedMethods routes segments).Pairwise (· < ·) := by
  unfold allowedMethods
  generalize (routes.filter _).map _ = methods
  have nodup : (methods.eraseDups.mergeSort (· ≤ ·)).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (nodup_eraseDups methods)
  have sorted : (methods.eraseDups.mergeSort (· ≤ ·)).Pairwise fun a b => decide (a ≤ b) = true :=
    List.pairwise_mergeSort (le := fun a b : Bytes => decide (a ≤ b))
      (fun a b c h h' => decide_eq_true (List.le_trans (of_decide_eq_true h) (of_decide_eq_true h')))
      (fun a b => by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact List.le_total (α := Byte) a b) _
  refine (nodup.and sorted).imp fun {a b} ⟨hne, hle⟩ => ?_
  exact (List.le_iff_lt_or_eq (α := Byte).1 (of_decide_eq_true hle)).resolve_right hne

/-! ## The order of the routes does not matter -/

/-- The same routes, added in another order, do the same with every request. -/
theorem routing_perm {routes routes' : List (Route Handler)} (perm : routes.Perm routes')
    (unambiguous : Unambiguous routes) (request : Request) :
    routing routes request = routing routes' request := by
  have hchosen : ∀ segments, chosenRoute routes request.method segments =
      chosenRoute routes' request.method segments := by
    intro segments
    have hsome : ∀ route, chosenRoute routes request.method segments = some route ↔
        chosenRoute routes' request.method segments = some route := by
      intro route
      rw [chosenRoute_eq_some unambiguous, chosenRoute_eq_some ((unambiguous_perm perm).1 unambiguous)]
      simp only [IsChosen, perm.mem_iff]
    exact Option.ext hsome
  have hallowed : ∀ segments, allowedMethods routes segments = allowedMethods routes' segments :=
    fun segments => increasing_unique (allowedMethods_increasing _ _) (allowedMethods_increasing _ _)
      fun method => by simp only [mem_allowedMethods, perm.mem_iff]
  unfold routing
  simp only [hchosen, hallowed]

/-! ## Handlers are only passed on -/

def Route.map {Handler' : Type} (f : Handler → Handler') (route : Route Handler) : Route Handler' :=
  ⟨route.method, route.pattern, f route.handler⟩

def Routing.map {Handler' : Type} (f : Handler → Handler') : Routing Handler → Routing Handler'
  | .found handler values => .found (f handler) values
  | .refused response => .refused response

/-- Routing does not look at the handlers. -/
theorem routing_map {Handler' : Type} (f : Handler → Handler') (routes : List (Route Handler))
    (request : Request) :
    routing (routes.map (Route.map f)) request = (routing routes request).map f := by
  have hchosen : ∀ method segments, chosenRoute (routes.map (Route.map f)) method segments =
      (chosenRoute routes method segments).map (Route.map f) := by
    intro method segments
    simp only [chosenRoute, List.filter_map, List.find?_map, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    rfl
  have hallowed : ∀ segments, allowedMethods (routes.map (Route.map f)) segments =
      allowedMethods routes segments := by
    intro segments
    simp only [allowedMethods, List.filter_map, List.map_map]
    rfl
  unfold routing
  simp only [hchosen, hallowed]
  cases request.pathSegments with
  | none => rfl
  | some segments =>
    cases h : chosenRoute routes request.method segments with
    | some route => simp only [h]; rfl
    | none => simp only [h, Option.map_none]; split <;> simp_all [Routing.map]

/-- The request matches the route, and `values` are what stands for the names in its pattern. -/
def Route.Gets (route : Route Handler) (request : Request) (values : List Param) : Prop :=
  request.method = route.method ∧ ∃ segments, request.pathSegments = some segments ∧
    route.pattern.matches segments ∧ values = route.pattern.values segments

theorem routing_found {routes : List (Route Handler)} {request : Request} {handler : Handler}
    {values : List Param} (h : routing routes request = .found handler values) :
    ∃ route ∈ routes, route.handler = handler ∧ route.Gets request values := by
  unfold routing at h
  split at h
  · cases h
  · next segments hsegments =>
    split at h
    · next route hc =>
      cases h
      have chosen := chosenRoute_spec hc
      obtain ⟨hmethod, hpattern⟩ := Route.matches_iff.1 chosen.2.1
      exact ⟨route, chosen.1, rfl, hmethod.symm, segments, hsegments, hpattern, rfl⟩
    · cases h
    · cases h

/-- What a `Mux` answers itself, up to the header fields. -/
def IsMuxResponse (response : Response) : Prop :=
  (response.status, response.body) ∈ [(400, ascii "Bad Request\n"), (404, ascii "Not Found\n"),
    (405, ascii "Method Not Allowed\n")]

theorem routing_refused {routes : List (Route Handler)} {request : Request} {response : Response}
    (h : routing routes request = .refused response) : IsMuxResponse response := by
  unfold routing at h
  split at h
  · cases h; simp [IsMuxResponse]
  · split at h <;> cases h <;> simp [IsMuxResponse]

/-! ## The paths of two common patterns -/

theorem Pattern.matches_constant {text : Bytes} {segments : List Bytes}
    (h : Pattern.matches [.constant text] segments) : segments = [text] := by
  match segments, h with
  | [segment], h => simp_all [Pattern.matches, PatternSegment.matches]
  | [], h => cases h
  | _ :: _ :: _, h => simp [Pattern.matches] at h

theorem Pattern.matches_constant_named {text name : Bytes} {segments : List Bytes}
    (h : Pattern.matches [.constant text, .named name] segments) :
    ∃ segment, segments = [text, segment] ∧ segment ≠ [] ∧
      segmentOf (Pattern.values [.constant text, .named name] segments) name = segment := by
  match segments, h with
  | [first, segment], h =>
    simp only [Pattern.matches, PatternSegment.matches, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨segment, by rw [h.1], h.2.1, by simp [Pattern.values, segmentOf, Param.values]⟩
  | [], h => cases h
  | [_], h => simp [Pattern.matches] at h
  | _ :: _ :: _ :: _, h => simp [Pattern.matches] at h

/-! ## Listing the allowed methods, as the Go code does -/

/-- A route with this method matches the path. -/
def Allows (routes : List (Route Handler)) (segments : List Bytes) (method : Bytes) : Prop :=
  ∃ route ∈ routes, route.pattern.matches segments ∧ route.method = method

/-- `next` is the first method after `last`, or empty if there is none. -/
def IsNext (allows : Bytes → Prop) (last next : Bytes) : Prop :=
  (next = [] ∧ ∀ method, allows method → ¬ last < method) ∨
    (allows next ∧ last < next ∧ ∀ method, allows method → last < method → ¬ method < next)

theorem not_lt_nil (bs : Bytes) : ¬ bs < [] := by
  intro h; cases h

/-- `nextMethod` looks at one more route. -/
theorem IsNext.step {routes : List (Route Handler)} {segments : List Bytes} {last next : Bytes}
    (h : IsNext (Allows routes segments) last next) (route : Route Handler) :
    IsNext (Allows (routes ++ [route]) segments) last
      (if last < route.method ∧ (next = [] ∨ route.method < next) ∧ route.pattern.matches segments then
        route.method else next) := by
  have more {method : Bytes} : Allows (routes ++ [route]) segments method ↔
      Allows routes segments method ∨ (route.pattern.matches segments ∧ route.method = method) := by
    simp [Allows, or_and_right, exists_or]
  split
  · next htakes =>
    obtain ⟨hlast, hnext, hmatch⟩ := htakes
    refine .inr ⟨more.2 (.inr ⟨hmatch, rfl⟩), hlast, fun method hm hl hlt => ?_⟩
    rcases more.1 hm with hm | ⟨-, rfl⟩
    · rcases h with ⟨rfl, hnone⟩ | ⟨-, hbetween, hleast⟩
      · exact hnone method hm hl
      · rcases hnext with rfl | hnext
        · exact not_lt_nil _ hbetween
        · exact hleast method hm hl (List.lt_trans hlt hnext)
    · exact List.lt_irrefl _ hlt
  · next htakes =>
    rcases h with ⟨rfl, hnone⟩ | ⟨hallows, hlast, hleast⟩
    · refine .inl ⟨rfl, fun method hm hl => ?_⟩
      rcases more.1 hm with hm | ⟨hmatch, rfl⟩
      · exact hnone method hm hl
      · exact htakes ⟨hl, .inl rfl, hmatch⟩
    · refine .inr ⟨more.2 (.inl hallows), hlast, fun method hm hl hlt => ?_⟩
      rcases more.1 hm with hm | ⟨hmatch, rfl⟩
      · exact hleast method hm hl hlt
      · exact htakes ⟨hl, .inr hlt, hmatch⟩

/-- `listed` has the methods up to `last`, in order. -/
structure Listed (allows : Bytes → Prop) (last : Bytes) (listed : List Bytes) : Prop where
  increasing : listed.Pairwise (· < ·)
  upTo : ∀ method, method ∈ listed ↔ allows method ∧ ¬ last < method

theorem listed_nil {allows : Bytes → Prop} (nonempty : ∀ method, allows method → method ≠ []) :
    Listed allows [] [] where
  increasing := .nil
  upTo method := by
    refine ⟨fun h => absurd h List.not_mem_nil, fun ⟨h, hl⟩ => ?_⟩
    obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil (nonempty method h)
    exact absurd (List.nil_lt_cons b rest) hl

theorem lt_of_not_lt_of_lt {a b c : Bytes} (h : ¬ b < a) (h' : b < c) : a < c := by
  rcases (List.le_iff_lt_or_eq (α := Byte)).1 (show a ≤ b from h) with h | rfl
  · exact List.lt_trans h h'
  · exact h'

theorem Listed.next {allows : Bytes → Prop} {last next : Bytes} {listed : List Bytes}
    (h : Listed allows last listed) (hnext : IsNext allows last next) (some_next : next ≠ []) :
    Listed allows next (listed ++ [next]) := by
  obtain ⟨hallows, hlast, hleast⟩ := hnext.resolve_left fun h => some_next h.1
  have before : ∀ method ∈ listed, method < next := fun method hm =>
    lt_of_not_lt_of_lt ((h.upTo method).1 hm).2 hlast
  refine ⟨List.pairwise_append.2 ⟨h.increasing, by simp, fun a ha b hb => ?_⟩, fun method => ?_⟩
  · rw [List.mem_singleton.1 hb]; exact before a ha
  · rw [List.mem_append, List.mem_singleton]
    constructor
    · rintro (hm | rfl)
      · exact ⟨((h.upTo method).1 hm).1, List.lt_asymm (before method hm)⟩
      · exact ⟨hallows, List.lt_irrefl _⟩
    · rintro ⟨hm, hle⟩
      by_cases hl : last < method
      · exact .inr (List.le_antisymm (α := Byte) hle (hleast method hm hl))
      · exact .inl ((h.upTo method).2 ⟨hm, hl⟩)

theorem Listed.all {routes : List (Route Handler)} {segments : List Bytes} {last : Bytes}
    {listed : List Bytes} (h : Listed (Allows routes segments) last listed)
    (hnext : IsNext (Allows routes segments) last []) : listed = allowedMethods routes segments := by
  refine increasing_unique h.increasing (allowedMethods_increasing routes segments) fun method => ?_
  rw [mem_allowedMethods, h.upTo]
  refine ⟨fun h => h.1, fun hm => ⟨hm, ?_⟩⟩
  rcases hnext with ⟨-, hnone⟩ | ⟨-, hlt, -⟩
  · exact hnone method hm
  · exact absurd hlt (not_lt_nil _)

/-! ## The responses of a `Mux` are valid -/

/-- The names of methods, which `Mux.Handle` asks for. -/
def MethodsAreTokens (routes : List (Route Handler)) : Prop :=
  ∀ route ∈ routes, route.method ≠ [] ∧ route.method.all Byte.isToken

instance (routes : List (Route Handler)) : Decidable (MethodsAreTokens routes) := by
  unfold MethodsAreTokens; infer_instance

theorem Byte.isToken_facts : ∀ b : Byte, Byte.isToken b → Byte.isFieldValue b ∧ Byte.isBlank b = false := by
  decide +kernel

theorem intercalate_cons_cons (sep a b : Bytes) (l : List Bytes) :
    sep.intercalate (a :: b :: l) = a ++ sep ++ sep.intercalate (b :: l) := by
  simp [List.intercalate, List.intersperse]

theorem intercalate_single (sep a : Bytes) : sep.intercalate [a] = a := by
  simp [List.intercalate, List.intersperse]

theorem intercalate_snoc (sep : Bytes) {l : List Bytes} (h : l ≠ []) (a : Bytes) :
    sep.intercalate (l ++ [a]) = sep.intercalate l ++ sep ++ a := by
  induction l with
  | nil => exact absurd rfl h
  | cons b l ih =>
    cases l with
    | nil => simp [List.intercalate, List.intersperse]
    | cons c l =>
      rw [List.cons_append, List.cons_append, intercalate_cons_cons, ← List.cons_append,
        ih (List.cons_ne_nil _ _), intercalate_cons_cons]
      simp only [List.append_assoc]

theorem intercalate_eq_nil {sep : Bytes} {l : List Bytes} (nonempty : ∀ a ∈ l, a ≠ []) :
    sep.intercalate l = [] ↔ l = [] := by
  cases l with
  | nil => simp [List.intercalate, List.intersperse]
  | cons a l =>
    have ha := nonempty a List.mem_cons_self
    cases l <;> simp [List.intercalate, List.intersperse, ha]

/-- A list of methods has only bytes of field values, and a method at each end. -/
theorem methods_ends {methods : List Bytes} (some_method : methods ≠ [])
    (tokens : ∀ method ∈ methods, method ≠ [] ∧ method.all Byte.isToken) :
    ((ascii ", ").intercalate methods).all Byte.isFieldValue ∧
    (∃ b rest, (ascii ", ").intercalate methods = b :: rest ∧ Byte.isBlank b = false) ∧
    ∃ b rest, (ascii ", ").intercalate methods = rest ++ [b] ∧ Byte.isBlank b = false := by
  have one : ∀ method : Bytes, method ≠ [] → method.all Byte.isToken →
      method.all Byte.isFieldValue ∧ (∃ b rest, method = b :: rest ∧ Byte.isBlank b = false) ∧
      ∃ b rest, method = rest ++ [b] ∧ Byte.isBlank b = false := by
    intro method hne htoken
    have ht := List.all_eq_true.1 htoken
    refine ⟨List.all_eq_true.2 fun b hb => (Byte.isToken_facts b (ht b hb)).1, ?_, ?_⟩
    · obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨b, rest, rfl, (Byte.isToken_facts b (ht b List.mem_cons_self)).2⟩
    · exact ⟨method.getLast hne, method.dropLast, (List.dropLast_concat_getLast hne).symm,
        (Byte.isToken_facts _ (ht _ (List.getLast_mem hne))).2⟩
  induction methods with
  | nil => exact absurd rfl some_method
  | cons method methods ih =>
    obtain ⟨hne, htoken⟩ := tokens method List.mem_cons_self
    obtain ⟨hall, ⟨b, rest, rfl, hb⟩, hlast⟩ := one method hne htoken
    cases methods with
    | nil => rw [intercalate_single]; exact ⟨hall, ⟨b, rest, rfl, hb⟩, hlast⟩
    | cons method' methods =>
      obtain ⟨hall', -, ⟨b', rest', h', hb'⟩⟩ :=
        ih (List.cons_ne_nil _ _) fun m hm => tokens m (List.mem_cons_of_mem _ hm)
      rw [intercalate_cons_cons]
      refine ⟨?_, ⟨b, rest ++ ascii ", " ++ _, rfl, hb⟩, ⟨b', (b :: rest) ++ ascii ", " ++ rest', ?_, hb'⟩⟩
      · simp only [List.all_append, Bool.and_eq_true]
        exact ⟨⟨hall, rfl⟩, hall'⟩
      · rw [h']; simp

theorem allow_addable {methods : List Bytes} (some_method : methods ≠ [])
    (tokens : ∀ method ∈ methods, method ≠ [] ∧ method.all Byte.isToken) :
    (⟨ascii "allow", (ascii ", ").intercalate methods⟩ : Field).Addable := by
  obtain ⟨hall, ⟨b, rest, hfirst, hb⟩, ⟨b', rest', hlast, hb'⟩⟩ := methods_ends some_method tokens
  refine ⟨⟨List.cons_ne_nil _ _, rfl, hall, ?_⟩, rfl⟩
  dsimp only
  rw [Bytes.trim, hfirst, List.dropWhile_cons, hb, ← hfirst, hlast]
  simp [hb']

theorem routing_refused_valid {routes : List (Route Handler)} (tokens : MethodsAreTokens routes)
    {request : Request} {response : Response} (h : routing routes request = .refused response) :
    response.Valid := by
  unfold routing at h
  split at h
  · cases h; decide
  · next segments _ =>
    split at h
    · cases h
    · cases h; decide
    · next hne =>
      cases h
      refine ⟨by simp [Response.noBody], fun field hfield => ?_⟩
      obtain rfl := List.mem_singleton.1 hfield
      refine ⟨allow_addable (fun h => hne h) fun method hm => ?_, rfl⟩
      obtain ⟨route, mem, -, rfl⟩ := mem_allowedMethods.1 hm
      exact tokens route mem

end Wandler
