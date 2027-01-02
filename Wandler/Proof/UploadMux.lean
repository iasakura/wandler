/-
The Go code of `uploadmux.go`: a `Mux` for `ServeUploads`, where each route says whether its function
reads the body of a request while it arrives.

Which function gets a request is `routing` (`Wandler/Http/Routes.lean`), as for a `Mux`. The main theorem
is `isUploadMux_isUploadHandler`: an `UploadMux` is a handler for `ServeUploads` if the function of each
route does what `handlesWhole` or `handlesUpload` says.
-/
module

public import Wandler.Proof.Mux
public import Wandler.Proof.StreamHandler
public import Wandler.Spec.Uploads

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler

section pure
open Perennial

/-- A function of a route of an `UploadMux`. -/
inductive RouteFunc [GooseExts] where
  /-- Added with `Handle`: it gets a request when all of it has arrived. -/
  | whole (f : GoFunc)
  /-- Added with `HandleUpload`: it is called when the head of a request has arrived. -/
  | upload (f : GoFunc)

variable [GooseExts]

/-- What is in the `Mux` for this function: nothing, if it was added with `HandleUpload`. -/
def RouteFunc.inMux : RouteFunc → GoFunc
  | .whole f => f
  | .upload _ => func.nil

/-- The routes that were added with `HandleUpload`. -/
def uploadRoutes (routes : List (Route RouteFunc)) : List (Route GoFunc) :=
  routes.filterMap fun route => match route.handler with
    | .upload f => some ⟨route.method, route.pattern, f⟩
    | .whole _ => none

theorem mem_uploadRoutes {routes : List (Route RouteFunc)} {route : Route GoFunc} :
    route ∈ uploadRoutes routes ↔ ⟨route.method, route.pattern, .upload route.handler⟩ ∈ routes := by
  unfold uploadRoutes
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨method, pattern, handler⟩, mem, h⟩
    cases handler with
    | whole _ => cases h
    | upload f => cases h; exact mem
  · intro mem
    exact ⟨_, mem, rfl⟩

/-- The two routes get the same requests, if nothing else is there. -/
def Route.Same {Handler Handler' : Type} (a : Route Handler) (b : Route Handler') : Prop :=
  a.method = b.method ∧ a.pattern.within b.pattern = true ∧ b.pattern.within a.pattern = true

instance {Handler Handler' : Type} (a : Route Handler) (b : Route Handler') : Decidable (a.Same b) := by
  unfold Route.Same; infer_instance

theorem chosenRoute_map {Handler Handler' : Type} (f : Handler → Handler') (routes : List (Route Handler))
    (method : Bytes) (segments : List Bytes) :
    chosenRoute (routes.map (Route.map f)) method segments =
      (chosenRoute routes method segments).map (Route.map f) := by
  simp only [chosenRoute, List.filter_map, List.find?_map, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  rfl

/-- An upload route that gets the same requests as the chosen route is the chosen one. -/
theorem chosen_of_same {routes : List (Route RouteFunc)} (unambiguous : Unambiguous routes)
    {method : Bytes} {segments : List Bytes} {chosen : Route RouteFunc}
    (h : chosenRoute routes method segments = some chosen) {route : Route GoFunc}
    (mem : route ∈ uploadRoutes routes) (same : route.Same chosen) :
    chosen.handler = .upload route.handler := by
  have isChosen := chosenRoute_spec h
  obtain ⟨sameMethod, within, within'⟩ := same
  rw [Pattern.within_iff] at within within'
  obtain ⟨hmethod, hpattern⟩ := Route.matches_iff.1 isChosen.2.1
  have hmatch : Route.matches ⟨route.method, route.pattern, RouteFunc.upload route.handler⟩ method segments :=
    Route.matches_iff.2 ⟨sameMethod.trans hmethod, within' segments hpattern⟩
  rcases unambiguous.decides (mem_uploadRoutes.1 mem) isChosen.1 hmatch isChosen.2.1 with h | h
  · rw [← h]
  · exact absurd ⟨fun _ => within', fun _ => within⟩ h

theorem same_of_chosen {routes : List (Route RouteFunc)} {method : Bytes} {segments : List Bytes}
    {chosen : Route RouteFunc} (h : chosenRoute routes method segments = some chosen) {f : GoFunc}
    (isUpload : chosen.handler = .upload f) :
    ∃ route ∈ uploadRoutes routes, route.Same chosen := by
  have mem := (chosenRoute_spec h).1
  refine ⟨⟨chosen.method, chosen.pattern, f⟩, mem_uploadRoutes.2 ?_, rfl, ?_, ?_⟩
  · rw [← isUpload]; exact mem
  · exact Pattern.within_iff.2 (.refl _)
  · exact Pattern.within_iff.2 (.refl _)

/-- The response to a request with a longer body than an `UploadMux` takes for a function that was added with
`Handle`. -/
def tooLongForMux : Response := { status := 413, body := ascii "Content Too Large\n" }

end pure

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

/-! ## Reading a whole body -/

theorem wp_Upload_readAll (C : UploadContract GF) (i : ReqId) (r : Wandler.Request)
    (reading : Bytes → IProp GF) (taken : Bytes → Option Response → IProp GF) (lost : IProp GF)
    (w body : Loc) (max : w64) :
    {{ canRead C i r reading taken lost w body ∗ reading [] }}
      (App (Val (body @!! go.GoType.PointerType Upload.ty @!! go!"readAll")) (Val #max))
    {{ (content : GoString) (fits ok : Bool), RET (PairV (PairV #content #fits) #ok);
        (⌜ok = true ∧ fits = true ∧ content.length ≤ uint.nat max⌝ ∗
          C.pre i { r with body := content } ∗ taken content none ∗
          canFlush C.mayGive i { r with body := content } (taken content) lost w) ∨
        (⌜ok = true ∧ fits = false⌝ ∗ ∃ got : Bytes, ⌜uint.nat max < got.length⌝ ∗ reading got) ∨
        (⌜ok = false⌝ ∗ lost) }} := by
  wp_start as ⟨#Hread, Hreading⟩
  wp_auto
  ihave HI : (∃ (got : Bytes) (s : GoSlice), "all" ∷ all_ptr ↦ s ∗ "Hs" ∷ s ↦* got ∗
      "Hcap" ∷ ownSliceCap w8 s (DFrac.own 1) ∗ "Hreading" ∷ reading got ∗
      "%Hgot" ∷ ⌜got.length ≤ uint.nat max⌝ : IProp GF) $$ [all Hreading]
  · iexists [], slice.nil
    iframe
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_empty _ rfl (by decide)
    · ipureintro; exact Nat.zero_le _
  wp_for HI
  iunfold canRead at Hread
  ihave #Hread' := Hread $$ %got
  wp_apply Hread' $$ Hreading as %part %more Hpart
  icases Hpart with (⟨⟨%Hok, %some, %fits⟩, Hreading⟩ | ⟨⟨%Hok, %ended⟩, Hpre, Htaken, #Hflush⟩ |
    ⟨%Hok, Hlost⟩)
  · subst Hok
    wp_auto
    rw [decide_false_of some]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
    ihave %Hs := ownSlice_len $$ Hs
    by_cases long : uint.Z (max - s.len) < uint.Z (W64 (part.length : Int))
    · rw [decide_true_of long]
      wp_auto
      wp_for_post
      iapply HΦ
      iright; ileft
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iexists got ++ part
      iframe Hreading
      ipureintro
      rw [List.length_append]
      word
    · rw [decide_false_of long]
      wp_auto
      wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
      wp_for_post
      iframe
      iexists got ++ part, s'
      iframe
      ipureintro
      rw [List.length_append]
      word
  · subst Hok ended
    wp_auto
    wp_apply wp_bytes_to_string $$ Hs as -
    wp_for_post
    iapply HΦ
    ileft
    iframe Hpre Htaken Hflush
    ipureintro; exact ⟨rfl, rfl, Hgot⟩
  · subst Hok
    wp_auto
    wp_for_post
    iapply HΦ
    iright; iright
    iframe Hlost
    ipureintro; rfl

/-! ## The routes that read a body while it arrives -/

def goUploadRoute (entry : Route GoFunc × GoSlice) : uploadRoute :=
  ⟨entry.1.method, entry.2, entry.1.handler⟩

theorem wp_uploadOf (s : GoSlice) (entries : List (Route GoFunc × GoSlice)) (chosen : Route GoFunc)
    (pattern : GoSlice) :
    {{ (s ↦*□ entries.map goUploadRoute ∗ isPatterns entries ∗
        pattern ↦*□ chosen.pattern.map PatternSegment.toGo : IProp GF) }}
      (App (App (Val (@! uploadOf)) (Val #s)) (Val #(goRoute (chosen, pattern))))
    {{ (u : uploadRoute) (isUpload : Bool), RET (PairV #u #isUpload);
        ⌜if isUpload then ∃ entry ∈ entries, u = goUploadRoute entry ∧ entry.1.Same chosen
          else ∀ entry ∈ entries, ¬ entry.1.Same chosen⌝ }} := by
  wp_start as ⟨#Hs, #Hpatterns, #Hpattern⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : entries.length = sint.nat s.len ∧ entries.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (n : Nat) (other : uploadRoute), "i" ∷ i_ptr ↦ W64 (n : Int) ∗
      "u" ∷ u_ptr ↦ other ∗ "r" ∷ r_ptr ↦ goRoute (chosen, pattern) ∗
      "%Hn" ∷ ⌜n ≤ entries.length ∧ ∀ entry ∈ entries.take n, ¬ entry.1.Same chosen⌝ : IProp GF)
      $$ [i u r]
  · iexists 0, _
    iframe
    ipureintro; exact ⟨Nat.zero_le _, by simp⟩
  wp_for HI
  obtain ⟨Hn, Hnone⟩ := Hn
  have Hi : sint.Z (W64 (n : Int)) = (n : Int) := by word
  by_cases Hlt : n < entries.length
  · have Hindex : sint.Z (W64 (n : Int)) < sint.Z s.len := by word
    rw [loop_on Hindex]
    wp_auto
    rw [ite_eq_left (by rw [Hi] at Hindex ⊢; exact ⟨Int.natCast_nonneg _, Hindex⟩)]
    obtain ⟨entry, Hentry⟩ : ∃ entry, entries[n]? = some entry := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hmem := List.mem_of_getElem? Hentry
    wp_apply wp_load_slice_index s _ _ DFrac.discard (goUploadRoute entry) (by omega) $$ [] as -
    · iframe Hs
      ipureintro
      rw [Hi, Int.toNat_natCast, List.getElem?_map, Hentry]; rfl
    ihave #Hentry := isPatterns_mem Hmem $$ Hpatterns
    wp_join (v := #(decide (entry.1.Same chosen))) at (if: _ then _ else #false) with [u r]
    · by_cases Hmethod : entry.1.method = chosen.method
      case neg =>
        rw [decide_false_of Hmethod]
        wp_auto
        iframe; ipureintro
        rw [decide_false_of fun h => Hmethod h.1]
      rw [decide_true_of Hmethod]
      wp_auto
      wp_apply wp_within entry.2 pattern entry.1.pattern chosen.pattern DFrac.discard DFrac.discard
        $$ [$Hentry $Hpattern] as -
      cases Hwithin : entry.1.pattern.within chosen.pattern with
      | false =>
        wp_auto
        iframe; ipureintro
        rw [decide_false_of fun h => by have := h.2.1; rw [Hwithin] at this; cases this]
      | true =>
        wp_auto
        wp_apply wp_within pattern entry.2 chosen.pattern entry.1.pattern DFrac.discard DFrac.discard
          $$ [$Hpattern $Hentry] as -
        iframe; ipureintro
        rw [show decide (entry.1.Same chosen) = chosen.pattern.within entry.1.pattern by
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          exact ⟨fun h => h.2.2, fun h => ⟨Hmethod, Hwithin, h⟩⟩]
    by_cases same : entry.1.Same chosen
    · rw [decide_true_of same]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      exact ⟨entry, Hmem, rfl, same⟩
    · rw [decide_false_of same]
      wp_auto
      wp_for_post
      iframe
      iexists n + 1, _
      rw [show W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) by word]
      iframe
      ipureintro
      refine ⟨Hlt, fun other mem => ?_⟩
      rw [List.take_add_one, Hentry] at mem
      rcases List.mem_append.1 mem with mem | mem
      · exact Hnone other mem
      · obtain rfl : other = entry := by simpa using mem
        exact same
  · have Hindex : ¬ sint.Z (W64 (n : Int)) < sint.Z s.len := by word
    rw [loop_off Hindex]
    wp_auto
    iapply HΦ
    ipureintro
    rw [List.take_of_length_le (by omega)] at Hnone
    exact Hnone

/-! ## The `UploadMux` -/

/-- What an `UploadMux` has for these routes: a `Mux` with all of them, and a list of those that read a body
while it arrives. -/
def ownUploadMux (m : Loc) (maxBody : w64) (routes : List (Route RouteFunc)) : IProp GF :=
  iprop(∃ (mux : Loc) (s : GoSlice) (uploads : List (Route GoFunc × GoSlice)),
    m ↦ UploadMux.mk mux s maxBody ∗ ownMux mux (routes.map (Route.map RouteFunc.inMux)) ∗
    s ↦* uploads.map goUploadRoute ∗ ownSliceCap uploadRoute s (DFrac.own 1) ∗ isPatterns uploads ∗
    ⌜uploads.map (·.1) = uploadRoutes routes⌝)

/-- `m` is an `UploadMux` with these routes, for good. -/
def isUploadMux (m : Loc) (maxBody : w64) (routes : List (Route RouteFunc)) : IProp GF :=
  iprop(∃ (mux : Loc) (s : GoSlice) (uploads : List (Route GoFunc × GoSlice)),
    m ↦□ UploadMux.mk mux s maxBody ∗ isMux mux (routes.map (Route.map RouteFunc.inMux)) ∗
    s ↦*□ uploads.map goUploadRoute ∗ isPatterns uploads ∗
    ⌜uploads.map (·.1) = uploadRoutes routes⌝)

instance isUploadMux_persistent (m : Loc) (maxBody : w64) (routes : List (Route RouteFunc)) :
    Persistent (isUploadMux (GF := GF) m maxBody routes) := by
  unfold isUploadMux; infer_instance

theorem ownUploadMux_isUploadMux (m : Loc) (maxBody : w64) (routes : List (Route RouteFunc)) :
    ownUploadMux (GF := GF) m maxBody routes ⊢ |==> isUploadMux m maxBody routes := by
  unfold ownUploadMux isUploadMux
  iintro ⟨%mux, %s, %uploads, Hm, Hmux, Hs, -, #Hpatterns, %Huploads⟩
  imod ownMux_isMux $$ Hmux with #Hmux
  ipersist Hm
  ipersist Hs
  imodintro
  iexists mux, s, uploads
  iframe # ∗
  ipureintro; exact Huploads

theorem wp_NewUploadMux (maxBody : w64) :
    {{ (True : IProp GF) }} (App (Val (@! NewUploadMux)) (Val #maxBody))
    {{ (m : Loc), RET #m; ownUploadMux m maxBody [] }} := by
  wp_start
  wp_auto
  wp_apply wp_NewMux as %mux Hmux
  iapply HΦ
  unfold ownUploadMux
  iexists mux, slice.nil, []
  rw [show (([] : List (Route GoFunc × GoSlice)).map goUploadRoute) = [] from rfl]
  iframe
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSliceCap_empty _ rfl (by decide)
  isplitl []
  · iapply isPatterns_nil
  · ipureintro; rfl

/-- `m.Handle(method, text, f)` adds a route whose function gets complete requests. It panics in the cases
in which `Mux.Handle` does. -/
theorem wp_UploadMux_Handle (m : Loc) (maxBody : w64) (routes : List (Route RouteFunc))
    (method text : GoString) (f : GoFunc) (pattern : Pattern) (parses : Pattern.parse text = some pattern)
    (unambiguous : Unambiguous (routes ++ [⟨method, pattern, .whole f⟩]))
    (tokens : MethodsAreTokens [(⟨method, pattern, .whole f⟩ : Route RouteFunc)]) :
    {{ (ownUploadMux m maxBody routes : IProp GF) }}
      (App (App (App (Val (m @!! go.GoType.PointerType UploadMux.ty @!! go!"Handle")) (Val #method))
        (Val #text)) (Val #f))
    {{ RET #(); ownUploadMux m maxBody (routes ++ [⟨method, pattern, .whole f⟩]) }} := by
  wp_start as Hm
  unfold ownUploadMux
  icases Hm with ⟨%mux, %s, %uploads, Hm, Hmux, Hs, Hcap, #Hpatterns, %Huploads⟩
  wp_auto
  have snoc : (routes ++ [(⟨method, pattern, .whole f⟩ : Route RouteFunc)]).map (Route.map RouteFunc.inMux) =
      routes.map (Route.map RouteFunc.inMux) ++ [⟨method, pattern, f⟩] := by
    rw [List.map_append]; rfl
  wp_apply wp_Mux_Handle mux _ text ⟨method, pattern, f⟩ parses ?_ ?_ $$ Hmux as Hmux
  · rw [← snoc]; exact (unambiguous_map (Route.map RouteFunc.inMux) fun _ => ⟨rfl, rfl⟩).2 unambiguous
  · intro route mem
    obtain rfl := List.mem_singleton.1 mem
    exact tokens ⟨method, pattern, .whole f⟩ (List.mem_singleton.2 rfl)
  iapply HΦ
  iexists mux, s, uploads
  rw [snoc]
  iframe Hm Hmux Hs Hcap Hpatterns
  ipureintro
  rw [Huploads]; simp [uploadRoutes]

/-- `m.HandleUpload(method, text, f)` adds a route whose function is called when the head of a request has
arrived. -/
theorem wp_UploadMux_HandleUpload (m : Loc) (maxBody : w64) (routes : List (Route RouteFunc))
    (method text : GoString) (f : GoFunc) (pattern : Pattern) (parses : Pattern.parse text = some pattern)
    (unambiguous : Unambiguous (routes ++ [⟨method, pattern, .upload f⟩]))
    (tokens : MethodsAreTokens [(⟨method, pattern, .upload f⟩ : Route RouteFunc)]) :
    {{ (ownUploadMux m maxBody routes : IProp GF) }}
      (App (App (App (Val (m @!! go.GoType.PointerType UploadMux.ty @!! go!"HandleUpload")) (Val #method))
        (Val #text)) (Val #f))
    {{ RET #(); ownUploadMux m maxBody (routes ++ [⟨method, pattern, .upload f⟩]) }} := by
  wp_start as Hm
  unfold ownUploadMux
  icases Hm with ⟨%mux, %s, %uploads, Hm, Hmux, Hs, Hcap, #Hpatterns, %Huploads⟩
  wp_auto
  have snoc : (routes ++ [(⟨method, pattern, .upload f⟩ : Route RouteFunc)]).map (Route.map RouteFunc.inMux) =
      routes.map (Route.map RouteFunc.inMux) ++ [⟨method, pattern, func.nil⟩] := by
    rw [List.map_append]; rfl
  wp_apply wp_Mux_Handle mux _ text ⟨method, pattern, func.nil⟩ parses ?_ ?_ $$ Hmux as Hmux
  · rw [← snoc]; exact (unambiguous_map (Route.map RouteFunc.inMux) fun _ => ⟨rfl, rfl⟩).2 unambiguous
  · intro route mem
    obtain rfl := List.mem_singleton.1 mem
    exact tokens ⟨method, pattern, .upload f⟩ (List.mem_singleton.2 rfl)
  wp_apply wp_parsePattern as %segments %ok Hsegments
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hsegments with %Hparse
    rw [parses] at Hparse; cases Hparse
  | true =>
  simp only [↓reduceIte]
  icases Hsegments with ⟨%parsed, %Hparse, Hsegments⟩
  obtain rfl : pattern = parsed := Option.some.inj (parses.symm.trans Hparse)
  ipersist Hsegments
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %one ⟨Hone, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hone] as %s' ⟨Hs, Hcap, -⟩
  iapply HΦ
  iexists mux, s', uploads ++ [(⟨method, pattern, f⟩, segments)]
  rw [snoc, show (uploads ++ [((⟨method, pattern, f⟩ : Route GoFunc), segments)]).map goUploadRoute =
    uploads.map goUploadRoute ++ [⟨method, segments, f⟩] by simp [goUploadRoute]]
  iframe Hm Hmux Hs Hcap
  isplitl []
  · iapply isPatterns_snoc
    iframe Hpatterns Hsegments
  · ipureintro
    rw [List.map_append, Huploads]; simp [uploadRoutes]

/-! ## Requests -/

/-- What the function `f` of a route that was added with `Handle` has to do. It is what `isStreamHandler` says
of the handlers of `Serve`. It is called only with a complete request that the routes send to it, whose body has at
most `maxBody` bytes, and with the values for the names in its pattern. -/
def handlesWhole (R : Qp → IProp GF) (C : UploadContract GF) (maxBody : Nat)
    (routes : List (Route RouteFunc)) (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (w p : Loc) (i : ReqId) (r : Wandler.Request) (s : GoSlice) (values : List Wandler.Param)
      (q : Qp) (taken : Option Response → IProp GF) (lost : IProp GF),
    {{ ⌜routing routes r = .found (.whole f) values ∧ r.body.length ≤ maxBody⌝ ∗ ownRequest p r ∗
        ownStreamWriter taken false w .initial ∗ canFlush C.mayGive i r taken lost w ∗
        s ↦* values.map Wandler.Param.toGo ∗ C.pre i r ∗ R q }}
      (App (App (App (Val #f) (Val #w)) (Val #p)) (Val #s))
    {{ RET #();
        ((∃ (response : Response) (flushed : Bool), ownStreamWriter taken flushed w response ∗
            ⌜response.Valid⌝ ∗ C.mayGive i r response true) ∨ lost) ∗ R q }})

/-- What the function `f` of a route that was added with `HandleUpload` has to do. It is what `isUploadHandler`
says of the handlers of `ServeUploads`. It is called only with a request that the routes send to it, and with the
values for the names in its pattern. -/
def handlesUpload (R : Qp → IProp GF) (C : UploadContract GF) (routes : List (Route RouteFunc))
    (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (w p body : Loc) (i : ReqId) (r : Wandler.Request) (s : GoSlice)
      (values : List Wandler.Param) (q : Qp) (reading : Bytes → IProp GF)
      (taken : Bytes → Option Response → IProp GF) (lost : IProp GF),
    {{ ⌜routing routes r = .found (.upload f) values⌝ ∗ ownRequest p r ∗ ⌜r.body = []⌝ ∗
        ownWriter w .initial ∗ s ↦* values.map Wandler.Param.toGo ∗ reading [] ∗
        canRead C i r reading taken lost w body ∗ R q }}
      (App (App (App (App (Val #f) (Val #w)) (Val #p)) (Val #s)) (Val #body))
    {{ RET #();
        ((∃ (got : Bytes) (response : Response) (flushed : Bool),
            ownStreamWriter (taken got) flushed w response ∗ ⌜response.Valid⌝ ∗
              C.mayGive i { r with body := got } response true) ∨
          (∃ (got : Bytes) (response : Response),
            reading got ∗ ownWriter w response ∗ ⌜response.Valid⌝ ∗
              C.mayGiveEarly i { r with body := got } response) ∨
          lost) ∗ R q }})

/-- What the function of a route has to do. -/
def handlesRouteOf (R : Qp → IProp GF) (C : UploadContract GF) (maxBody : Nat)
    (routes : List (Route RouteFunc)) : RouteFunc → IProp GF
  | .whole f => handlesWhole R C maxBody routes f
  | .upload f => handlesUpload R C routes f

instance handlesRouteOf_persistent (R : Qp → IProp GF) (C : UploadContract GF) (maxBody : Nat)
    (routes : List (Route RouteFunc)) (f : RouteFunc) :
    Persistent (handlesRouteOf R C maxBody routes f) := by
  cases f <;> unfold handlesRouteOf <;> dsimp only
  · unfold handlesWhole; infer_instance
  · unfold handlesUpload; infer_instance

/-- A `Mux` answers a request that gets to none of its routes. -/
theorem wp_Mux_refuses (m : Loc) (routes : List (Route GoFunc)) (w p : Loc) (r : Wandler.Request)
    (response : Response) (refused : routing routes r = .refused response) :
    {{ (isMux m routes ∗ ownRequest p r ∗ ownWriter w .initial : IProp GF) }}
      (App (App (Val (m @!! go.GoType.PointerType Mux.ty @!! go!"ServeHTTP")) (Val #w)) (Val #p))
    {{ RET #(); ownWriter w response ∗ ⌜response.Valid⌝ }} := by
  iintro %Φ ⟨#Hmux, Hr, Hw⟩ HΦ
  ihave #Hhandler := isMux_isHandler (fun _ r => iprop(⌜∃ response, routing routes r = .refused response⌝))
    (fun _ r response => iprop(⌜routing routes r = .refused response⌝)) m routes
    (fun _ _ _ h => by iintro -; imodintro; ipureintro; exact h) $$ Hmux []
  · iintro !> %route -
    unfold handlesRoute
    iintro !> %w %p %i %r %s %values %Φ !> ⟨%found, -, -, -, %refused⟩ -
    obtain ⟨_, refused⟩ := refused
    rw [found] at refused; cases refused
  unfold isHandler
  ihave #Hhandler' := Hhandler $$ %w %p %(⟨⟨⟨0, 0⟩, 0⟩, 0⟩ : ReqId) %r
  wp_apply Hhandler' $$ [$Hr $Hw] as %answer ⟨Hw, %valid, %answers⟩
  · ipureintro; exact ⟨_, refused⟩
  rw [refused] at answers
  cases answers
  iapply HΦ
  iframe Hw
  ipureintro; exact valid

/-- An `UploadMux` is a handler for `ServeUploads` if the function of each route handles the requests that go to
it. The `UploadMux` answers the others itself: when the head has arrived, if no function gets the request, and
when more than `maxBody` bytes have arrived, if the function was added with `Handle`. These
answers have to be right whatever the rest of the request is. -/
theorem isUploadMux_isUploadHandler (R : Qp → IProp GF) (C : UploadContract GF) (m : Loc)
    (maxBody : w64) (routes : List (Route RouteFunc))
    (refused : ∀ (i : ReqId) (seen : Wandler.Request) (response : Response),
      routing routes seen = .refused response → ⊢ C.mayGiveEarly i seen response)
    (tooLong : ∀ (i : ReqId) (seen : Wandler.Request) (f : GoFunc) (values : List Wandler.Param),
      routing routes seen = .found (.whole f) values → uint.nat maxBody < seen.body.length →
      ⊢ C.mayGiveEarly i seen tooLongForMux) :
    ⊢ isUploadMux m maxBody routes -∗
      □ (∀ route : Route RouteFunc, ⌜route ∈ routes⌝ -∗
        handlesRouteOf R C (uint.nat maxBody) routes route.handler) -∗
      isUploadHandler R C (interface.mk (go.PointerType UploadMux.ty) #m) := by
  iintro #Hm #Hroutes
  unfold isUploadHandler
  iintro !> %w %p %body %i %r %q %reading %taken %lost
  wp_start as ⟨Hr, %noBody, Hw, Hreading, #Hread, HR⟩
  have same : { r with body := [] } = r := by rw [← noBody]
  have inMux {response : Response} (h : routing routes r = .refused response) :
      routing (routes.map (Route.map RouteFunc.inMux)) r = .refused response := by
    rw [routing_map, h]; rfl
  unfold isUploadMux
  icases Hm with ⟨%mux, %uploadsSlice, %uploads, #Hm, #Hmux, #Huploads, #Hpatterns, %Hin⟩
  iStructNamed Hm
  wp_auto
  wp_apply wp_Request_PathSegments $$ [$Hr] as %segs %readable ⟨Hr, Hsegs⟩
  cases readable with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hsegs with %Hsegs
    have h : routing routes r = .refused { status := 400, body := ascii "Bad Request\n" } := by
      rw [routing, Hsegs]
    wp_auto
    wp_apply wp_Mux_refuses mux _ w p r _ (inMux h) $$ [$Hmux $Hr $Hw] as ⟨Hw, %valid⟩
    iapply HΦ
    iframe HR
    iright; ileft
    iexists [], _
    iframe Hreading Hw
    isplitr
    · ipureintro; exact valid
    · rw [same]; iapply refused i r _ h
  | true =>
  simp only [↓reduceIte]
  icases Hsegs with ⟨%segments, %Hsegments, Hsegs⟩
  ihave #HmuxRoutes := Hmux
  iunfold isMux at HmuxRoutes
  icases HmuxRoutes with ⟨%s, %entries, #Hmuxm, #Hs, #HmuxPatterns, ⟨%Hentries, %Hunambiguous, %Htokens⟩⟩
  iStructNamed Hmuxm
  have unambiguous : Unambiguous routes :=
    (unambiguous_map (Route.map RouteFunc.inMux) fun _ => ⟨rfl, rfl⟩).1 Hunambiguous
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  wp_apply wp_choose s segs entries r.method segments (DFrac.own 1) (Hentries ▸ Hunambiguous)
    $$ [$Hs $HmuxPatterns $Hsegs] as %chosenGo %found ⟨Hsegs, Hchoice⟩
  rw [Hentries, chosenRoute_map]
  cases Hchosen : chosenRoute routes r.method segments with
  | none =>
    rw [Option.map_none]
    unfold isChoice
    icases Hchoice with %Hfound
    subst Hfound
    obtain ⟨response, h⟩ : ∃ response, routing routes r = .refused response := by
      rw [routing, Hsegments]; simp only [Hchosen]
      cases Wandler.allowedMethods routes segments <;> exact ⟨_, rfl⟩
    wp_auto
    wp_apply wp_Mux_refuses mux _ w p r _ (inMux h) $$ [$Hmux Hr Hfields $Hw] as ⟨Hw, %valid⟩
    · unfold ownRequest
      iexists fields, addr
      iframe
    iapply HΦ
    iframe HR
    iright; ileft
    iexists [], _
    iframe Hreading Hw
    isplitr
    · ipureintro; exact valid
    · rw [same]; iapply refused i r _ h
  | some chosen =>
    rw [Option.map_some]
    obtain ⟨Hmem, Hmatches, -⟩ := chosenRoute_spec Hchosen
    have Hrouting : routing routes r = .found chosen.handler (chosen.pattern.values segments) := by
      rw [routing, Hsegments]; simp only [Hchosen]
    have Hsame : chosen.pattern.length = segments.length := Classical.byContradiction fun h => by
      have := (Route.matches_iff.1 Hmatches).2
      rw [Pattern.matches_length h] at this; cases this
    unfold isChoice
    icases Hchoice with ⟨%pattern, ⟨%Hfound, %Hroute⟩, #Hpattern⟩
    subst Hfound Hroute
    wp_auto
    ihave #Hnames : pattern ↦*□ chosen.pattern.map PatternSegment.toGo $$ []
    · rw [show chosen.pattern = (Route.map RouteFunc.inMux chosen).pattern from rfl]
      iexact Hpattern
    wp_apply wp_namedSegments pattern segs chosen.pattern segments DFrac.discard (DFrac.own 1) Hsame
      $$ [$Hnames $Hsegs] as %values Hvalues
    wp_apply wp_uploadOf uploadsSlice uploads (Route.map RouteFunc.inMux chosen) pattern
      $$ [$Huploads $Hpatterns $Hpattern] as %upload %isUpload %Hupload
    ihave #Hroute := Hroutes $$ %chosen %Hmem
    cases isUpload with
    | true =>
      obtain ⟨entry, mem, rfl, hsame⟩ : ∃ entry ∈ uploads, upload = goUploadRoute entry ∧
        entry.1.Same (Route.map RouteFunc.inMux chosen) := Hupload
      have handler := chosen_of_same unambiguous Hchosen (Hin ▸ List.mem_map_of_mem mem) hsame
      rw [show handlesRouteOf R C (uint.nat maxBody) routes chosen.handler =
        handlesUpload R C routes entry.1.handler by rw [handler]; rfl]
      unfold handlesUpload
      wp_auto
      wp_apply Hroute $$ [Hr Hfields $Hw $Hvalues $Hreading $Hread $HR] as ⟨Hend, HR⟩
      · isplitr
        · ipureintro; rw [Hrouting, handler]
        isplitl
        · unfold ownRequest
          iexists fields, addr
          iframe
        · ipureintro; exact noBody
      iapply HΦ
      iframe Hend HR
    | false =>
      have none : ∀ entry ∈ uploads, ¬ entry.1.Same (Route.map RouteFunc.inMux chosen) := Hupload
      cases handler : chosen.handler with
      | upload f =>
        obtain ⟨route, mem, hsame⟩ := same_of_chosen Hchosen handler
        rw [← Hin] at mem
        obtain ⟨entry, isIn, rfl⟩ := List.mem_map.1 mem
        exact absurd hsame (none entry isIn)
      | whole f =>
        rw [show handlesRouteOf R C (uint.nat maxBody) routes (.whole f) =
          handlesWhole R C (uint.nat maxBody) routes f from rfl]
        unfold handlesWhole
        rw [handler] at Hrouting
        wp_auto
        wp_apply wp_Upload_readAll C i r reading taken lost w body maxBody $$ [$Hread $Hreading]
          as %content %fits %ok Hcontent
        icases Hcontent with (⟨⟨%Hok, %Hfits, %short⟩, Hpre, Htaken, #Hflush⟩ |
          ⟨⟨%Hok, %Hfits⟩, ⟨%got, %long, Hreading⟩⟩ | ⟨%Hok, Hlost⟩)
        · subst Hok Hfits
          ihave %notNull := typedPointsto_not_null p _ _ $$ Hr
          iStructNamed Hr
          wp_auto
          rw [show chosen.handler.inMux = f by rw [handler]; rfl]
          wp_apply Hroute $$ %w %p %i %{ r with body := content } %values %(chosen.pattern.values segments) %q
            %(taken content) %lost [-HΦ] as ⟨Hend, HR⟩
          · iframe Hflush Hvalues Hpre HR
            isplitr
            · ipureintro; exact ⟨Hrouting, short⟩
            isplitr [Hw Htaken]
            · unfold ownRequest
              iexists fields, addr
              iframe Hfields
              iapply typedPointsto_combine p _ _ notNull
              simp only [TypedPointsto.typedPointstoDef]
              iframe
            · iapply (ownStreamWriter_false _ _ _).2
              iframe Hw Htaken
          iapply HΦ
          iframe HR
          icases Hend with (⟨%response, %flushed, Hw, %valid, Hgives⟩ | Hlost)
          · ileft
            iexists content, response, flushed
            iframe Hw Hgives
            ipureintro; exact valid
          · iright; iright; iexact Hlost
        · subst Hok Hfits
          wp_auto
          wp_apply wp_ResponseWriter_WriteHeader w _ 413 (by decide) $$ Hw as Hw
          wp_apply wp_ResponseWriter_Write $$ Hw as Hw
          iapply HΦ
          iframe HR
          iright; ileft
          iexists got, tooLongForMux
          iframe Hreading
          isplitl
          · rw [show tooLongForMux = { status := 413, body := [] ++ go!"Content Too Large\n" } by decide]
            iexact Hw
          isplitr
          · ipureintro; decide
          · iapply tooLong i { r with body := got } f _ Hrouting long
        · subst Hok
          wp_auto
          iapply HΦ
          iframe HR
          iright; iright; iexact Hlost

end github_com.iasakura.wandler

end proof

end Perennial
