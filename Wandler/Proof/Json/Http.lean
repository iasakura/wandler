/-
The Go functions that handlers use for JSON: `json.Body` is `Request.json`, `json.Respond` gives `Response.json`, and
`json.RespondError` gives `errorResponse` and `json.RespondHealth` gives `healthResponse` (`Wandler/Json/Http.lean`). `json.ArrayOf` makes an array from a function
that gives its elements.
-/
module

public import Wandler.Json.Http
public import Wandler.Proof.Health
public import Wandler.Proof.MediaType
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Encode
public import Wandler.Proof.Json.Lists
public import Wandler.Proof.Json.Parse
public import Wandler.Proof.Writer

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.json.Assumptions]

namespace github_com.iasakura.wandler.json

open github_com.iasakura.wandler

/-- `json.Body(r)` returns the value `Request.json`, if there is one. -/
theorem wp_Body (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }} (App (Val (@! Body)) (Val #p))
    {{ (v : Value) (ok : Bool), RET (PairV #v #ok);
        ownRequest p r ∗
        match r.json with
        | some json => ⌜ok = true⌝ ∗ isValue v json
        | none => ⌜ok = false⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply wp_Request_HasType $$ [$Hr] as Hr
  rw [Wandler.Request.json, show Wandler.Json.mediaType = go!"application/json" by decide]
  cases r.hasType go!"application/json" with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %false
    iframe Hr
    rw [ite_eq_right (by decide)]
    ipureintro; rfl
  | true =>
    unfold ownRequest
    icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
    wp_auto
    wp_apply wp_Parse as %v %ok Hv
    iapply HΦ $$ %v %ok
    rw [ite_eq_left rfl, show Wandler.Json.maxDepth = 128 from rfl]
    iframe Hv
    iexists fields, addr
    iframe

/-- `json.Respond(w, status, v)` adds to a response what makes the first one `Response.json`. -/
theorem wp_Respond_add (w : Loc) (response : Response) (status : Nat) (v : Value) (value : Json)
    (hstatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w response ∗ isValue v value : IProp GF) }}
      (App (App (App (Val (@! Respond)) (Val #w)) (Val #(W64 (status : Int)))) (Val #v))
    {{ RET #(); ownWriter w { response with
        status := status
        fields := response.fields ++ (Response.json status value).fields
        body := response.body ++ value.encode } }} := by
  wp_start as ⟨Hw, #Hv⟩
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ status hstatus $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Content-Type", go!"application/json"⟩
    (by decide +kernel) $$ [$Hw] as Hw
  wp_apply wp_Value_Encode $$ [$Hv]
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  iapply HΦ
  rw [Response.json, show (⟨ascii "content-type", Json.mediaType⟩ : Wandler.Field) =
    ⟨Bytes.toLower go!"Content-Type", go!"application/json"⟩ by decide +kernel]
  iframe

/-- A handler that only calls `json.Respond(w, status, v)` gives the response `Response.json`. -/
theorem wp_Respond (w : Loc) (status : Nat) (v : Value) (value : Json)
    (hstatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial ∗ isValue v value : IProp GF) }}
      (App (App (App (Val (@! Respond)) (Val #w)) (Val #(W64 (status : Int)))) (Val #v))
    {{ RET #(); ownWriter w (Response.json status value) }} :=
  wp_Respond_add w .initial status v value hstatus

/-- `json.RespondError(w, status, message)` gives the response `errorResponse`. -/
theorem wp_RespondError (w : Loc) (status : Nat) (message : GoString)
    (hstatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial : IProp GF) }}
      (App (App (App (Val (@! RespondError)) (Val #w)) (Val #(W64 (status : Int)))) (Val #message))
    {{ RET #(); ownWriter w (errorResponse status message) }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_String as %text #Htext
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_Object _ _ _ [(go!"error", .string message)] $$ [$Hsl] as %v #Hv
  · iapply areMembers_cons
    iframe Htext
    iapply areMembers_nil
  wp_apply wp_Respond w status v _ hstatus $$ [$Hw $Hv] as Hw
  iapply HΦ
  rw [errorResponse, show ascii "error" = go!"error" from rfl]
  iframe Hw

/-- `json.RespondHealth(w, health)` gives one of the two responses `healthResponse`. -/
theorem wp_RespondHealth [HasExt tcpExt] (w health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ wandler.isHealth health ∗
        ownWriter w .initial }}
      (App (App (Val (@! RespondHealth)) (Val #w)) (Val #health))
    {{ (serving : Bool), RET #(); ownWriter w (healthResponse serving) }} := by
  iintro %Φ ⟨#Hpkg, #Hhealth, Hw⟩ HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply wandler.wp_Health_Serving $$ [$Hhealth] as %serving _
  cases serving with
  | false =>
    wp_auto
    wp_apply wp_RespondError w 503 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %false
    rw [show healthResponse false = errorResponse 503 go!"try again" from rfl]
    iexact Hw
  | true =>
    wp_auto
    wp_apply wp_Bool as %yes #Hyes
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_Object _ _ _ [(go!"healthy", .bool true)] $$ [$Hsl] as %object #Hobject
    · iapply areMembers_cons
      iframe Hyes
      iapply areMembers_nil
    wp_apply wp_Respond w 200 object _ (by omega) $$ [$Hw $Hobject] as Hw
    iapply HΦ $$ %true
    rw [show healthResponse true = .json 200 (.object [(go!"healthy", .bool true)]) from rfl]
    iexact Hw

/-- `json.ArrayOf(length, element)` is the array `elements`, if `element(i)` is the element `i`. What `element` needs
is `R`, such as the slice that it reads. -/
theorem wp_ArrayOf (length : w64) (element : GoFunc) (elements : List Json) (R : IProp GF)
    (same : elements.length = uint.nat length) :
    {{ R ∗ □ (∀ (i : w64) (json : Json), ⌜elements[uint.nat i]? = some json⌝ -∗
        {{ R }} (App (Val #element) (Val #i)) {{ (v : Value), RET #v; R ∗ isValue v json }}) }}
      (App (App (Val (@! ArrayOf)) (Val #length)) (Val #element))
    {{ (v : Value), RET #v; R ∗ isValue v (.array elements) }} := by
  wp_start as ⟨HR, #Helement⟩
  wp_auto
  ihave HI : (∃ (done : Nat) (sl : GoSlice) (vs : List Value),
      "i" ∷ i_ptr ↦ W64 (done : Int) ∗ "elements" ∷ elements_ptr ↦ sl ∗
      "Hvalues" ∷ sl ↦* vs ∗ "Hcap" ∷ ownSliceCap Value sl (DFrac.own 1) ∗
      "#Hvs" ∷ areElements vs (elements.take done) ∗ "HR" ∷ R ∗
      "%Hdone" ∷ ⌜done ≤ elements.length⌝ : IProp GF) $$ [i elements HR]
  · iexists 0, slice.nil, []
    rw [show (zero_val GoSlice) = slice.nil from rfl]
    iframe
    isplitr
    · unfold named; iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    isplitr
    · rw [List.take_zero, areElements]; ipureintro; rfl
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases more : done < elements.length
  rotate_left
  · obtain rfl : done = elements.length := by omega
    rw [decide_false_of (by word), ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    rw [List.take_length]
    wp_apply wp_Array $$ [$Hvalues $Hvs] as %v #Hv
    iapply HΦ
    iframe HR Hv
  rw [decide_true_of (by word), ite_eq_left rfl]
  wp_auto
  wp_apply Helement $$ %_ %elements[done] [] [$HR] as %v ⟨HR, #Hv⟩
  · ipureintro
    rw [show uint.nat (W64 (done : Int)) = done by word]; exact List.getElem?_eq_getElem more
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %one ⟨Hone, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hvalues $Hcap $Hone] as %sl' ⟨Hvalues, Hcap, -⟩
  wp_for_post
  iframe
  iexists done + 1, sl', vs ++ [v]
  rw [show W64 ((done + 1 : Nat) : Int) = W64 (done : Int) + W64 1 by word, ← List.take_append_getElem more]
  iframe
  isplitl
  · unfold named
    iapply areElements_snoc
    iframe Hvs
    iexact Hv
  ipureintro; exact more

end github_com.iasakura.wandler.json

end proof

end Perennial
