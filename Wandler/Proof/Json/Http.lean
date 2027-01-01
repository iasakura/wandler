/-
The Go functions that handlers use for JSON: `json.Body` is `Request.json`, and `json.Respond` gives
`Response.json` (`Wandler/Json/Http.lean`).
-/
module

public import Wandler.Json.Http
public import Wandler.Proof.MediaType
public import Wandler.Proof.Json.Encode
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

end github_com.iasakura.wandler.json

end proof

end Perennial
