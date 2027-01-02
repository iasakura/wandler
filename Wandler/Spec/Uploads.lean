/-
The specification of `wandler.ServeUploads`, for handlers that read the body of a request while it
arrives. It is proved in `Wandler/Proof/Uploads.lean`.
-/
module

public import Wandler.Framework.Uploads
public import Wandler.Spec.Serve

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

/-- What a handler must have to give the whole `response` to the request `i`, if it has read all of
it: `r`. -/
def _root_.Wandler.UploadContract.mayGive (C : UploadContract GF) (i : ReqId)
    (r : Wandler.Request) (response : Response) (ended : Bool) : IProp GF :=
  C.toStream.mayGive i r response ended

/-- What a handler must have to give `response` if it has read only `seen` of the request. `C` is
about what clients get of it, as in `StreamContract.mayGive`. -/
def _root_.Wandler.UploadContract.mayGiveEarly (C : UploadContract GF) (i : ReqId)
    (seen : Wandler.Request) (response : Response) : IProp GF :=
  C.early i seen (response.onWire seen.method)

/-- What `body.Read()` does for the handler of the request `i`, whose head is that of `r`.

`reading got` says that the handler has read `got`, which is the beginning of the body. `Read` returns
the next part, and a `uint64` can count the bytes that it has returned so far. At the end of the body it returns "" and true, and then `got` is the whole body: the
handler gets `C.pre`, and from now on it may call `Flush`. `taken got` is what the server needs to go
on, as in `ownStreamWriter`. If the rest of the body will not come, `Read` returns false, and the handler
gets `lost`. It is enough to return. The server chooses `reading`, `taken` and `lost`. -/
def canRead (C : UploadContract GF) (i : ReqId) (r : Wandler.Request)
    (reading : (got : Bytes) → IProp GF) (taken : (got : Bytes) → Option Response → IProp GF)
    (lost : IProp GF) (w body : Loc) : IProp GF :=
  iprop(□ ∀ got : Bytes,
    {{ reading got }}
      (App (Val (body @!! go.GoType.PointerType github_com.iasakura.wandler.Upload.ty @!! go!"Read"))
        (Val #()))
    {{ (part : GoString) (ok : Bool), RET (PairV #part #ok);
        (⌜ok = true ∧ part ≠ [] ∧ (got ++ part).length < 2 ^ 64⌝ ∗ reading (got ++ part)) ∨
        (⌜ok = true ∧ part = []⌝ ∗ C.pre i { r with body := got } ∗ taken got none ∗
          canFlush C.mayGive i { r with body := got } (taken got) lost w) ∨
        (⌜ok = false⌝ ∗ lost) }})

instance canRead_persistent (C : UploadContract GF) (i : ReqId) (r : Wandler.Request)
    (reading : Bytes → IProp GF) (taken : Bytes → Option Response → IProp GF) (lost : IProp GF)
    (w body : Loc) : Persistent (canRead C i r reading taken lost w body) := by
  unfold canRead; infer_instance

/-- `h.ServeUpload` answers any request, of which the head has arrived. It gets the request `r`
without its body, and may read the body with `canRead`. When it returns, one of three is the case:

* It has read the whole body, `got`, and given the whole response. It may have sent parts of it with
  `Flush`.
* It has read only `got`, and gives the whole response all the same. It has not called `Flush`.
* The rest of the body does not come, or the client is gone.

Each call gets a share of `R`, and gives it back, as in `isStreamHandler`. -/
def isUploadHandler (R : Qp → IProp GF) (C : UploadContract GF) (h : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ (w p body : Loc) (i : ReqId) (r : Wandler.Request) (q : Qp)
      (reading : Bytes → IProp GF) (taken : Bytes → Option Response → IProp GF) (lost : IProp GF),
    {{ ownRequest p r ∗ ⌜r.body = []⌝ ∗ ownWriter w .initial ∗ reading [] ∗
        canRead C i r reading taken lost w body ∗ R q }}
      (App (App (App (Val #(methods h.ty go!"ServeUpload" h.v)) (Val #w)) (Val #p)) (Val #body))
    {{ RET #();
        ((∃ (got : Bytes) (response : Response) (flushed : Bool),
            ownStreamWriter (taken got) flushed w response ∗ ⌜response.Valid⌝ ∗
              C.mayGive i { r with body := got } response true) ∨
          (∃ (got : Bytes) (response : Response),
            reading got ∗ ownWriter w response ∗ ⌜response.Valid⌝ ∗
              C.mayGiveEarly i { r with body := got } response) ∨
          lost) ∗ R q }})

instance isUploadHandler_persistent (R : Qp → IProp GF) (C : UploadContract GF)
    (h : GoInterfaceOk) : Persistent (isUploadHandler R C h) := by
  unfold isUploadHandler; infer_instance

/-- `ServeUploads(l, h, config)`, for any application `C` that `h` implements, keeps
`uploadInv (limitsOf config) C`: at every step while it runs, and also after it has returned. So by
`uploadInv_good`, at any moment of any run, `C.inv` accepts the history with arriving requests
(`uploadsOf`), and the history of the complete ones is well-formed. `R` and `isLog` are as in
`Serve.returns_spec`.

It is a safety property, as `Serve.spec`. It does not say how much memory the server needs. -/
abbrev github_com.iasakura.wandler.ServeUploads.spec : Prop :=
  ∀ (R : Qp → IProp GF) [Fractional R] (C : UploadContract GF) (l : w64) (h : GoInterfaceOk)
      (config : Config),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isUploadHandler R C h ∗ isLog config.Log' ∗ uploadInv (limitsOf config) C ∗ R 1 }}
      (App (App (App (Val (@! ServeUploads)) (Val #l)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); R 1 }}

end spec

end Perennial
