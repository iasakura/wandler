/-
The specification of `wandler.ServeAllUploads`, which is `ServeUploads` for clients that speak
  HTTP/1.1 or
HTTP/2. It is proved in `Wandler/Proof/ServeAllUploads.lean`.

It is the specification of `ServeUploads` (`Wandler/Spec/Uploads.lean`) with two differences: the
  application
picks an `UploadAllContract`, which does not rely on the order of HTTP/1.1, and the invariant is
`uploadInvAll`, which is about `uploadsAllOf`. The handlers are the same (`isUploadHandler`).
-/
module

public import Wandler.Framework.UploadsAll
public import Wandler.Spec.Uploads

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

/-- `ServeAllUploads(l, h, config)`, for any application `C` that `h` implements, keeps
`uploadInvAll (limitsOf config) C`: at every step while it runs, and also after it has returned. So by
`uploadInvAll_good`, at any moment of any run, `C.inv` accepts the history with arriving requests, in
  which
each connection is read in the version that its client speaks (`uploadsAllOf`), and the history of the
complete requests is well-formed. `R` and `isLog` are as in `Serve.returns_spec`.

`C` is an `UploadAllContract`: on a connection of HTTP/2 the requests are read and answered at the
  same time,
so an application may not rely on the order of HTTP/1.1.

It is a safety property, as `Serve.spec`. It does not say how much memory the server needs. -/
abbrev github_com.iasakura.wandler.ServeAllUploads.spec : Prop :=
  ∀ (R : Qp → IProp GF) [Fractional R] (C : UploadAllContract GF) (l : w64) (h : GoInterfaceOk)
      (config : Config),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isUploadHandler R C.toUpload h ∗ isLog config.Log' ∗ uploadInvAll (limitsOf config) C ∗ R 1 }}
      (App (App (App (Val (@! ServeAllUploads)) (Val #l)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); R 1 }}

end spec

end Perennial
