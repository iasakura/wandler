/-
What the code that serves a connection of HTTP/1.1 needs of the invariant of its server.

`serveRequests` is called by `Serve`, whose connections all speak HTTP/1.1, and by `ServeAll`, whose
clients choose the version. The two keep different invariants: `httpInv` is about `httpOf`, and
`httpInvAll` about `historyOf`. `Http1Conn` is what `serveRequests` uses of either: the operations
of package tcp on a connection, with what they take and give, and the turn of a request. So
`serveRequests` is proved once (`wp_serveRequests` in `Wandler/Proof/Serve.lean`).

`Http1Conn.ofInv` is this for `httpInv`. It is the theorems of `Wandler/Proof/Tcp.lean` and
`http_turn`, with nothing added.
-/
module

public import Wandler.Proof.Tcp

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

/-- A server whose invariant is `inv` serves connections of HTTP/1.1 for the contract `C`, with the
limits `limits`. `own c rs ss` says that the bytes received on the connection with the number `c`
are `rs` and those sent are `ss`, and only its owner can change either. Each field is a theorem of
`Wandler/Proof/Tcp.lean` or of `Wandler/Framework/Steps.lean`, with `inv` for `httpInvAt` and `own`
for `ownConn`. -/
structure Http1Conn (limits : Limits) (C : StreamContract GF) where
  inv : IProp GF
  own : w64 → Bytes → Bytes → IProp GF
  persistent : Persistent inv
  /-- `wp_Read`: the bytes bring the requests that they complete, each with its `queued`. -/
  read : ∀ (c max : w64) (rs ss : Bytes),
    {{ inv ∗ own c rs ss }}
      (App (App (Val (@! tcp.Read)) (Val #c)) (Val #max))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
        if ok then own c (rs ++ d) ss ∗
          [∗list] k ↦ m ∈ newRequests limits rs d,
            C.given ⟨tcpConn GF c, (requests limits rs).length + k⟩ m
        else own c rs ss }}
  /-- `wp_Write`: the piece `d` of the response `v` to the message `m`, which is the oldest without
  one. -/
  write : ∀ (c : w64) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
      (m : Except Refusal Wandler.Request) (v : Response) (ended : Bool), (b = [] → ended = true) →
    Sent limits rs buf ss n told → Renders (questionOf m) v (a ++ d ++ b) →
    (requests limits rs)[n]? = some m → (requests limits buf)[0]? = some m →
    {{ inv ∗ own c rs (ss ++ a) ∗ C.owed ⟨tcpConn GF c, n⟩ v ended m }}
      (App (App (Val (@! tcp.Write)) (Val #c)) (Val #(d : GoString)))
    {{ (ok : Bool), RET #ok;
        if ok then own c rs (ss ++ a ++ d) ∗ (⌜b = []⌝ ∨ C.owed ⟨tcpConn GF c, n⟩ v ended m)
        else True }}
  /-- `wp_Write_continue`: `continueResponse`, to a client that may wait for it. -/
  writeContinue : ∀ (c : w64) (rs buf ss : Bytes) (n : Nat),
    Sent limits rs buf ss n false → Wandler.expectsContinue limits buf = true →
    {{ inv ∗ own c rs ss }}
      (App (App (Val (@! tcp.Write)) (Val #c)) (Val #(Wandler.continueResponse : GoString)))
    {{ (ok : Bool), RET #ok; if ok then own c rs (ss ++ Wandler.continueResponse) else True }}
  /-- `wp_Close` -/
  close : ∀ c : w64,
    {{ inv }} (App (Val (@! tcp.Close)) (Val #c)) {{ RET #(); (True : IProp GF) }}
  /-- `http_turn`: the turn of the request `n`, when as many responses were sent. -/
  turn : ∀ (c : w64) (rs buf ss : Bytes) (n : Nat) (told : Bool) (r : Wandler.Request),
    Sent limits rs buf ss n told → (requests limits rs)[n]? = some (.ok r) →
    ⊢ inv -∗ own c rs ss -∗ C.queued ⟨tcpConn GF c, n⟩ r -∗ £ 1 ={⊤}=∗
      own c rs ss ∗ C.pre ⟨tcpConn GF c, n⟩ r

attribute [instance] Http1Conn.persistent

/-- A server that keeps `httpInvAt limits γ C` serves connections of HTTP/1.1. -/
def Http1Conn.ofInv (limits : Limits) (C : StreamContract GF) (γ : GName) :
    Http1Conn limits C where
  inv := httpInvAt limits γ C
  own c rs ss := ownConn γ (tcpConn GF c) rs ss
  persistent := inferInstance
  read := wp_Read limits C γ
  write c rs buf ss a d b n told m v ended last hss hr hm hbuf :=
    wp_Write limits C γ c rs buf ss a d b n told m v ended last hss hr hm hbuf
  writeContinue c rs buf ss n hss expects := wp_Write_continue limits C γ c rs buf ss n hss expects
  close := wp_Close limits C γ
  turn c rs buf ss n told r hss hm := http_turn limits C γ (tcpConn GF c) rs buf ss n told r hss hm

theorem Http1Conn.ofInv_inv (limits : Limits) (C : StreamContract GF) (γ : GName) :
    (Http1Conn.ofInv limits C γ).inv = httpInvAt limits γ C := rfl

theorem Http1Conn.ofInv_own (limits : Limits) (C : StreamContract GF) (γ : GName) (c : w64)
    (rs ss : Bytes) :
    (Http1Conn.ofInv limits C γ).own c rs ss = ownConn γ (tcpConn GF c) rs ss := rfl

end github_com.iasakura.wandler

end proof

end Perennial
