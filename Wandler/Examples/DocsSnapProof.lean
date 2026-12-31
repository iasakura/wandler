/-
The handlers of examples/docssnap/docssnap.go run the transactions of
`Wandler/Examples/DocsSnap.lean`.

The model of the server is `DocsSnap.snapDocs`: a database with snapshot isolation, and for each
request a transaction that is tried up to `retries + 1` times. Nobody owns the state of the model:
it is in an invariant with the state of the database (`Snapshot.inDatabase`). A handler takes the
actions `begin` and `commit` of each try at the steps of `snapkv.Begin` and `snapkv.Commit`.

A try is proved in three parts. `Begin` gives a transaction with a snapshot, or without one. The
reads say what they return if the transaction still has its snapshot (`SnapTxn.Read`); the code
goes the same way whether it has or not. `finish` commits: if it says that the transaction is
committed, the transaction had its snapshot, so what the code read is what the model's transaction
decided from.
-/
module

public import Wandler.Examples.DocsSnap
public import Wandler.Examples.DocsProof
public import Wandler.Proof.SnapKv
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.docssnap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.docssnap

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt snapExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.docssnap.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.examples.docssnap :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.examples.docssnap :=
  build_get_is_pkg_init_wf

/-! ## What a `Server` is -/

variable (store : SnapStore) (names : AppNames)

/-- What a request does with the database: its transactions, each tried up to four times. -/
abbrev procedure (request : Wandler.Request) :
    Procedure (Snapshot.Action SnapKey (Option GoString))
      (Snapshot.Result SnapKey (Option GoString) Docs.Token) :=
  Snapshot.lower 3 (DocsSnap.transactions request)

/-- The application that the server follows, when the database holds `store` at the start. -/
abbrev app : Wandler.App := Snapshot.app store procedure

/-- `f()` does not return. -/
def isStop (f : GoFunc) : IProp GF :=
  iprop(□ {{ True }} (App (Val #f) (Val #())) {{ RET #(); False }})

instance isStop_persistent (f : GoFunc) : Persistent (isStop (GF := GF) f) := by
  unfold isStop; infer_instance

def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : Server),
    "#Hs" ∷ s ↦□ server ∗
    "#HnewToken" ∷ examples.docs.isTokenSource server.newToken' ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Happ" ∷ (app store).isApp names ∗
    "#Hdb" ∷ Snapshot.inDatabase store procedure names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) store names s) := by
  unfold isServer named; infer_instance

theorem wp_forbid (w : Loc) (v : Response) :
    {{ (ownWriter w v : IProp GF) }} (App (Val (@! forbid)) (Val #w))
    {{ RET #(); ownWriter w { v with status := 403, body := v.body ++ ascii "Forbidden\n" } }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w v 403 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  rw [show ascii "Forbidden\n" = go!"Forbidden\n" from rfl]
  iapply HΦ $$ Hw

theorem isServer_database (s : Loc) :
    ⊢ isServer (GF := GF) store names s -∗
      (app store).isApp names ∗ Snapshot.inDatabase store procedure names := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iframe #

/-- `finish` ends a try of the transaction `body` of the model (`snapkv.wp_Commit`). It does not
return when the database does not say whether it committed. Besides whether the transaction is
committed, it returns whether `i` is less than the number of retries. -/
theorem wp_finish (s : Loc) (requestId : ReqId)
    (body : Transaction SnapKey (Option GoString) Docs.DocResult)
    (next : Option Docs.DocResult → Procedure (Snapshot.Action SnapKey (Option GoString))
      (Snapshot.Result SnapKey (Option GoString) Docs.Token))
    (otherwise : Procedure (Snapshot.Action SnapKey (Option GoString))
      (Snapshot.Result SnapKey (Option GoString) Docs.Token))
    (t i : w64) (snapshot : Option (Nat × SnapStore)) (txn : SnapTxn)
    (outcome : Docs.DocResult) (tries : txn.Tries snapshot body outcome) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docssnap ∗
        isServer store names s ∗ snapTxn t txn ∗
        (app store).remaining names requestId
          (Snapshot.attemptAfter body next DocsSnap.stopped otherwise
            (Snapshot.beginResult snapshot)) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"finish")) (Val #t)) (Val #i))
    {{ (committed : Bool), RET (PairV #committed #(decide (uint.Z i < uint.Z (W64 3))));
        (app store).remaining names requestId
          (if committed then next (some outcome) else otherwise) }} := by
  wp_start as ⟨#Hserver, Ht, Hleft⟩
  unfold isServer
  iNamed Hserver
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  wp_apply snapkv.wp_Commit store procedure names body next DocsSnap.stopped otherwise requestId
    t snapshot txn outcome tries $$ [$Hdb $Happ $Ht $Hleft] as %code Hout
  have isUnknown : decide (snapCommitted = W64 2) = false ∧ decide (snapFailed = W64 2) = false ∧
      decide (snapUnknown = W64 2) = true := by decide
  icases Hout with (⟨%Hc, Hleft⟩ | ⟨%Hf, Hleft⟩ | ⟨%Hu, Hleft⟩)
  · subst Hc
    rw [isUnknown.1]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexact Hleft
  · subst Hf
    rw [isUnknown.2.1]
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  · subst Hu
    rw [isUnknown.2.2]
    wp_auto
    unfold isStop
    wp_apply Hstop as %Hfalse
    exact Hfalse.elim

/-! ## The transactions -/

theorem wp_logoutIn (t : w64) (token : GoString) (snapshot : Option (Nat × SnapStore)) :
    {{ (snapTxn t { snapshot := snapshot } : IProp GF) }}
      (App (App (Val (@! logoutIn)) (Val #t)) (Val #token))
    {{ (valid : Bool) (txn : SnapTxn), RET #valid; snapTxn t txn ∗
        ⌜txn.Tries snapshot (DocsSnap.logoutTransaction token)
          (if valid then .done else .denied)⌝ }} := by
  wp_start as Ht
  wp_auto
  wp_apply snapkv.wp_Get $$ [$Ht] as %seen %after ⟨Ht, %Hread⟩
  have empty : after.writes = ∅ := Hread.writes
  cases seen with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    iapply HΦ $$ %false %after
    iframe Ht
    ipureintro
    refine .of_read Hread rfl fun view absent => ?_
    rw [DocsSnap.logoutTransaction_denied (DocsSnap.sessionIn_invalid (.inl absent)), empty]
    exact ⟨rfl, rfl⟩
  | some session =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    by_cases Hempty : session = []
    · rw [decide_true_of Hempty]
      wp_auto
      iapply HΦ $$ %false %after
      iframe Ht
      ipureintro
      refine .of_read Hread rfl fun view isEmpty => ?_
      rw [DocsSnap.logoutTransaction_denied
        (DocsSnap.sessionIn_invalid (.inr (isEmpty.trans (congrArg some Hempty)))), empty]
      exact ⟨rfl, rfl⟩
    rw [decide_false_of Hempty]
    wp_auto
    wp_apply snapkv.wp_Put $$ [$Ht] as Ht
    iapply HΦ $$ %true %_
    iframe Ht
    ipureintro
    refine .of_read Hread rfl fun view valid => ?_
    rw [DocsSnap.logoutTransaction_done (DocsSnap.sessionIn_valid valid Hempty)]
    exact ⟨by rw [SnapTxn.write, empty]; rfl, rfl⟩

/-! ## The handlers -/

/-- `call` answers the request `requestId` on `w` as `left` says. -/
abbrev Answers (s w : Loc)
    (left : Procedure (Snapshot.Action SnapKey (Option GoString))
      (Snapshot.Result SnapKey (Option GoString) Docs.Token))
    (call : Expr) : Prop :=
  ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docssnap ∗
        isServer store names s ∗ ownWriter w .initial ∗
        (app store).remaining names requestId left }}
      call
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app store).remaining names requestId (.respond response) }}

theorem wp_logout (s w : Loc) (token : GoString) :
    Answers (GF := GF) store names s w
      (Snapshot.lower 3 ((Docs.logoutProcedure token).carryOut DocsSnap.carryOut))
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"logout")) (Val #w))
        (Val #token)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  rw [DocsSnap.lower_logout]
  icases isServer_database store names s $$ Hserver with ⟨#Happ, #Hdb⟩
  wp_auto
  ihave HI : (∃ (i : w64) (left : Nat), "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷ ⌜uint.nat i + left = 3⌝ ∗
      "Hw" ∷ ownWriter w .initial ∗
      "Hleft" ∷ (app store).remaining names requestId
        (Snapshot.transact (DocsSnap.logoutTransaction token) DocsSnap.logoutNext
          DocsSnap.stopped left) : IProp GF) $$ [i Hw Hleft]
  · iexists _, 3
    iframe
    ipureintro; rfl
  wp_for HI
  rw [Snapshot.transact_eq]
  wp_apply snapkv.wp_Begin store procedure names requestId _ $$ [$Hdb $Happ $Hleft]
    as %t %snapshot ⟨Ht, Hleft⟩
  wp_apply wp_logoutIn $$ [$Ht] as %valid %txn ⟨Ht, %Htries⟩
  wp_apply wp_finish store names s requestId _ _ _ t i snapshot txn _ Htries
    $$ [$Hpkg $Hserver $Ht $Hleft] as %committed Hleft
  cases committed with
  | true =>
    simp only [↓reduceIte]
    wp_auto
    cases valid with
    | true =>
      simp only [↓reduceIte, DocsSnap.logoutNext]
      wp_auto
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      wp_for_post
      iapply HΦ $$ %{ status := 200, body := ascii "Logged out\n" }
      iframe
      ipureintro; decide
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DocsSnap.logoutNext]
      wp_auto
      wp_apply wp_forbid $$ [$Hw] as Hw
      wp_for_post
      iapply HΦ $$ %Docs.forbidden
      iframe
      ipureintro; decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    cases left with
    | zero =>
      rw [decide_false_of (by word : ¬ uint.Z i < uint.Z (W64 3))]
      simp only [Snapshot.retry, DocsSnap.logoutNext]
      wp_auto
      wp_apply wp_forbid $$ [$Hw] as Hw
      wp_for_post
      iapply HΦ $$ %Docs.forbidden
      iframe
      ipureintro; decide
    | succ left =>
      rw [decide_true_of (by word : uint.Z i < uint.Z (W64 3))]
      simp only [Snapshot.retry]
      wp_auto
      wp_for_post
      iframe
      iexists _, left
      iframe
      ipureintro; word

end proof

end github_com.iasakura.wandler.examples.docssnap

end Perennial
