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

theorem isServer_newToken (s : Loc) :
    ⊢ isServer (GF := GF) store names s -∗
      ∃ server : Server, s ↦□ server ∗ examples.docs.isTokenSource server.newToken' := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #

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

omit [HasExt tcpExt] [HasExt snapExt] package_sem in
/-- `value[1:]`. -/
theorem slice_from_one {value : GoString} {e : Expr} (h : value.length < 2 ^ 63)
    (ne : value ≠ []) :
    (if 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z (W64 (value.length : Int)) ∧
        sint.Z (W64 (value.length : Int)) ≤ (value.length : Int) then
      Val #(List.take (sint.nat (W64 (value.length : Int)) - 1) (List.drop 1 value))
      else e) = Val #(value.drop 1) := by
  have hs : sint.Z (W64 (value.length : Int)) = (value.length : Int) := by word
  have h1 : sint.Z (W64 1) = 1 := by word
  have hpos : 1 ≤ value.length := by cases value <;> simp_all
  rw [ite_eq_left (by omega), show sint.nat (W64 (value.length : Int)) = value.length by word,
    List.take_of_length_le (by simp)]

/-- `reader` reads the session of the token and the row of its user in the table of the document:
what `DocsSnap.readerIn` finds in the snapshot. -/
theorem wp_reader (t : w64) (token doc : GoString) (txn : SnapTxn) :
    {{ (snapTxn t txn : IProp GF) }}
      (App (App (App (Val (@! reader)) (Val #t)) (Val #token)) (Val #doc))
    {{ (session mark : GoString) (allowed : Bool) (after : SnapTxn),
        RET (PairV (PairV #session #mark) #allowed);
        snapTxn t after ∗
        ⌜txn.Read after fun view : SnapStore =>
          DocsSnap.readerIn view token doc = if allowed then some (session, mark) else none⌝ ∗
        ⌜allowed = true → session ≠ []⌝ }} := by
  wp_start as Ht
  wp_auto
  wp_apply snapkv.wp_Get $$ [$Ht] as %seen %middle ⟨Ht, %Hsession⟩
  cases seen with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    iapply HΦ $$ %(go!"") %(go!"") %false %middle
    iframe Ht
    ipureintro
    exact ⟨Hsession.mono fun view absent =>
      DocsSnap.readerIn_invalid (DocsSnap.sessionIn_invalid (.inl absent)), fun h => nomatch h⟩
  | some session =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    by_cases Hempty : session = []
    · rw [decide_true_of Hempty]
      wp_auto
      iapply HΦ $$ %(go!"") %(go!"") %false %middle
      iframe Ht
      ipureintro
      exact ⟨Hsession.mono fun view isEmpty =>
        DocsSnap.readerIn_invalid
          (DocsSnap.sessionIn_invalid (.inr (isEmpty.trans (congrArg some Hempty)))),
        fun h => nomatch h⟩
    rw [decide_false_of Hempty]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
    rw [slice_from_one Hlen Hempty]
    wp_auto
    wp_apply snapkv.wp_Get $$ [$Ht] as %reader %after ⟨Ht, %Hreader⟩
    iapply HΦ $$ %session %(reader.getD (go!"")) %reader.isSome %after
    iframe Ht
    ipureintro
    refine ⟨(Hsession.trans Hreader).mono fun view found => ?_, fun _ => Hempty⟩
    obtain ⟨valid, isReader⟩ := found
    have isReader' : view.valueOf (ascii "readers/" ++ doc, session.drop 1) = reader := isReader
    rw [DocsSnap.readerIn_of_session (DocsSnap.sessionIn_valid valid Hempty), isReader']
    cases reader <;> rfl

/-- `keep` notes the two rows that `reader` read, as they are. -/
theorem wp_keep (t : w64) (token doc session mark : GoString) (txn : SnapTxn)
    (nonempty : session ≠ []) :
    {{ (snapTxn t txn : IProp GF) }}
      (App (App (App (App (App (Val (@! keep)) (Val #t)) (Val #token)) (Val #doc)) (Val #session))
        (Val #mark))
    {{ RET #(); snapTxn t
        ((txn.write (go!"sessions", token) (some session)).write
          (go!"readers/" ++ doc, session.drop 1) (some mark)) }} := by
  wp_start as Ht
  wp_auto
  wp_apply snapkv.wp_Put $$ [$Ht] as Ht
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
  rw [slice_from_one Hlen nonempty]
  wp_auto
  wp_apply snapkv.wp_Put $$ [$Ht] as Ht
  iapply HΦ $$ Ht

theorem wp_readIn (t : w64) (token doc : GoString) (snapshot : Option (Nat × SnapStore)) :
    {{ (snapTxn t { snapshot := snapshot } : IProp GF) }}
      (App (App (App (Val (@! readIn)) (Val #t)) (Val #token)) (Val #doc))
    {{ (content : GoString) (allowed : Bool) (txn : SnapTxn), RET (PairV #content #allowed);
        snapTxn t txn ∗
        ⌜txn.Tries snapshot (DocsSnap.readTransaction token doc)
          (if allowed then .content content else .denied)⌝ }} := by
  wp_start as Ht
  wp_auto
  wp_apply wp_reader $$ [$Ht] as %session %mark %allowed %middle ⟨Ht, %Hreader, -⟩
  wp_apply snapkv.wp_Get $$ [$Ht] as %seen %after ⟨Ht, %Hcontent⟩
  iapply HΦ $$ %(seen.getD (go!"")) %allowed %after
  iframe Ht
  ipureintro
  have empty : after.writes = ∅ := (Hreader.trans Hcontent).writes
  refine .of_read (Hreader.trans Hcontent) rfl fun view found => ?_
  obtain ⟨isReader, isContent⟩ := found
  have isContent' : view.valueOf (ascii "contents", doc) = seen := isContent
  cases allowed with
  | true =>
    rw [DocsSnap.readTransaction_allowed isReader, empty, isContent']
    exact ⟨rfl, rfl⟩
  | false =>
    rw [DocsSnap.readTransaction_denied isReader, empty]
    exact ⟨rfl, rfl⟩

theorem wp_shareIn (t : w64) (token doc user : GoString) (snapshot : Option (Nat × SnapStore)) :
    {{ (snapTxn t { snapshot := snapshot } : IProp GF) }}
      (App (App (App (App (Val (@! shareIn)) (Val #t)) (Val #token)) (Val #doc)) (Val #user))
    {{ (allowed : Bool) (txn : SnapTxn), RET #allowed; snapTxn t txn ∗
        ⌜txn.Tries snapshot (DocsSnap.shareTransaction token doc user)
          (if allowed then .done else .denied)⌝ }} := by
  wp_start as Ht
  wp_auto
  wp_apply wp_reader $$ [$Ht] as %session %mark %allowed %after ⟨Ht, %Hreader, %Hnonempty⟩
  have empty : after.writes = ∅ := Hreader.writes
  cases allowed with
  | false =>
    wp_auto
    iapply HΦ $$ %false %after
    iframe Ht
    ipureintro
    refine .of_read Hreader rfl fun view isReader => ?_
    rw [DocsSnap.shareTransaction_denied isReader, empty]
    exact ⟨rfl, rfl⟩
  | true =>
    wp_auto
    wp_apply wp_keep t token doc session mark after (Hnonempty rfl) $$ [$Ht] as Ht
    wp_apply snapkv.wp_Put $$ [$Ht] as Ht
    iapply HΦ $$ %true %_
    iframe Ht
    ipureintro
    refine .of_read Hreader rfl fun view isReader => ?_
    rw [DocsSnap.shareTransaction_allowed isReader]
    exact ⟨by simp only [SnapTxn.write, empty]; rfl, rfl⟩

theorem wp_unshareIn (t : w64) (token doc user : GoString)
    (snapshot : Option (Nat × SnapStore)) :
    {{ (snapTxn t { snapshot := snapshot } : IProp GF) }}
      (App (App (App (App (Val (@! unshareIn)) (Val #t)) (Val #token)) (Val #doc)) (Val #user))
    {{ (allowed : Bool) (txn : SnapTxn), RET #allowed; snapTxn t txn ∗
        ⌜txn.Tries snapshot (DocsSnap.unshareTransaction token doc user)
          (if allowed then .done else .denied)⌝ }} := by
  wp_start as Ht
  wp_auto
  wp_apply wp_reader $$ [$Ht] as %session %mark %allowed %after ⟨Ht, %Hreader, %Hnonempty⟩
  have empty : after.writes = ∅ := Hreader.writes
  cases allowed with
  | false =>
    wp_auto
    iapply HΦ $$ %false %after
    iframe Ht
    ipureintro
    refine .of_read Hreader rfl fun view isReader => ?_
    rw [DocsSnap.unshareTransaction_denied isReader, empty]
    exact ⟨rfl, rfl⟩
  | true =>
    wp_auto
    wp_apply wp_keep t token doc session mark after (Hnonempty rfl) $$ [$Ht] as Ht
    wp_apply snapkv.wp_Delete $$ [$Ht] as Ht
    iapply HΦ $$ %true %_
    iframe Ht
    ipureintro
    refine .of_read Hreader rfl fun view isReader => ?_
    rw [DocsSnap.unshareTransaction_allowed isReader]
    exact ⟨by simp only [SnapTxn.write, empty]; rfl, rfl⟩

theorem wp_loginIn (t : w64) (user password token : GoString)
    (snapshot : Option (Nat × SnapStore)) :
    {{ (snapTxn t { snapshot := snapshot } : IProp GF) }}
      (App (App (App (App (Val (@! loginIn)) (Val #t)) (Val #user)) (Val #password)) (Val #token))
    {{ (allowed : Bool) (txn : SnapTxn), RET #allowed; snapTxn t txn ∗
        ⌜txn.Tries snapshot (DocsSnap.loginTransaction user password token)
          (if allowed then .issued token else .denied)⌝ }} := by
  wp_start as Ht
  wp_auto
  wp_apply snapkv.wp_Get $$ [$Ht] as %expected %middle ⟨Ht, %Hexpected⟩
  wp_apply snapkv.wp_Get $$ [$Ht] as %used %after ⟨Ht, %Hused⟩
  have empty : after.writes = ∅ := (Hexpected.trans Hused).writes
  have denied (reason : ¬ (expected = some password ∧ used = none)) :
      after.Tries snapshot (DocsSnap.loginTransaction user password token) .denied := by
    refine .of_read (Hexpected.trans Hused) rfl fun view found => ?_
    obtain ⟨isExpected, isUsed⟩ := found
    have isExpected' : view.valueOf (ascii "passwords", user) = expected := isExpected
    have isUsed' : view.valueOf (ascii "sessions", token) = used := isUsed
    rw [DocsSnap.loginTransaction_denied (by rw [isExpected', isUsed']; exact reason), empty]
    exact ⟨rfl, rfl⟩
  cases expected with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    iapply HΦ $$ %false %after
    iframe Ht
    ipureintro
    exact denied fun h => nomatch h.1
  | some right =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    by_cases Hpassword : password = right
    case neg =>
      rw [decide_false_of Hpassword]
      wp_auto
      iapply HΦ $$ %false %after
      iframe Ht
      ipureintro
      exact denied fun h => Hpassword (Option.some.inj h.1).symm
    rw [decide_true_of Hpassword]
    subst Hpassword
    wp_auto
    cases used with
    | some other =>
      simp only [Option.isSome_some]
      wp_auto
      iapply HΦ $$ %false %after
      iframe Ht
      ipureintro
      exact denied fun h => nomatch h.2
    | none =>
      simp only [Option.isSome_none]
      wp_auto
      wp_apply snapkv.wp_Put $$ [$Ht] as Ht
      wp_apply snapkv.wp_Put $$ [$Ht] as Ht
      iapply HΦ $$ %true %_
      iframe Ht
      ipureintro
      refine .of_read (Hexpected.trans Hused) rfl fun view found => ?_
      obtain ⟨isExpected, isUsed⟩ := found
      rw [DocsSnap.loginTransaction_allowed isExpected isUsed]
      exact ⟨by simp only [SnapTxn.write, empty]; rfl, rfl⟩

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

theorem wp_read (s w : Loc) (token doc : GoString) :
    Answers (GF := GF) store names s w
      (Snapshot.lower 3 ((Docs.readProcedure token doc).carryOut DocsSnap.carryOut))
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"read")) (Val #w))
        (Val #token)) (Val #doc)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  rw [DocsSnap.lower_read]
  icases isServer_database store names s $$ Hserver with ⟨#Happ, #Hdb⟩
  wp_auto
  ihave HI : (∃ (i : w64) (left : Nat), "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷ ⌜uint.nat i + left = 3⌝ ∗
      "Hw" ∷ ownWriter w .initial ∗
      "Hleft" ∷ (app store).remaining names requestId
        (Snapshot.transact (DocsSnap.readTransaction token doc) DocsSnap.readNext
          DocsSnap.stopped left) : IProp GF) $$ [i Hw Hleft]
  · iexists _, 3
    iframe
    ipureintro; rfl
  wp_for HI
  rw [Snapshot.transact_eq]
  wp_apply snapkv.wp_Begin store procedure names requestId _ $$ [$Hdb $Happ $Hleft]
    as %t %snapshot ⟨Ht, Hleft⟩
  wp_apply wp_readIn $$ [$Ht] as %content %allowed %txn ⟨Ht, %Htries⟩
  wp_apply wp_finish store names s requestId _ _ _ t i snapshot txn _ Htries
    $$ [$Hpkg $Hserver $Ht $Hleft] as %committed Hleft
  cases committed with
  | true =>
    simp only [↓reduceIte]
    wp_auto
    cases allowed with
    | true =>
      simp only [↓reduceIte, DocsSnap.readNext]
      wp_auto
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      wp_for_post
      iapply HΦ $$ %({ status := 200, body := content } : Response)
      iframe
      ipureintro
      exact ⟨by simp, fun _ h => nomatch h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DocsSnap.readNext]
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
      simp only [Snapshot.retry, DocsSnap.readNext]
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

theorem wp_share (s w : Loc) (token doc user : GoString) :
    Answers (GF := GF) store names s w
      (Snapshot.lower 3 ((Docs.shareProcedure token doc user).carryOut DocsSnap.carryOut))
      (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"share")) (Val #w))
        (Val #token)) (Val #doc)) (Val #user)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  rw [DocsSnap.lower_share]
  icases isServer_database store names s $$ Hserver with ⟨#Happ, #Hdb⟩
  wp_auto
  ihave HI : (∃ (i : w64) (left : Nat), "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷ ⌜uint.nat i + left = 3⌝ ∗
      "Hw" ∷ ownWriter w .initial ∗
      "Hleft" ∷ (app store).remaining names requestId
        (Snapshot.transact (DocsSnap.shareTransaction token doc user) DocsSnap.shareNext
          DocsSnap.stopped left) : IProp GF) $$ [i Hw Hleft]
  · iexists _, 3
    iframe
    ipureintro; rfl
  wp_for HI
  rw [Snapshot.transact_eq]
  wp_apply snapkv.wp_Begin store procedure names requestId _ $$ [$Hdb $Happ $Hleft]
    as %t %snapshot ⟨Ht, Hleft⟩
  wp_apply wp_shareIn $$ [$Ht] as %allowed %txn ⟨Ht, %Htries⟩
  wp_apply wp_finish store names s requestId _ _ _ t i snapshot txn _ Htries
    $$ [$Hpkg $Hserver $Ht $Hleft] as %committed Hleft
  cases committed with
  | true =>
    simp only [↓reduceIte]
    wp_auto
    cases allowed with
    | true =>
      simp only [↓reduceIte, DocsSnap.shareNext]
      wp_auto
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      wp_for_post
      iapply HΦ $$ %{ status := 200, body := ascii "Shared\n" }
      iframe
      ipureintro; decide
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DocsSnap.shareNext]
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
      simp only [Snapshot.retry, DocsSnap.shareNext]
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

theorem wp_unshare (s w : Loc) (token doc user : GoString) :
    Answers (GF := GF) store names s w
      (Snapshot.lower 3 ((Docs.unshareProcedure token doc user).carryOut DocsSnap.carryOut))
      (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"unshare")) (Val #w))
        (Val #token)) (Val #doc)) (Val #user)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  rw [DocsSnap.lower_unshare]
  icases isServer_database store names s $$ Hserver with ⟨#Happ, #Hdb⟩
  wp_auto
  ihave HI : (∃ (i : w64) (left : Nat), "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷ ⌜uint.nat i + left = 3⌝ ∗
      "Hw" ∷ ownWriter w .initial ∗
      "Hleft" ∷ (app store).remaining names requestId
        (Snapshot.transact (DocsSnap.unshareTransaction token doc user) DocsSnap.unshareNext
          DocsSnap.stopped left) : IProp GF) $$ [i Hw Hleft]
  · iexists _, 3
    iframe
    ipureintro; rfl
  wp_for HI
  rw [Snapshot.transact_eq]
  wp_apply snapkv.wp_Begin store procedure names requestId _ $$ [$Hdb $Happ $Hleft]
    as %t %snapshot ⟨Ht, Hleft⟩
  wp_apply wp_unshareIn $$ [$Ht] as %allowed %txn ⟨Ht, %Htries⟩
  wp_apply wp_finish store names s requestId _ _ _ t i snapshot txn _ Htries
    $$ [$Hpkg $Hserver $Ht $Hleft] as %committed Hleft
  cases committed with
  | true =>
    simp only [↓reduceIte]
    wp_auto
    cases allowed with
    | true =>
      simp only [↓reduceIte, DocsSnap.unshareNext]
      wp_auto
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      wp_for_post
      iapply HΦ $$ %{ status := 200, body := ascii "Unshared\n" }
      iframe
      ipureintro; decide
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DocsSnap.unshareNext]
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
      simp only [Snapshot.retry, DocsSnap.unshareNext]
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

theorem wp_login (s w : Loc) (user password : GoString) :
    Answers (GF := GF) store names s w
      (Snapshot.lower 3 ((Docs.loginProcedure user password).carryOut DocsSnap.carryOut))
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"login")) (Val #w))
        (Val #user)) (Val #password)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  rw [DocsSnap.lower_login]
  icases isServer_database store names s $$ Hserver with ⟨#Happ, #Hdb⟩
  icases isServer_newToken store names s $$ Hserver with ⟨%server, #Hs, #HnewToken⟩
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  unfold examples.docs.isTokenSource
  wp_apply HnewToken as %token %Htoken
  imod Snapshot.choose store procedure names requestId _ token $$ Hdb Happ Hleft with Hleft
  simp only [DocsSnap.loginChosen]
  ihave HI : (∃ (i : w64) (left : Nat), "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷ ⌜uint.nat i + left = 3⌝ ∗
      "Hw" ∷ ownWriter w .initial ∗
      "Hleft" ∷ (app store).remaining names requestId
        (Snapshot.transact (DocsSnap.loginTransaction user password token) DocsSnap.loginNext
          DocsSnap.stopped left) : IProp GF) $$ [i Hw Hleft]
  · iexists _, 3
    iframe
    ipureintro; rfl
  wp_for HI
  rw [Snapshot.transact_eq]
  wp_apply snapkv.wp_Begin store procedure names requestId _ $$ [$Hdb $Happ $Hleft]
    as %t %snapshot ⟨Ht, Hleft⟩
  wp_apply wp_loginIn $$ [$Ht] as %allowed %txn ⟨Ht, %Htries⟩
  wp_apply wp_finish store names s requestId _ _ _ t i snapshot txn _ Htries
    $$ [$Hpkg $Hserver $Ht $Hleft] as %committed Hleft
  cases committed with
  | true =>
    simp only [↓reduceIte]
    wp_auto
    cases allowed with
    | true =>
      simp only [↓reduceIte, DocsSnap.loginNext]
      wp_auto
      have Hvalid := examples.docs.loggedIn_valid token Htoken
      wp_apply wp_ResponseWriter_AddHeader w .initial ⟨go!"Set-Cookie",
        go!"token=" ++ token ++ go!"; Path=/; HttpOnly; SameSite=Strict"⟩
        (Hvalid.2 _ (List.mem_singleton.2 rfl)) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      wp_for_post
      iapply HΦ $$ %(Docs.loggedIn token)
      iframe
      ipureintro; exact Hvalid
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DocsSnap.loginNext]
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
      simp only [Snapshot.retry, DocsSnap.loginNext]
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

/-! ## The server -/

theorem wp_ServeHTTP (s w r : Loc) (request : Wandler.Request) :
    ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docssnap ∗
        isServer store names s ∗ ownRequest r request ∗ ownWriter w .initial ∗
        (app store).remaining names requestId (procedure request) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"ServeHTTP")) (Val #w)) (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app store).remaining names requestId (.respond response) }} := by
  intro requestId
  wp_start as ⟨#Hserver, Hr, Hw, Hleft⟩
  unfold procedure DocsSnap.transactions Docs.docProcedure Docs.loginOf
  wp_auto
  wp_apply wp_Request_Match $$ [$Hr] as %user %isLogin ⟨Hr, %Hlogin⟩
  rw [show request.match? (ascii "POST") (ascii "/login/") = _ from Hlogin]
  cases isLogin with
  | true =>
    simp only [↓reduceIte, Option.map_some]
    unfold ownRequest
    icases Hr with ⟨%fields, Hr, Hfields⟩
    wp_auto
    wp_apply wp_login $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none]
  wp_auto
  wp_apply wp_Request_Cookie $$ [$Hr] as Hr
  rw [show request.cookie go!"token" = Docs.tokenOf request from rfl]
  by_cases Hempty : Docs.tokenOf request = []
  · rw [decide_true_of Hempty, ite_eq_left Hempty, DocsSnap.lower_respond]
    wp_auto
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  rw [decide_false_of Hempty, ite_eq_right Hempty]
  generalize Docs.tokenOf request = token
  unfold Docs.tokenProcedure
  unfold ownRequest
  icases Hr with ⟨%fields, Hr, Hfields⟩
  wp_auto
  rw [show ascii "POST" = go!"POST" from rfl, show ascii "/logout" = go!"/logout" from rfl]
  wp_join (v := #(decide (request.method = go!"POST" ∧ request.target = go!"/logout"))) at
    (if: _ then _ else #false) with [r Hr]
  · by_cases Hmethod : request.method = go!"POST"
    · rw [decide_true_of Hmethod]
      wp_auto
      iframe
      ipureintro
      simp only [Hmethod, _root_.true_and]
    · rw [decide_false_of Hmethod]
      wp_auto
      iframe
      ipureintro
      simp only [Hmethod, _root_.false_and, _root_.decide_false]
  by_cases Hlogout : request.method = go!"POST" ∧ request.target = go!"/logout"
  · rw [decide_true_of Hlogout, ite_eq_left Hlogout]
    wp_auto
    wp_apply wp_logout $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  rw [decide_false_of Hlogout, ite_eq_right Hlogout]
  ihave Hr : ownRequest r request $$ [Hr Hfields]
  · unfold ownRequest
    iexists fields
    iframe
  wp_auto
  wp_apply wp_Request_Match $$ [$Hr] as %doc %found ⟨Hr, %Hmatch⟩
  rw [show request.match? (ascii "GET") (ascii "/docs/") = _ from Hmatch]
  cases found with
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply wp_read $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_apply wp_Request_Match $$ [$Hr] as %doc %found ⟨Hr, %Hmatch⟩
  rw [show request.match? go!"POST" (ascii "/share/") = _ from Hmatch]
  cases found with
  | true =>
    simp only [↓reduceIte]
    unfold ownRequest
    icases Hr with ⟨%fields, Hr, Hfields⟩
    wp_auto
    wp_apply wp_share $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_apply wp_Request_Match $$ [$Hr] as %doc %found ⟨Hr, %Hmatch⟩
  rw [show request.match? go!"POST" (ascii "/unshare/") = _ from Hmatch]
  cases found with
  | true =>
    simp only [↓reduceIte]
    unfold ownRequest
    icases Hr with ⟨%fields, Hr, Hfields⟩
    wp_auto
    wp_apply wp_unshare $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [DocsSnap.lower_respond]
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ 404 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  iapply HΦ $$ %{ status := 404, body := ascii "Not Found\n" }
  iframe
  ipureintro; decide

/-- `New` makes a server for a database whose state is that of the model. -/
theorem wp_New (newToken stop : GoFunc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docssnap ∗
        examples.docs.isTokenSource newToken ∗ isStop stop ∗ (app store).isApp names ∗
        Snapshot.inDatabase store procedure names }}
      (App (App (Val (@! New)) (Val #newToken)) (Val #stop))
    {{ (s : Loc), RET #s; isServer store names s }} := by
  wp_start as ⟨#HnewToken, #Hstop, #Happ, #Hdb⟩
  iapply wp_fupd
  wp_auto
  irename «$r0» => Hs
  ipersist Hs
  imodintro
  iapply HΦ
  unfold isServer
  iexists _
  iframe #

/-- The server is a handler for the contract of its model. -/
theorem isServer_isHandler (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docssnap -∗
      isServer store names s -∗
      isHandler (Contract.ofApp (app store) names)
        (interface.mk (go.PointerType Server.ty) #s) := by
  iintro #Hpkg #Hserver
  unfold isHandler
  rw [show (Contract.ofApp (app store) names).pre = fun requestId request =>
      (app store).remaining names requestId (procedure request) from rfl,
    show (Contract.ofApp (app store) names).post = fun requestId _ response =>
      (app store).remaining names requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP store names s w r request requestId $$ [$Hpkg $Hserver $Hr $Hw $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.examples.docssnap

end Perennial
