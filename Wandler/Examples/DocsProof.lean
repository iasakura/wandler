/-
The handlers of examples/docs/docs.go follow the model of `Wandler/Examples/Docs.lean`.
-/
module

public import Perennial.Proof.sync.Link
public import Wandler.App.Mux
public import Wandler.Examples.DocsContract
public import Wandler.Proof.Input
public import Wandler.Proof.Request
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.docs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.docs

section pure
variable [GooseExts]

/-! ## The maps -/

instance access_decidableEq : DecidableEq Access := fun a b =>
  if h : a.Doc' = b.Doc' ∧ a.User' = b.User' then
    isTrue (by cases a; cases b; obtain ⟨rfl, rfl⟩ := h; rfl)
  else isFalse fun h' => h (h' ▸ ⟨rfl, rfl⟩)

instance access_countable : Pos.Countable Access :=
  countableOfLeftInverse (fun access : Access => (access.Doc', access.User'))
    (fun pair => ⟨pair.1, pair.2⟩) fun _ => rfl

/-- The maps of a `Server` are what the model's state says, except that a password or a reader may be
missing: the model lets the server deny anything. -/
structure Represents (settings : Docs.DocSettings) (passwords contents : GMap GoString GoString)
    (readers : GMap Access Bool) (sessions : GMap GoString session) (state : Docs.DocState) :
    Prop where
  password {user password : GoString} :
    passwords !! user = some password → settings.passwordOf user = some password
  content (doc : GoString) : state.content doc = (contents !! doc).getD []
  reader {doc user : GoString} :
    readers !! (⟨doc, user⟩ : Access) = some true → user ∈ state.readersOf doc
  token (token : GoString) : state.tokenStatus token =
    match sessions !! token with
    | none => .unused
    | some s => if s.valid' then .valid s.user' else .revoked

variable {settings : Docs.DocSettings} {passwords contents : GMap GoString GoString}
  {readers : GMap Access Bool} {sessions : GMap GoString session} {state : Docs.DocState}

/-- `mayRead`. -/
def allows (readers : GMap Access Bool) (sessions : GMap GoString session) (token doc : GoString) :
    Bool :=
  let current := (sessions !! token).getD (zero_val session)
  current.valid' && (readers !! (⟨doc, current.user'⟩ : Access)).getD false

theorem Represents.mayRead (rep : Represents settings passwords contents readers sessions state)
    {token doc : GoString} (h : allows readers sessions token doc = true) :
    Docs.MayRead state token doc := by
  have ht := rep.token token
  simp only [allows, Bool.and_eq_true] at h
  obtain ⟨hvalid, hreader⟩ := h
  cases hs : sessions !! token with
  | none => rw [hs] at hvalid; cases hvalid
  | some s =>
    rw [hs] at ht hvalid hreader
    simp only [Option.getD_some] at ht hvalid hreader
    refine ⟨s.user', by rw [ht, ite_eq_left hvalid], rep.reader ?_⟩
    cases hr : readers !! (⟨doc, s.user'⟩ : Access) with
    | none => rw [hr] at hreader; cases hreader
    | some b => rw [hr] at hreader; cases b <;> simp_all

theorem Represents.setSession
    (rep : Represents settings passwords contents readers sessions state)
    (token : GoString) (s : session) :
    Represents settings passwords contents readers (<[token := s]> sessions)
      { state with
        tokens := state.tokens.insert token (if s.valid' then .valid s.user' else .revoked) } where
  password := rep.password
  content := rep.content
  reader := rep.reader
  token other := by
    have h : (<[token := s]> sessions : GMap GoString session) !! other =
        if token = other then some s else sessions !! other :=
      GMap.lookup_insert_eq_iff sessions token other s
    rw [Docs.DocState.tokenStatus_insert, h]
    split
    · rfl
    · exact rep.token other

theorem Represents.setReaders
    (rep : Represents settings passwords contents readers sessions state)
    (doc : GoString) (users : List GoString) {readers' : GMap Access Bool}
    (same : ∀ {other user : GoString}, doc ≠ other →
      readers' !! (⟨other, user⟩ : Access) = some true →
      readers !! (⟨other, user⟩ : Access) = some true)
    (new : ∀ {user : GoString}, readers' !! (⟨doc, user⟩ : Access) = some true → user ∈ users) :
    Represents settings passwords contents readers' sessions
      { state with readers := state.readers.insert doc users } where
  password := rep.password
  content := rep.content
  token := rep.token
  reader {other user} h := by
    unfold Docs.DocState.readersOf
    rw [GMap.lookup_insert_eq_iff]
    by_cases hd : doc = other
    · subst hd; rw [ite_eq_left rfl]; exact new h
    · rw [ite_eq_right hd]; exact rep.reader (same hd h)

theorem Represents.share (rep : Represents settings passwords contents readers sessions state)
    (doc user : GoString) :
    Represents settings passwords contents (<[(⟨doc, user⟩ : Access) := true]> readers) sessions
      { state with readers := state.readers.insert doc (user :: state.readersOf doc) } := by
  have h (access : Access) :
      (<[(⟨doc, user⟩ : Access) := true]> readers : GMap Access Bool) !! access =
        if (⟨doc, user⟩ : Access) = access then some true else readers !! access :=
    GMap.lookup_insert_eq_iff readers _ access true
  refine rep.setReaders doc _ (fun {other user'} hd hr => ?_) fun {user'} hr => ?_
  · rwa [h, ite_eq_right (fun h => hd (congrArg Access.Doc' h))] at hr
  · by_cases hu : user = user'
    · subst hu; exact List.mem_cons_self
    · rw [h, ite_eq_right (fun h => hu (congrArg Access.User' h))] at hr
      exact List.mem_cons_of_mem _ (rep.reader hr)

theorem Represents.unshare (rep : Represents settings passwords contents readers sessions state)
    (doc user : GoString) :
    Represents settings passwords contents (readers.delete ⟨doc, user⟩) sessions
      { state with readers :=
          state.readers.insert doc ((state.readersOf doc).filter (· ≠ user)) } := by
  have h (access : Access) :
      (readers.delete (⟨doc, user⟩ : Access) : GMap Access Bool) !! access =
        if (⟨doc, user⟩ : Access) = access then none else readers !! access :=
    GMap.lookup_delete_iff readers _ access
  refine rep.setReaders doc _ (fun {other user'} hd hr => ?_) fun {user'} hr => ?_
  · rwa [h, ite_eq_right (fun h => hd (congrArg Access.Doc' h))] at hr
  · rw [h] at hr
    split at hr
    · cases hr
    · next ne =>
      refine List.mem_filter.2 ⟨rep.reader hr, ?_⟩
      have : user' ≠ user := fun h => ne (h ▸ rfl)
      simpa using this

theorem isFieldValue_of_isToken : ∀ b : Byte, Byte.isToken b → Byte.isFieldValue b := by
  decide +kernel

theorem trim_ends {first last : Byte} {middle : Bytes} (hfirst : Byte.isBlank first = false)
    (hlast : Byte.isBlank last = false) :
    Bytes.trim (first :: (middle ++ [last])) = first :: (middle ++ [last]) := by
  simp [Bytes.trim, hfirst, hlast]

theorem loggedIn_valid (token : GoString) (h : token.all Byte.isToken) :
    (Docs.loggedIn token).Valid := by
  refine ⟨by simp [Docs.loggedIn, Response.noBody], fun field hfield => ?_⟩
  obtain rfl := List.mem_singleton.1 hfield
  refine ⟨⟨⟨List.cons_ne_nil _ _, rfl, ?_, ?_⟩, rfl⟩, rfl⟩
  · simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨rfl, List.all_eq_true.2 fun b hb =>
      isFieldValue_of_isToken b (List.all_eq_true.1 h b hb)⟩, rfl⟩
  · have split : ascii "token=" ++ token ++ ascii "; Path=/; HttpOnly; SameSite=Strict" =
        116 :: ((ascii "oken=" ++ token ++ ascii "; Path=/; HttpOnly; SameSite=Stric") ++ [116]) := by
      rw [show ascii "; Path=/; HttpOnly; SameSite=Strict" =
        ascii "; Path=/; HttpOnly; SameSite=Stric" ++ [116] from rfl, ← List.append_assoc]; rfl
    dsimp only
    rw [split]
    exact trim_ends rfl rfl

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.docs.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs :=
  build_get_is_pkg_init_wf

/-- Not an instance: Lean cannot find `GF`. -/
theorem access_intoValInj (GF : BundledGFunctors) [hG : HeapGS .hasLC GF]
    [sem : go.Semantics] [package_sem : github_com.iasakura.wandler.examples.docs.Assumptions] :
    go.IntoValInj Access := ⟨fun a b heq => by
  have getField {f : GoString} (v : Access) (w : GoString)
      (h : go.IsGoStepPureDetTagged under (StructFieldGet Access.underlying f) #v (Val #w)) :=
    h.isGoStep_det_internal.isGoStep_pure_det
  have hdoc := getField a a.Doc' (Access.TypeAssumptions.get_Doc a)
  rw [heq, getField b b.Doc' (Access.TypeAssumptions.get_Doc b)] at hdoc
  have huser := getField a a.User' (Access.TypeAssumptions.get_User a)
  rw [heq, getField b b.User' (Access.TypeAssumptions.get_User b)] at huser
  have sameDoc : a.Doc' = b.Doc' := by
    have h : Val #(a.Doc') = Val #(b.Doc') := (congrFun hdoc (Val #(b.Doc'))).mp rfl
    exact go.intoVal_inj (Expr.Val.inj h)
  have sameUser : a.User' = b.User' := by
    have h : Val #(a.User') = Val #(b.User') := (congrFun huser (Val #(b.User'))).mp rfl
    exact go.intoVal_inj (Expr.Val.inj h)
  cases a; cases b; simp only at sameDoc sameUser; subst sameDoc sameUser; rfl⟩

instance access_safeMapKey (access : Access) :
    SafeMapKey (GF := GF) (keys := mapKeys_all Access) Access.ty access := ⟨trivial, fun other _ s E Φ => by
  iintro HΦ
  rcases access with ⟨doc, user⟩; rcases other with ⟨doc', user'⟩
  wp_auto
  by_cases hdoc : doc = doc' <;> by_cases huser : user = user'
  · subst hdoc huser; simp only [_root_.decide_true]; wp_auto; iapply HΦ
  · subst hdoc; wp_auto; rw [_root_.decide_eq_false huser]
    simp only [Access.mk.injEq, _root_.true_and, _root_.decide_eq_false huser]
    iapply HΦ
  · simp only [Access.mk.injEq, hdoc, _root_.false_and, _root_.decide_false]
    wp_auto; iapply HΦ
  · simp only [Access.mk.injEq, hdoc, _root_.false_and, _root_.decide_false]
    wp_auto; iapply HΦ⟩

/-! ## What a `Server` is -/

variable (settings : Docs.DocSettings) (names : AppNames)

/-- The application that the server follows. -/
abbrev app : Wandler.App := Docs.docApp settings Docs.docProcedure

/-- What `mu` protects: the maps, and the state of the model, which they represent. -/
def serverInv (server : Server) : IProp GF :=
  iprop(∃ (passwords contents : GMap GoString GoString) (readers : GMap Access Bool)
      (sessions : GMap GoString session) (state : Docs.DocState),
    "Hpasswords" ∷ server.passwords' ↦$ passwords ∗
    "Hcontents" ∷ server.contents' ↦$ contents ∗
    "Hreaders" ∷ server.readers' ↦$ readers ∗
    "Hsessions" ∷ server.sessions' ↦$ sessions ∗
    "Hstate" ∷ (app settings).modelState names state ∗
    "%Hrep" ∷ ⌜Represents settings passwords contents readers sessions state⌝)

/-- `f()` returns a string of bytes that a cookie may have: no `;`, no blanks. -/
def isTokenSource (f : GoFunc) : IProp GF :=
  iprop(□ {{ True }} (App (Val #f) (Val #()))
    {{ (token : GoString), RET #token; ⌜token.all Byte.isToken⌝ }})

instance isTokenSource_persistent (f : GoFunc) : Persistent (isTokenSource (GF := GF) f) := by
  unfold isTokenSource; infer_instance

/-- The functions of the routes that `New` adds, with what they do in the model. -/
def serverRoutes (s : Loc) : List (Route (GoFunc × RouteProcedure Docs.DocAction Docs.DocResult)) :=
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType Server.ty) name #s
  List.zipWith (fun f route => route.map (f, ·))
    [method go!"serveLogin", method go!"serveLogout", method go!"serveRead", method go!"serveShare",
      method go!"serveUnshare"]
    Docs.docRoutes

def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : Server) (γ : internal.sync.LockNames),
    "#Hs" ∷ s ↦□ server ∗
    "#Hmu" ∷ sync.isMutex γ server.mu' (serverInv settings names server) ∗
    "#HnewToken" ∷ isTokenSource server.newToken' ∗
    "#Hmux" ∷ wandler.isMux server.mux' ((serverRoutes (GF := GF) s).map (Route.map (·.1))) ∗
    "#Happ" ∷ (app settings).isApp names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) settings names s) := by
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

theorem wp_mayRead (s : Loc) (server : Server) (readers : GMap Access Bool)
    (sessions : GMap GoString session) (token doc : GoString) :
    {{ (s ↦□ server ∗ server.readers' ↦$ readers ∗ server.sessions' ↦$ sessions : IProp GF) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"mayRead")) (Val #token))
        (Val #doc))
    {{ RET #(allows readers sessions token doc);
        server.readers' ↦$ readers ∗ server.sessions' ↦$ sessions }} := by
  haveI := access_intoValInj GF
  wp_start as ⟨#Hs, Hreaders, Hsessions⟩
  iStructNamed Hs
  wp_auto
  wp_apply wp_map_lookup1 $$ [$Hsessions] as Hsessions
  unfold allows
  generalize (sessions !! token).getD (zero_val session) = current
  obtain ⟨user, valid⟩ := current
  cases valid with
  | false =>
    simp only [Bool.false_and]
    wp_auto
    iapply HΦ
    iframe
  | true =>
    simp only [Bool.true_and]
    wp_auto
    wp_apply wp_map_lookup1 $$ [$Hreaders] as Hreaders
    rw [show zero_val Bool = false from rfl]
    iapply HΦ
    iframe

/-- `App.commit` for a procedure that responds after this action. -/
theorem commit {requestId : ReqId} {action : Docs.DocAction} (result : Docs.DocResult)
    {next : Docs.DocResult → Procedure Docs.DocAction Docs.DocResult}
    {stateBefore stateAfter : Docs.DocState} (response : Response) :
    ⊢ (app settings).isApp (GF := GF) names -∗
      (app settings).modelState names stateBefore -∗
      (app settings).remaining names requestId (.perform action next) -∗
      ⌜Docs.DocStep settings stateBefore action result stateAfter ∧
        next result = .respond response⌝ ={⊤}=∗
      (app settings).modelState names stateAfter ∗
      (app settings).remaining names requestId (.respond response) := by
  iintro Happ Hstate Hleft ⟨%allowed, %last⟩
  rw [← last]
  iapply (app settings).commit names (fun _ _ => CoPset.mem_full) requestId action next
    stateBefore stateAfter result allowed $$ Happ Hstate Hleft

/-- `call` answers the request `requestId` on `w` as `procedure` says. -/
abbrev Answers (s w : Loc) (procedure : Procedure Docs.DocAction Docs.DocResult) (call : Expr) :
    Prop :=
  ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs ∗
        isServer settings names s ∗ ownWriter w .initial ∗
        (app settings).remaining names requestId procedure }}
      call
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app settings).remaining names requestId (.respond response) }}

theorem wp_logout (s w : Loc) (token : GoString) :
    Answers (GF := GF) settings names s w (Docs.logoutProcedure token)
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"logout")) (Val #w))
        (Val #token)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.logoutProcedure
  unfold isServer
  iNamed Hserver
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold serverInv
  iNamed Hinv
  wp_apply wp_map_lookup1 $$ [$Hsessions] as Hsessions
  have Htoken := Hrep.token token
  generalize Hcurrent : (sessions !! token).getD (zero_val session) = current
  obtain ⟨user, valid⟩ := current
  cases valid with
  | false =>
    wp_auto
    imod commit settings names .denied Docs.forbidden
      $$ Happ Hstate Hleft %(⟨.denied, rfl⟩) with ⟨Hstate, Hleft⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, readers, sessions, state
      iframe
      ipureintro; exact Hrep
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | true =>
    have Hvalid : state.tokenStatus token = .valid user := by
      cases hs : sessions !! token with
      | none => rw [hs] at Hcurrent; cases Hcurrent
      | some s => rw [hs] at Hcurrent Htoken; cases Hcurrent; exact Htoken
    wp_auto
    imod commit settings names .done { status := 200, body := ascii "Logged out\n" }
      $$ Happ Hstate Hleft %(⟨.logout Hvalid, rfl⟩) with ⟨Hstate, Hleft⟩
    wp_apply wp_mapInsert $$ [$Hsessions] as Hsessions
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, readers, _, _
      iframe
      ipureintro; exact Hrep.setSession token ⟨user, false⟩
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %{ status := 200, body := ascii "Logged out\n" }
    iframe
    ipureintro; decide

theorem wp_read (s w : Loc) (token doc : GoString) :
    Answers (GF := GF) settings names s w (Docs.readProcedure token doc)
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"read")) (Val #w))
        (Val #token)) (Val #doc)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.readProcedure
  unfold isServer
  iNamed Hserver
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold serverInv
  iNamed Hinv
  wp_apply wp_mayRead $$ [$Hs $Hreaders $Hsessions] as ⟨Hreaders, Hsessions⟩
  wp_apply wp_map_lookup1 $$ [$Hcontents] as Hcontents
  cases Hallowed : allows readers sessions token doc with
  | false =>
    imod commit settings names .denied Docs.forbidden
      $$ Happ Hstate Hleft %(⟨.denied, rfl⟩) with ⟨Hstate, Hleft⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, readers, sessions, state
      iframe
      ipureintro; exact Hrep
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | true =>
    imod commit settings names (.content (state.content doc))
      { status := 200, body := state.content doc }
      $$ Happ Hstate Hleft %(⟨.read (Hrep.mayRead Hallowed), rfl⟩) with ⟨Hstate, Hleft⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, readers, sessions, state
      iframe
      ipureintro; exact Hrep
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %({ status := 200, body := state.content doc } : Response)
    rw [Hrep.content doc]
    iframe
    ipureintro
    exact ⟨by simp [Response.noBody], fun _ h => nomatch h⟩

theorem wp_share (s w : Loc) (token doc user : GoString) :
    Answers (GF := GF) settings names s w (Docs.shareProcedure token doc user)
      (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"share")) (Val #w))
        (Val #token)) (Val #doc)) (Val #user)) := by
  intro requestId
  haveI := access_intoValInj GF
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.shareProcedure
  unfold isServer
  iNamed Hserver
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold serverInv
  iNamed Hinv
  wp_apply wp_mayRead $$ [$Hs $Hreaders $Hsessions] as ⟨Hreaders, Hsessions⟩
  cases Hallowed : allows readers sessions token doc with
  | false =>
    imod commit settings names .denied Docs.forbidden
      $$ Happ Hstate Hleft %(⟨.denied, rfl⟩) with ⟨Hstate, Hleft⟩
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, readers, sessions, state
      iframe
      ipureintro; exact Hrep
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | true =>
    imod commit settings names .done { status := 200, body := ascii "Shared\n" }
      $$ Happ Hstate Hleft %(⟨.share (Hrep.mayRead Hallowed), rfl⟩) with ⟨Hstate, Hleft⟩
    wp_auto
    wp_apply wp_mapInsert $$ [$Hreaders] as Hreaders
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, _, sessions, _
      iframe
      ipureintro; exact Hrep.share doc user
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %{ status := 200, body := ascii "Shared\n" }
    iframe
    ipureintro; decide

theorem wp_unshare (s w : Loc) (token doc user : GoString) :
    Answers (GF := GF) settings names s w (Docs.unshareProcedure token doc user)
      (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"unshare")) (Val #w))
        (Val #token)) (Val #doc)) (Val #user)) := by
  intro requestId
  haveI := access_intoValInj GF
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.unshareProcedure
  unfold isServer
  iNamed Hserver
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold serverInv
  iNamed Hinv
  wp_apply wp_mayRead $$ [$Hs $Hreaders $Hsessions] as ⟨Hreaders, Hsessions⟩
  cases Hallowed : allows readers sessions token doc with
  | false =>
    imod commit settings names .denied Docs.forbidden
      $$ Happ Hstate Hleft %(⟨.denied, rfl⟩) with ⟨Hstate, Hleft⟩
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, readers, sessions, state
      iframe
      ipureintro; exact Hrep
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | true =>
    imod commit settings names .done { status := 200, body := ascii "Unshared\n" }
      $$ Happ Hstate Hleft %(⟨.unshare (Hrep.mayRead Hallowed), rfl⟩) with ⟨Hstate, Hleft⟩
    wp_auto
    wp_apply wp_mapDelete $$ [$Hreaders] as Hreaders
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, _, sessions, _
      iframe
      ipureintro; exact Hrep.unshare doc user
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %{ status := 200, body := ascii "Unshared\n" }
    iframe
    ipureintro; decide

theorem wp_unusedToken (s : Loc) (server : Server) (sessions : GMap GoString session) :
    {{ (s ↦□ server ∗ isTokenSource server.newToken' ∗ server.sessions' ↦$ sessions : IProp GF) }}
      (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"unusedToken")) (Val #()))
    {{ (token : GoString), RET #token; server.sessions' ↦$ sessions ∗
        ⌜token.all Byte.isToken ∧ sessions !! token = none⌝ }} := by
  wp_start as ⟨#Hs, #HnewToken, Hsessions⟩
  iStructNamed Hs
  wp_auto
  unfold isTokenSource
  ihave HI : iprop(True) $$ []
  · itrivial
  wp_for HI
  wp_apply HnewToken as %token %Htoken
  wp_apply wp_map_lookup2 $$ [$Hsessions] as Hsessions
  cases Hused : sessions !! token with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
    wp_auto
    wp_for_post
    iapply HΦ
    iframe
    ipureintro; exact ⟨Htoken, Hused⟩
  | some _ =>
    simp only [Option.isSome_some, _root_.decide_true]
    wp_auto
    wp_for_post
    iframe

theorem wp_login (s w : Loc) (user password : GoString) :
    Answers (GF := GF) settings names s w (Docs.loginProcedure user password)
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"login")) (Val #w))
        (Val #user)) (Val #password)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.loginProcedure
  unfold isServer
  iNamed Hserver
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold serverInv
  iNamed Hinv
  wp_apply wp_map_lookup2 $$ [$Hpasswords] as Hpasswords
  cases Hexpected : passwords !! user with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
    imod commit settings names .denied Docs.forbidden
      $$ Happ Hstate Hleft %(⟨.denied, rfl⟩) with ⟨Hstate, Hleft⟩
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, readers, sessions, state
      iframe
      ipureintro; exact Hrep
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | some expected =>
    simp only [Option.isSome_some, _root_.decide_true, Option.getD_some]
    wp_auto
    by_cases Hpassword : password = expected
    case neg =>
      rw [decide_false_of Hpassword]
      imod commit settings names .denied Docs.forbidden
        $$ Happ Hstate Hleft %(⟨.denied, rfl⟩) with ⟨Hstate, Hleft⟩
      wp_auto
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
      · inext
        iexists passwords, contents, readers, sessions, state
        iframe
        ipureintro; exact Hrep
      wp_apply wp_forbid $$ [$Hw] as Hw
      iapply HΦ $$ %Docs.forbidden
      iframe
      ipureintro; decide
    rw [decide_true_of Hpassword]
    wp_auto
    wp_apply wp_unusedToken $$ [$Hs $HnewToken $Hsessions] as %token ⟨Hsessions, %Htoken, %Hunused⟩
    have Hunused : state.tokenStatus token = .unused := by rw [Hrep.token token, Hunused]
    subst Hpassword
    imod commit settings names (.issued token) (Docs.loggedIn token)
      $$ Happ Hstate Hleft %(⟨.login (Hrep.password Hexpected) Hunused, rfl⟩) with ⟨Hstate, Hleft⟩
    wp_apply wp_mapInsert $$ [$Hsessions] as Hsessions
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpasswords Hcontents Hreaders Hsessions Hstate]
    · inext
      iexists passwords, contents, readers, _, _
      iframe
      ipureintro; exact Hrep.setSession token ⟨user, true⟩
    have Hvalid := loggedIn_valid token Htoken
    have Hname : Bytes.toLower go!"Set-Cookie" = ascii "set-cookie" := by decide
    wp_apply wp_ResponseWriter_AddHeader w .initial ⟨go!"Set-Cookie",
      go!"token=" ++ token ++ go!"; Path=/; HttpOnly; SameSite=Strict"⟩
      ((Wandler.Field.addable_lower _).1 (by
        rw [Hname]; exact (Hvalid.2 _ (List.mem_singleton.2 rfl)).1)) $$ [$Hw] as Hw
    rw [Hname]
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %(Docs.loggedIn token)
    iframe
    ipureintro; exact Hvalid

/-! ## The server -/

theorem wp_requireToken (w r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request ∗ ownWriter w .initial : IProp GF) }}
      (App (App (Val (@! requireToken)) (Val #w)) (Val #r))
    {{ RET (PairV #(Docs.tokenOf request) #(decide (Docs.tokenOf request ≠ [])));
        ownRequest r request ∗
        ownWriter w (if Docs.tokenOf request = [] then Docs.forbidden else .initial) }} := by
  wp_start as ⟨Hr, Hw⟩
  wp_auto
  wp_apply wp_Request_Cookie $$ [$Hr] as Hr
  rw [show request.cookie go!"token" = Docs.tokenOf request from rfl]
  by_cases Hempty : Docs.tokenOf request = []
  · rw [decide_true_of Hempty, ite_eq_left Hempty, decide_false_of (not_not_intro Hempty), Hempty]
    wp_auto
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ
    iframe
  · rw [decide_false_of Hempty, ite_eq_right Hempty, decide_true_of Hempty]
    wp_auto
    iapply HΦ
    iframe

theorem serveLogin_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveLogin" #s)
        fun request values =>
          Docs.loginProcedure (segmentOf values (ascii "user")) request.body := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"user").headD [] = segmentOf values (ascii "user") from rfl]
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  wp_apply wp_login $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

theorem serveLogout_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveLogout" #s)
        fun request _ => Docs.withToken request Docs.logoutProcedure := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases Hempty : Docs.tokenOf request = []
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    wp_auto
    wp_apply wp_logout $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveRead_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveRead" #s)
        fun request values => Docs.withToken request fun token =>
          Docs.readProcedure token (segmentOf values (ascii "doc")) := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases Hempty : Docs.tokenOf request = []
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    wp_auto
    wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
    rw [show (Param.values values go!"doc").headD [] = segmentOf values (ascii "doc") from rfl]
    wp_apply wp_read $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveShare_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveShare" #s)
        fun request values => Docs.withToken request fun token =>
          Docs.shareNamedProcedure token (segmentOf values (ascii "doc")) request.body := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases Hempty : Docs.tokenOf request = []
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    unfold ownRequest
    icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
    wp_auto
    wp_apply input.wp_IsName
    unfold Docs.shareNamedProcedure
    by_cases isName : IsName request.body
    · rw [decide_true_of isName, ite_eq_left isName]
      wp_auto
      wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
      rw [show (Param.values values go!"doc").headD [] = segmentOf values (ascii "doc") from rfl]
      wp_apply wp_share $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
      iapply HΦ $$ Hanswer
    · rw [decide_false_of isName, ite_eq_right isName]
      wp_auto
      wp_apply wandler.wp_ResponseWriter_WriteHeader w _ 400 (by omega) $$ [$Hw] as Hw
      wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Docs.badName
      iframe
      ipureintro; decide

theorem serveUnshare_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveUnshare" #s)
        fun request values => Docs.withToken request fun token =>
          Docs.unshareProcedure token (segmentOf values (ascii "doc")) request.body := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases Hempty : Docs.tokenOf request = []
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    wp_auto
    wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
    rw [show (Param.values values go!"doc").headD [] = segmentOf values (ascii "doc") from rfl]
    unfold ownRequest
    icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
    wp_auto
    wp_apply wp_unshare $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

/-- Each function does what the model says of its route. -/
theorem serverRoutes_do (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs -∗
      isServer settings names s -∗
      [∗list] route ∈ serverRoutes (GF := GF) s,
        (app settings).does names route.handler.1 route.handler.2 := by
  iintro #Hpkg #Hserver
  unfold serverRoutes Docs.docRoutes
  simp only [List.zipWith, Route.map]
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveLogin_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveLogout_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveRead_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveShare_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveUnshare_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_nil.2
  iempintro

theorem wp_ServeHTTP (s w r : Loc) (request : Wandler.Request) :
    ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs ∗
        isServer settings names s ∗ ownRequest r request ∗ ownWriter w .initial ∗
        (app settings).remaining names requestId (Docs.docProcedure request) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"ServeHTTP")) (Val #w)) (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app settings).remaining names requestId (.respond response) }} := by
  intro requestId
  wp_start as ⟨#Hserver, Hr, Hw, Hleft⟩
  ihave #Hroutes := serverRoutes_do settings names s $$ Hpkg Hserver
  unfold isServer
  iNamed Hserver
  ihave #Hhandler := (app settings).mux_isHandler names server.mux' (serverRoutes s) rfl $$ Hmux Hroutes
  iStructNamed Hs
  wp_auto
  unfold isHandler
  rw [show (Contract.ofApp (GF := GF) (app settings) names).pre = fun requestId request =>
      (app settings).remaining names requestId (Docs.docProcedure request) from rfl,
    show (Contract.ofApp (GF := GF) (app settings) names).post = fun requestId _ response =>
      (app settings).remaining names requestId (.respond response) from rfl]
  wp_apply Hhandler $$ [$Hr $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-- `New` makes a server, from maps that represent the initial state of the model. -/
theorem wp_New (newToken : GoFunc) (passwordsMap contentsMap readersMap : GoMap)
    (passwords contents : GMap GoString GoString) (readers : GMap Access Bool)
    (rep : Represents settings passwords contents readers ∅ settings.initial) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs ∗
        isTokenSource newToken ∗ passwordsMap ↦$ passwords ∗ contentsMap ↦$ contents ∗
        readersMap ↦$ readers ∗ (app settings).isApp names ∗
        (app settings).modelState names settings.initial }}
      (App (App (App (App (Val (@! New)) (Val #newToken)) (Val #passwordsMap)) (Val #contentsMap))
        (Val #readersMap))
    {{ (s : Loc), RET #s; isServer settings names s }} := by
  wp_start as ⟨#HnewToken, Hpasswords, Hcontents, Hreaders, #Happ, Hstate⟩
  wp_auto
  iapply wp_fupd
  wp_apply wandler.wp_NewMux as %m Hmux
  wp_apply (wp_map_make1 (K := GoString) (V := session)) with %sessions Hsessions
  irename «$r0» => Hs
  irename «$v2» => Hmu
  generalize «$r0_ptr» = server at *
  generalize «$v2_ptr» = mu at *
  wp_apply wandler.wp_Mux_Handle m _ go!"/login/{user}" ⟨go!"POST", [.constant go!"login", .named go!"user"],
    methods (go.GoType.PointerType Server.ty) go!"serveLogin" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/logout" ⟨go!"POST", [.constant go!"logout"],
    methods (go.GoType.PointerType Server.ty) go!"serveLogout" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/docs/{doc}" ⟨go!"GET", [.constant go!"docs", .named go!"doc"],
    methods (go.GoType.PointerType Server.ty) go!"serveRead" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/share/{doc}" ⟨go!"POST", [.constant go!"share", .named go!"doc"],
    methods (go.GoType.PointerType Server.ty) go!"serveShare" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/unshare/{doc}" ⟨go!"POST", [.constant go!"unshare", .named go!"doc"],
    methods (go.GoType.PointerType Server.ty) go!"serveUnshare" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  have fold {routes : List (Route GoFunc)}
      (h : routes = (serverRoutes (GF := GF) server).map (Route.map (·.1))) :
      wandler.ownMux (GF := GF) m routes ⊢
        wandler.ownMux m ((serverRoutes (GF := GF) server).map (Route.map (·.1))) := h ▸ .rfl
  ihave Hmux : wandler.ownMux m ((serverRoutes (GF := GF) server).map (Route.map (·.1))) $$ [Hmux]
  · iapply fold ?_ $$ Hmux
    rfl
  imod wandler.ownMux_isMux $$ Hmux with #Hmux
  ipersist Hs
  imod sync.init_Mutex (serverInv settings names
      ⟨m, newToken, mu, passwordsMap, contentsMap, readersMap, sessions⟩) ⊤ mu
    $$ Hmu [Hpasswords Hcontents Hreaders Hsessions Hstate] with ⟨%γ, #Hmu⟩
  · inext
    unfold serverInv
    iexists passwords, contents, readers, ∅, settings.initial
    iframe
    ipureintro; exact rep
  imodintro
  iapply HΦ
  unfold isServer
  iexists _, γ
  iframe # ∗
  iexact Hmu

/-- The server is a handler for the contract of the model. -/
theorem isServer_isHandler (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs -∗
      isServer settings names s -∗
      isHandler (Docs.docContract settings Docs.docProcedure names).pre
        (Docs.docContract settings Docs.docProcedure names).post
        (interface.mk (go.PointerType Server.ty) #s) := by
  iintro #Hpkg #Hserver
  unfold isHandler
  rw [show (Docs.docContract settings Docs.docProcedure names).pre = fun requestId request =>
      (app settings).remaining names requestId (Docs.docProcedure request) from rfl,
    show (Docs.docContract settings Docs.docProcedure names).post = fun requestId _ response =>
      (app settings).remaining names requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP settings names s w r request requestId $$ [$Hpkg $Hserver $Hr $Hw $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.examples.docs

end Perennial
