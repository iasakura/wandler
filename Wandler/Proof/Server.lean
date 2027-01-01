/-
`server` (`server.go`): the connections that one call of `Serve` serves.

Each connection has a share of `R`, what the handlers use, from `start` to `finish`. `mu` protects the
rest of `R`, which together with the shares of the connections in `conns` is all of it. So when
`conns` is empty, `stop` has all of `R`.
-/
module

public import Perennial.Golang.Theory.Unsafe
public import Perennial.Proof.sync.Results
public import Wandler.Proof.Tcp

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## Shares of `R` -/

section shares
variable {GF : BundledGFunctors} (R : Qp → IProp GF)

/-- A part of `R` that is all of it, together with `shares`. -/
def sharesRest (shares : GMap Loc Qp) : IProp GF :=
  iprop(∃ q, R q ∗ (R q ∗ ([∗map] _c ↦ share ∈ shares, R share) -∗ R 1))

theorem sharesRest_all [Fractional R] : R 1 ⊢ sharesRest R ∅ := by
  unfold sharesRest
  iintro HR
  iexists (1 : Qp)
  iframe HR
  iintro ⟨HR, -⟩
  iexact HR

theorem sharesRest_empty : sharesRest R ∅ ⊢ R 1 := by
  unfold sharesRest
  iintro ⟨%q, HR, Hall⟩
  iapply Hall
  iframe HR
  iapply BigSepM.bigSepM_empty.2
  iempintro

theorem sharesRest_lend [Fractional R] {shares : GMap Loc Qp} {c : Loc} (new : shares !! c = none) :
    sharesRest R shares ⊢ ∃ q, R q ∗ sharesRest R (<[c := q]> shares) := by
  unfold sharesRest
  iintro ⟨%q, HR, Hall⟩
  rw [← Qp.half_add_half q]
  icases (Fractional.fractional (Φ := R) q.half q.half).1 $$ HR with ⟨Hlent, Hrest⟩
  iexists q.half
  iframe Hlent
  iexists q.half
  iframe Hrest
  iintro ⟨Hrest, Hshares⟩
  icases (BigSepM.bigSepM_insert new).1 $$ Hshares with ⟨Hlent, Hshares⟩
  iapply Hall
  iframe Hshares
  iapply (Fractional.fractional (Φ := R) q.half q.half).2
  iframe

theorem sharesRest_return {shares : GMap Loc Qp} {c : Loc} {q : Qp} (lent : shares !! c = some q) :
    R q ∗ sharesRest R shares ⊢ sharesRest R (GMap.delete c shares) := by
  unfold sharesRest
  iintro ⟨Hlent, ⟨%q', HR, Hall⟩⟩
  iexists q'
  iframe HR
  iintro ⟨HR, Hshares⟩
  iapply Hall
  iframe HR
  iapply (BigSepM.bigSepM_delete lent).2
  iframe

end shares

/-! ## The server -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

structure ServerNames where
  /-- The share of each connection in `conns`. -/
  shares : GName
  /-- The right to call `start` and `stop`. -/
  serving : GName

variable (γ : ServerNames) (R : Qp → IProp GF)

/-- `c` is the connection `number`. -/
def isConn (c : Loc) (number : w64) : IProp GF := structFieldRef conn go!"number" c ↦□ number

instance isConn_persistent (c : Loc) (number : w64) : Persistent (isConn (GF := GF) c number) := by
  unfold isConn; infer_instance

/-- `c` has started and not finished. It is the connection `number`, and its share is `q`. -/
def ownStarted (c : Loc) (number : w64) (q : Qp) : IProp GF :=
  iprop(isConn c number ∗ c ↪[γ.shares] q)

/-- The right to call `start` and `stop`. The goroutine of `Serve` has it until it calls `stop`. -/
def ownServing : IProp GF := ghostVar γ.serving 1 ()

omit [GooseSemantics] [HasExt tcpExt] go_gctx sem package_sem in
theorem ownServing_exclusive : ⊢ ownServing (GF := GF) γ -∗ ownServing γ -∗ False := by
  unfold ownServing
  iintro H H'
  icases ghostVar_valid_2 $$ H H' with %Hq
  have : (1 + 1 : Rat) ≤ 1 := Hq.1
  grind

/-- What `mu` protects. After `stop`, no connection is left, and `Serve` has all of `R`. -/
def serverInv (s conns : Loc) : IProp GF :=
  iprop(∃ (stopping : Bool) (idle : GMap Loc Bool) (shares : GMap Loc Qp),
    "Hstopping" ∷ structFieldRef server go!"stopping" s ↦ stopping ∗
    "Hconns" ∷ conns ↦$ idle ∗
    "Hshares" ∷ ghostMapAuth γ.shares 1 shares ∗
    "#Hnumbers" ∷ □ ([∗map] c ↦ _b ∈ idle, ∃ number, isConn c number) ∗
    "HR" ∷ (sharesRest R shares ∨ ⌜shares = ∅⌝ ∗ ownServing γ) ∗
    "%Hsame" ∷ ⌜∀ c, (idle !! c).isSome = (shares !! c).isSome⌝)

def isServer (s : Loc) : IProp GF :=
  iprop(∃ (conns ended : Loc) (mu : internal.sync.LockNames),
    "#conns" ∷ structFieldRef server go!"conns" s ↦□ conns ∗
    "#ended" ∷ structFieldRef server go!"ended" s ↦□ ended ∗
    "#Hmu" ∷ sync.isMutex mu (structFieldRef server go!"mu" s) (serverInv γ R s conns) ∗
    "#Hended" ∷ sync.isCond ended
      (interface.mk (go.GoType.PointerType sync.Mutex.ty) #(structFieldRef server go!"mu" s)))

instance isServer_persistent (s : Loc) : Persistent (isServer γ R s) := by
  unfold isServer named; infer_instance

omit [HasExt tcpExt] package_sem in
theorem numbers_insert (idle : GMap Loc Bool) (c : Loc) (b : Bool) (number : w64) :
    □ (isConn (GF := GF) c number ∗ [∗map] c ↦ _b ∈ idle, ∃ number, isConn c number) ⊢
      [∗map] c ↦ _b ∈ (<[c := b]> idle : GMap Loc Bool), ∃ number, isConn (GF := GF) c number := by
  refine BigSepM.bigSepM_intro fun {c' b'} h => ?_
  iintro #⟨Hnew, Hold⟩
  by_cases e : c = c'
  · subst e; iexists number; iexact Hnew
  · iapply BigSepM.bigSepM_lookup ((GMap.lookup_insert_ne idle b e).symm.trans h) $$ Hold

/-! ## The methods -/

omit [HasExt tcpExt] in
theorem wp_newServer [Fractional R] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ R 1 }}
      (App (Val (@! newServer)) (Val #()))
    {{ (s : Loc) (γ : ServerNames), RET #s; isServer γ R s ∗ ownServing γ }} := by
  wp_start as HR
  wp_auto
  iapply wp_fupd
  wp_apply (wp_map_make1 (K := Loc) (V := Bool)) with %conns Hconns
  irename «$r0» => Hs
  generalize «$r0_ptr» = server at *
  iStructNamed Hs
  wp_apply sync.wp_NewCond as %cond #Hended
  ipersist conns
  ipersist ended
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := Qp) with ⟨%shares, Hshares⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%serving, Hserving⟩
  imod sync.init_Mutex (serverInv ⟨shares, serving⟩ R server conns) ⊤ _
    $$ mu [stopping Hconns Hshares HR] with ⟨%mu, #Hmu⟩
  · inext
    unfold serverInv
    iexists false, ∅, ∅
    iframe
    isplitr
    · iintro !>; iapply BigSepM.bigSepM_empty.2; iempintro
    isplitl [HR]
    · ileft; iapply sharesRest_all $$ HR
    ipureintro; intro c; rfl
  imodintro
  iapply HΦ $$ %server %(⟨shares, serving⟩ : ServerNames)
  unfold ownServing
  iframe Hserving
  unfold isServer
  iexists conns, cond, mu
  iframe #

omit [HasExt tcpExt] in
/-- A connection starts, with a share of what is left of `R`. -/
theorem wp_server_start [Fractional R] (s : Loc) (number : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isServer γ R s ∗ ownServing γ }}
      (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"start")) (Val #number))
    {{ (c : Loc) (q : Qp), RET #c; ownServing γ ∗ ownStarted γ c number q ∗ R q }} := by
  wp_start as ⟨#Hserver, Hserving⟩
  unfold isServer
  iNamed Hserver
  wp_auto
  irename «$r0» => Hc
  generalize «$r0_ptr» = c at *
  iStructNamed Hc
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold serverInv at Hinv
  iNamed Hinv
  -- `c` is new memory, so it is not one of the connections in `conns`
  ihave %Hnew : ⌜idle !! c = none⌝ $$ [number]
  · cases Hc : idle !! c with
    | none => ipureintro; rfl
    | some b =>
      icases BigSepM.bigSepM_lookup Hc $$ Hnumbers with ⟨%other, #Hother⟩
      unfold isConn
      iexfalso
      iapply typedPointsto_own_discard_false (by decide : 0 < 8) $$ [$number $Hother]
  have Hnew' : shares !! c = none := by
    have := Hsame c; rw [Hnew] at this; exact Option.not_isSome_iff_eq_none.1 (by simp [← this])
  -- `Serve` has the right to start connections, so it has not taken `R` back
  icases HR with (HR | ⟨-, Hserving'⟩)
  rotate_left
  · iexfalso
    iapply ownServing_exclusive $$ Hserving Hserving'
  icases sharesRest_lend R Hnew' $$ HR with ⟨%q, Hlent, HR⟩
  iapply wp_fupd
  ipersist number
  imod ghost_map_insert c q Hnew' $$ Hshares with ⟨Hshares, Hstarted⟩
  wp_apply wp_mapInsert $$ Hconns with Hconns
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hstopping Hconns Hshares HR]
  · inext
    unfold serverInv
    iexists stopping, <[c := false]> idle, <[c := q]> shares
    iframe
    isplitr
    · iintro !>
      iapply numbers_insert idle c false number
      unfold isConn
      iframe #
    isplitl [HR]
    · ileft; iexact HR
    ipureintro
    intro c'
    simp only [GMap.lookup_insert_eq_iff]
    split
    · rfl
    · exact Hsame c'
  imodintro
  iapply HΦ $$ %c %q
  unfold ownStarted isConn
  iframe # ∗

omit [HasExt tcpExt] in
theorem wp_server_setIdle (s c : Loc) (number : w64) (q : Qp) (b : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isServer γ R s ∗ ownStarted γ c number q }}
      (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"setIdle")) (Val #c)) (Val #b))
    {{ (running : Bool), RET #running; ownStarted γ c number q }} := by
  wp_start as ⟨#Hserver, Hstarted⟩
  unfold isServer
  iNamed Hserver
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold serverInv at Hinv
  iNamed Hinv
  unfold ownStarted
  icases Hstarted with ⟨#Hnumber, Hshare⟩
  icases ghost_map_lookup $$ Hshares Hshare with %Hlookup
  have Hidle : (idle !! c).isSome := by
    rw [Hsame, show shares !! c = some q from Hlookup]; rfl
  wp_apply wp_mapInsert $$ Hconns with Hconns
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hstopping Hconns Hshares HR]
  · inext
    unfold serverInv
    iexists stopping, <[c := b]> idle, shares
    iframe
    isplitr
    · iintro !>
      iapply numbers_insert idle c b number
      iframe #
    ipureintro
    intro c'
    rw [← Hsame c', GMap.lookup_insert_eq_iff]
    split
    · next h => subst h; rw [Hidle]; rfl
    · rfl
  iapply HΦ
  iframe # ∗

omit [HasExt tcpExt] in
/-- `settle` is `setIdle` for a goroutine that does not know whether the connection has finished. -/
theorem wp_server_settle (s c : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ isServer γ R s }}
      (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"settle")) (Val #c))
    {{ (running : Bool), RET #running; True }} := by
  wp_start as #Hserver
  unfold isServer
  iNamed Hserver
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold serverInv at Hinv
  iNamed Hinv
  wp_apply wp_map_lookup2 $$ Hconns with Hconns
  cases found : idle !! c with
  | none =>
    rw [show decide ((none : Option Bool).isSome = true) = false from rfl]
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hstopping Hconns Hshares HR]
    · inext
      unfold serverInv
      iexists stopping, idle, shares
      iframe # ∗
      ipureintro; exact Hsame
    iapply HΦ
    itrivial
  | some before =>
    rw [show decide ((some before).isSome = true) = true from rfl]
    wp_auto
    icases BigSepM.bigSepM_lookup found $$ Hnumbers with ⟨%number, #Hnumber⟩
    wp_apply wp_mapInsert $$ Hconns with Hconns
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hstopping Hconns Hshares HR]
    · inext
      unfold serverInv
      iexists stopping, <[c := true]> idle, shares
      iframe
      isplitr
      · iintro !>
        iapply numbers_insert idle c true number
        iframe #
      ipureintro
      intro c'
      rw [← Hsame c', GMap.lookup_insert_eq_iff]
      split
      · next h => subst h; rw [found]; rfl
      · rfl
    iapply HΦ
    itrivial

omit [HasExt tcpExt] in
theorem wp_server_isStopping (s : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ isServer γ R s }}
      (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"isStopping")) (Val #()))
    {{ (stopping : Bool), RET #stopping; True }} := by
  wp_start as #Hserver
  unfold isServer
  iNamed Hserver
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold serverInv at Hinv
  iNamed Hinv
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hstopping Hconns Hshares HR]
  · inext
    unfold serverInv
    iexists stopping, idle, shares
    iframe # ∗
    ipureintro; exact Hsame
  iapply HΦ
  itrivial

omit [HasExt tcpExt] in
/-- `read` is `tcp.Read`, except that it may fail without it, or fail and drop the data. Then the
server reads no more, but it may still send. What `tcp.Read` takes (`P`) and gives (`Q`) is for the
caller to say: it depends on the invariant of the server, and on the version of HTTP that the
connection speaks. -/
theorem wp_server_read (P : IProp GF) (Q : GoString → Bool → IProp GF) (s c : Loc)
    (number : w64) (q : Qp) (idle : Bool)
    (read :
      {{ P }} (App (App (Val (@! tcp.Read)) (Val #number)) (Val #(W64 16384)))
      {{ (d : GoString) (ok : Bool), RET (PairV #d #ok); Q d ok }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isServer γ R s ∗ ownStarted γ c number q ∗ P }}
      (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"read")) (Val #c)) (Val #idle))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok); ownStarted γ c number q ∗
        if ok then Q d true else P ∨ ∃ d ok, Q d ok }} := by
  wp_start as ⟨#Hserver, Hstarted, Hconn⟩
  ihave #Hnumber : isConn c number $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  unfold isConn readSize
  cases idle with
  | false =>
    wp_auto
    wp_apply read $$ Hconn as %d %ok Hread
    iapply HΦ
    iframe Hstarted
    cases ok with
    | true => simp only [↓reduceIte]; iexact Hread
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; iright; iexists d, false; iexact Hread
  | true =>
    wp_auto
    wp_apply wp_server_setIdle γ R s c number q true $$ [$Hserver $Hstarted] as %running Hstarted
    cases running with
    | false =>
      wp_auto
      iapply HΦ $$ %(go!"") %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hstarted
      ileft; iexact Hconn
    | true =>
    wp_auto
    wp_apply read $$ Hconn as %d %ok Hread
    wp_apply wp_server_setIdle γ R s c number q false $$ [$Hserver $Hstarted] as %running Hstarted
    cases running with
    | false =>
      wp_auto
      iapply HΦ $$ %(go!"") %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hstarted
      iright; iexists d, ok; iexact Hread
    | true =>
      wp_auto
      iapply HΦ
      iframe Hstarted
      cases ok with
      | true => simp only [↓reduceIte]; iexact Hread
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; iright; iexists d, false; iexact Hread

omit [HasExt tcpExt] in
/-- A connection ends, and gives its share back. `I` is what `tcp.Close` needs: the invariant of the
server. -/
theorem wp_server_finish (I : IProp GF) (s c : Loc) (number : w64) (q : Qp)
    (close :
      {{ I }} (App (Val (@! tcp.Close)) (Val #number)) {{ RET #(); (True : IProp GF) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ I ∗
        isServer γ R s ∗ ownStarted γ c number q ∗ R q }}
      (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"finish")) (Val #c))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as ⟨Hhttp, #Hserver, Hstarted, Hlent⟩
  unfold isServer ownStarted
  iNamed Hserver
  icases Hstarted with ⟨#Hnumber, Hshare⟩
  unfold isConn
  wp_auto
  wp_apply close $$ Hhttp
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold serverInv at Hinv
  iNamed Hinv
  icases ghost_map_lookup $$ Hshares Hshare with %Hlookup
  replace Hlookup : shares !! c = some q := Hlookup
  obtain ⟨before, Hidle⟩ : ∃ before, idle !! c = some before := by
    rw [← Option.isSome_iff_exists, Hsame, Hlookup]; rfl
  -- `Serve` takes `R` back only when no connection is left
  icases HR with (HR | ⟨%Hnone, -⟩)
  rotate_left
  · rw [Hnone] at Hlookup; cases Hlookup
  ihave HR := sharesRest_return R Hlookup $$ [$Hlent $HR]
  iapply wp_fupd
  imod ghost_map_delete $$ Hshares Hshare with Hshares
  wp_apply wp_mapDelete $$ Hconns with Hconns
  wp_apply sync.Cond.wp_Signal $$ Hended
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hstopping Hconns Hshares HR]
  · inext
    unfold serverInv
    iexists stopping, GMap.delete c idle, GMap.delete c shares
    iframe
    isplitr
    · iintro !>
      icases (BigSepM.bigSepM_delete Hidle).1 $$ Hnumbers with ⟨-, H⟩
      iexact H
    isplitl [HR]
    · ileft; iexact HR
    ipureintro
    intro c'
    simp only [GMap.lookup_delete_iff]
    split
    · rfl
    · exact Hsame c'
  imodintro
  iapply HΦ
  itrivial

/-- `stop` ends when all connections have given their shares back. -/
theorem wp_server_stop (s : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ isServer γ R s ∗
        ownServing γ }}
      (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"stop")) (Val #()))
    {{ RET #(); R 1 }} := by
  wp_start as ⟨#Hserver, Hserving⟩
  unfold isServer
  iNamed Hserver
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold serverInv at Hinv
  iNamed Hinv
  wp_auto
  wp_apply (wp_map_for_range (fun _ _ => iprop(
      "c" ∷ (∃ c : Loc, c_ptr ↦ c) ∗ "idle" ∷ (∃ b : Bool, idle_ptr ↦ b)))) $$ Hconns
  iintro %keys -
  isplitl [c idle]
  · isplitl [c] <;> (iexists _; iframe)
  isplitr
  · iintro !> %i %key %b ⟨-, %Hkey⟩ ⟨⟨%c', c⟩, ⟨%b', idle⟩⟩
    icases BigSepM.bigSepM_lookup Hkey $$ Hnumbers with ⟨%number, #Hnumber⟩
    unfold isConn
    wp_auto
    cases b with
    | true =>
      wp_auto
      wp_apply wp_SetReadDeadline number (W64 0)
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      isplitl [c] <;> (iexists _; iframe)
    | false =>
      wp_auto
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      isplitl [c] <;> (iexists _; iframe)
  iintro - Hconns
  wp_auto
  ihave HI : ("Hlocked" ∷ sync.ownMutex mu (structFieldRef server go!"mu" s) ∗
      "Hinv" ∷ serverInv γ R s conns : IProp GF) $$ [Hlocked Hstopping Hconns Hshares HR]
  · iframe Hlocked
    unfold serverInv
    iexists true, idle, shares
    iframe # ∗
    ipureintro; exact Hsame
  wp_for HI
  iunfold serverInv at Hinv
  icases Hinv with ⟨%stopping', %idle', %shares', Hinv⟩
  iNamedSuffix Hinv "'"
  wp_apply wp_map_len_lt $$ «Hconns'» as ⟨Hconns, %Hsize⟩
  by_cases Hnone : idle'.size = 0
  rotate_left
  · rw [show decide (sint.Z (W64 0) < sint.Z (W64 (idle'.size : Int))) = true from
      decide_eq_true (by word), ite_eq_left (by simp)]
    wp_auto
    ihave #Hlocker := sync.Mutex_is_Locker mu _ (serverInv γ R s conns) $$ [] Hmu
    · iPkgInit
    wp_apply sync.Cond.wp_Wait ended _ iprop(sync.ownMutex mu _ ∗ serverInv γ R s conns)
      $$ [$Hended $Hlocker $Hlocked «Hstopping'» Hconns «Hshares'» «HR'»] as ⟨Hlocked, Hinv⟩
    · unfold serverInv
      iexists stopping', idle', shares'
      iframe # ∗
      ipureintro; exact Hsame'
    wp_for_post
    iframe
    isplitl [Hlocked]
    · iexact Hlocked
    · iexact Hinv
  · rw [Hnone, show decide (sint.Z (W64 0) < sint.Z (W64 ((0 : Nat) : Int))) = false from rfl,
      ite_eq_right (by simpa using fun h => by cases go.intoVal_inj h), ite_eq_left (by simp)]
    wp_auto
    have Hempty : shares' = ∅ := by
      obtain rfl : idle' = ∅ := (GMap.map_size_empty_iff _).1 Hnone
      refine (GMap.lookup_empty_iff _).1 fun c => ?_
      exact Option.not_isSome_iff_eq_none.1 (by rw [← Hsame' c]; simp)
    icases «HR'» with (HR | ⟨-, «Hserving'»⟩)
    rotate_left
    · iexfalso
      iapply ownServing_exclusive $$ Hserving «Hserving'»
    rw [Hempty]
    ihave HR := sharesRest_empty R $$ HR
    wp_apply sync.Mutex.wp_Unlock
      $$ [$Hmu $Hlocked «Hstopping'» Hconns «Hshares'» Hserving]
    · inext
      unfold serverInv
      iexists stopping', idle', ∅
      iframe
      isplitr
      · iintro !>; iexact «Hnumbers'»
      isplitl [Hserving]
      · iright; iframe Hserving; ipureintro; rfl
      ipureintro; rw [← Hempty]; exact Hsame'
    iapply HΦ $$ HR

end github_com.iasakura.wandler

end proof

end Perennial
