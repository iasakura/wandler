/-
The handlers of examples/stock/stock.go follow the model of `Wandler/Examples/Stock.lean`.
-/
module

public import Perennial.Proof.sync.Link
public import Wandler.App.Contract
public import Wandler.Examples.Stock
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Http
public import Wandler.Proof.Json.Lists
public import Wandler.Proof.Request
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.stock

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.Stock

open Perennial

instance : Pos.Countable Item :=
  .ofInjective (fun item => Pos.Countable.encode (item.name, item.quantity)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; simpa using h

instance : Pos.Countable stockApp.State := inferInstanceAs (Pos.Countable (List Item))
instance : Pos.Countable stockApp.Result := inferInstanceAs (Pos.Countable (List Item))

/-- `itemOf?`, as `readItem` computes it. -/
theorem itemOf_eq {json : Json} {name : Bytes} {quantity : Int} {hasName hasQuantity : Bool}
    (hname : (json.get (ascii "name")).string? = if hasName then some name else none)
    (hquantity : (json.get (ascii "quantity")).int64? = if hasQuantity then some quantity else none) :
    itemOf? json = if hasName = true ∧ hasQuantity = true ∧ 0 ≤ quantity then some ⟨name, quantity⟩
      else none := by
  rw [itemOf?, hname, hquantity]
  cases hasName <;> cases hasQuantity <;> simp

end Wandler.Stock

namespace Perennial

open Wandler Wandler.Stock Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.stock

open json (isValue areElements areMembers Value)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.stock.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.examples.stock :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.examples.stock :=
  build_get_is_pkg_init_wf

/-! ## What a `Store` is -/

variable (names : AppNames)

/-- What `mu` protects: the slice of the items, which are those of the model's state. -/
def storeInv (s : Loc) : IProp GF :=
  iprop(∃ (items : List Item) (slice : GoSlice) (vs : List Value),
    "Hitems" ∷ s.[Store, go!"items"] ↦ slice ∗
    "Hslice" ∷ slice ↦* vs ∗
    "Hcap" ∷ ownSliceCap Value slice (DFrac.own 1) ∗
    "#Hvalues" ∷ areElements vs (items.map Item.toJson) ∗
    "Hstate" ∷ stockApp.modelState names items)

def isStore (s : Loc) : IProp GF :=
  iprop(∃ (mu : Loc) (γ : internal.sync.LockNames),
    "#HmuField" ∷ s.[Store, go!"mu"] ↦□ mu ∗
    "#Hmu" ∷ sync.isMutex γ mu (storeInv names s) ∗
    "#Happ" ∷ stockApp.isApp names)

instance isStore_persistent (s : Loc) : Persistent (isStore (GF := GF) names s) := by
  unfold isStore named; infer_instance

/-! ## The handlers -/

theorem wp_respondError (w : Loc) (status : Nat) (message : GoString)
    (hstatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial : IProp GF) }}
      (App (App (App (Val (@! respondError)) (Val #w)) (Val #(W64 (status : Int)))) (Val #message))
    {{ RET #(); ownWriter w (errorResponse status message) }} := by
  wp_start as Hw
  wp_auto
  wp_apply json.wp_String as %text #Htext
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply json.wp_Object _ _ _ [(go!"error", .string message)] $$ [$Hsl] as %v #Hv
  · iapply json.areMembers_cons
    iframe Htext
    iapply json.areMembers_nil
  wp_apply json.wp_Respond w status v _ hstatus $$ [$Hw $Hv] as Hw
  iapply HΦ
  rw [errorResponse, show ascii "error" = go!"error" by decide]
  iframe Hw

/-- `readItem(r)` returns the item that the body of the request describes, if there is one. -/
theorem wp_readItem (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }} (App (Val (@! readItem)) (Val #r))
    {{ (v : Value) (ok : Bool), RET (PairV #v #ok);
        match request.json.bind itemOf? with
        | some item => ⌜ok = true⌝ ∗ isValue v item.toJson
        | none => ⌜ok = false⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply json.wp_Body $$ [$Hr] as %body %isJson ⟨-, Hbody⟩
  cases request.json with
  | none =>
    icases Hbody with %Hbody
    subst Hbody
    wp_auto
    wp_apply json.wp_Null as %v -
    iapply HΦ $$ %_ %false
    dsimp only [Option.bind_none]
    ipureintro; rfl
  | some body' =>
    icases Hbody with ⟨%Hok, #Hbody⟩
    subst Hok
    wp_auto
    wp_apply json.wp_Value_Get $$ [$Hbody] as %name #Hname
    wp_apply json.wp_Value_AsString $$ [$Hname] as %text %hasName %Hname
    wp_apply json.wp_Value_Get $$ [$Hbody] as %number #Hnumber
    wp_apply json.wp_Value_AsInt $$ [$Hnumber] as %quantity %hasQuantity %Hquantity
    rw [Option.bind_some, itemOf_eq Hname Hquantity]
    wp_join (v := #(!decide (hasName = true ∧ hasQuantity = true ∧ 0 ≤ sint.Z quantity))) at
      (if: _ then #true else _) with [hasQuantity quantity]
    · cases hasName <;> cases hasQuantity <;> wp_auto <;> iframe <;> ipureintro <;>
        first | rfl | exact congrArg _ (by rw [Bool.eq_iff_iff]; simp)
    by_cases Hthis : hasName = true ∧ hasQuantity = true ∧ 0 ≤ sint.Z quantity
    case neg =>
      rw [decide_false_of Hthis]
      wp_auto
      wp_apply json.wp_Null as %v -
      iapply HΦ $$ %_ %false
      rw [ite_eq_right Hthis]
      ipureintro; rfl
    obtain ⟨rfl, rfl, Hpos⟩ := Hthis
    rw [decide_true_of ⟨rfl, rfl, Hpos⟩]
    wp_auto
    wp_apply json.wp_String as %text' #Htext
    wp_apply json.wp_Int as %number' #Hnumber'
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply json.wp_Object _ _ _ 
      [(go!"name", .string text), (go!"quantity", .int (sint.Z quantity))] $$ [$Hsl]
      as %v #Hv
    · rw [show ∀ a b z : json.Member, [a, z].set (sint.nat (W64 (0 + 1))) b = [a, b] from
        fun _ _ _ => rfl]
      iapply json.areMembers_cons
      iframe Htext
      iapply json.areMembers_cons
      iframe Hnumber'
      iapply json.areMembers_nil
    iapply HΦ $$ %v %true
    rw [ite_eq_left ⟨rfl, rfl, Hpos⟩]
    dsimp only
    rw [Item.toJson, show ascii "name" = go!"name" by decide,
      show ascii "quantity" = go!"quantity" by decide]
    iframe Hv
    ipureintro; rfl

variable [HasExt tcpExt]

theorem wp_add (s w r : Loc) (request : Wandler.Request) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.stock ∗
        isStore names s ∗ ownRequest r request ∗ ownWriter w .initial ∗
        stockApp.remaining names requestId (match request.json.bind itemOf? with
          | some item => .perform (.add item) fun _ => .respond (addedResponse item)
          | none => .respond badItem) }}
      (App (App (Val (s @!! go.GoType.PointerType Store.ty @!! go!"add")) (Val #w)) (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        stockApp.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hstore, Hr, Hw, Hleft⟩
  unfold isStore
  iNamed Hstore
  wp_auto
  wp_apply wp_readItem $$ [$Hr] as %v %ok Hitem
  cases request.json.bind itemOf? with
  | none =>
    icases Hitem with %Hitem
    subst Hitem
    wp_auto
    wp_apply wp_respondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %badItem
    iframe
    ipureintro
    exact Response.json_valid (by omega) (by omega)
  | some item =>
    icases Hitem with ⟨%Hok, #Hv⟩
    subst Hok
    wp_auto
    wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
    unfold storeInv
    iNamed Hinv
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hslice $Hcap $Hsl] as %slice' ⟨Hslice, Hcap, -⟩
    imod stockApp.commit names (fun _ _ => CoPset.mem_full) requestId (.add item) _ items
      (items ++ [item]) items ⟨rfl, rfl⟩ $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hitems Hslice Hcap Hstate]
    · inext
      iexists items ++ [item], slice', vs ++ [v]
      iframe
      rw [List.map_append, List.map_cons, List.map_nil]
      unfold named
      iapply json.areElements_snoc
      iframe #
    wp_apply json.wp_Respond w 201 v _ (by omega) $$ [$Hw $Hv] as Hw
    iapply HΦ $$ %(addedResponse item)
    iframe
    ipureintro
    exact Response.json_valid (by omega) (by omega)

theorem wp_list (s w : Loc) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.stock ∗
        isStore names s ∗ ownWriter w .initial ∗
        stockApp.remaining names requestId
          (.perform .list fun items => .respond (listResponse items)) }}
      (App (Val (s @!! go.GoType.PointerType Store.ty @!! go!"list")) (Val #w))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        stockApp.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hstore, Hw, Hleft⟩
  unfold isStore
  iNamed Hstore
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold storeInv
  iNamed Hinv
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, Hslcap⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hslcap $Hslice] as %copy ⟨Hcopy, -, Hslice⟩
  imod stockApp.commit names (fun _ _ => CoPset.mem_full) requestId .list _ items items items
    ⟨rfl, rfl⟩ $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hitems Hslice Hcap Hstate]
  · inext
    iexists items, slice, vs
    iframe # ∗
  rw [List.nil_append]
  wp_apply json.wp_Array $$ [$Hcopy $Hvalues] as %v #Hv
  wp_apply json.wp_Respond w 200 v _ (by omega) $$ [$Hw $Hv] as Hw
  iapply HΦ $$ %(listResponse items)
  iframe
  ipureintro
  exact Response.json_valid (by omega) (by omega)

/-! ## The server -/

theorem wp_ServeHTTP (s w r : Loc) (request : Wandler.Request) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.stock ∗
        isStore names s ∗ ownRequest r request ∗ ownWriter w .initial ∗
        stockApp.remaining names requestId (stockProcedure request) }}
      (App (App (Val (s @!! go.GoType.PointerType Store.ty @!! go!"ServeHTTP")) (Val #w)) (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        stockApp.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hstore, Hr, Hw, Hleft⟩
  wp_auto
  wp_apply wp_Request_Match $$ [$Hr] as %rest %isMatch ⟨Hr, %Hmatch⟩
  have Hadd : IsAdd request ↔ isMatch = true ∧ rest = [] := by
    unfold IsAdd
    rw [show request.match? (ascii "POST") (ascii "/items") = _ from Hmatch]
    cases isMatch <;> simp
  unfold stockProcedure
  wp_join (v := #(decide (isMatch = true ∧ rest = []))) at
    (if: _ then _ else #false) with [afterAdd]
  · cases isMatch <;> wp_auto <;> iframe <;> ipureintro <;> simp
  by_cases Hthis : isMatch = true ∧ rest = []
  · rw [decide_true_of Hthis, ite_eq_left (Hadd.2 Hthis)]
    wp_auto
    wp_apply wp_add $$ [$Hpkg $Hstore $Hr $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  rw [decide_false_of Hthis, ite_eq_right fun h => Hthis (Hadd.1 h)]
  clear Hthis Hadd Hmatch
  wp_auto
  wp_apply wp_Request_Match $$ [$Hr] as %rest' %isMatch' ⟨Hr, %Hmatch⟩
  have Hlist : IsList request ↔ isMatch' = true ∧ rest' = [] := by
    unfold IsList
    rw [show request.match? (ascii "GET") (ascii "/items") = _ from Hmatch]
    cases isMatch' <;> simp
  wp_join (v := #(decide (isMatch' = true ∧ rest' = []))) at
    (if: _ then _ else #false) with [afterList]
  · cases isMatch' <;> wp_auto <;> iframe <;> ipureintro <;> simp
  by_cases Hthis : isMatch' = true ∧ rest' = []
  · rw [decide_true_of Hthis, ite_eq_left (Hlist.2 Hthis)]
    wp_auto
    wp_apply wp_list $$ [$Hpkg $Hstore $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  rw [decide_false_of Hthis, ite_eq_right fun h => Hthis (Hlist.1 h)]
  wp_auto
  wp_apply wp_respondError w 404 _ (by omega) $$ [$Hw] as Hw
  iapply HΦ $$ %Stock.notFound
  iframe
  ipureintro
  exact Response.json_valid (by omega) (by omega)

/-- `New` makes a store without items. -/
theorem wp_New :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.stock ∗
        stockApp.isApp names ∗ stockApp.modelState names stockApp.initial }}
      (App (Val (@! New)) (Val #()))
    {{ (s : Loc), RET #s; isStore names s }} := by
  wp_start as ⟨#Happ, Hstate⟩
  iapply wp_fupd
  wp_auto
  irename «$v0» => Hmu
  generalize «$v0_ptr» = mu at *
  irename «$r0» => Hs
  generalize «$r0_ptr» = s at *
  iStructNamed Hs
  ipersist mu
  ihave Hslice : (slice.nil ↦* ([] : List Value) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Value slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  imod sync.init_Mutex (storeInv names s) ⊤ mu $$ Hmu [items Hslice Hcap Hstate] with ⟨%γ, #Hmu⟩
  · inext
    unfold storeInv
    iexists [], slice.nil, []
    iframe
    rw [List.map_nil, areElements]
    ipureintro; rfl
  imodintro
  iapply HΦ
  unfold isStore
  iexists mu, γ
  iframe #

/-- The store is a handler for the contract of the model. -/
theorem isStore_isHandler (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.stock -∗
      isStore names s -∗
      isHandler (Contract.ofApp stockApp names).pre (Contract.ofApp stockApp names).post
        (interface.mk (go.PointerType Store.ty) #s) := by
  iintro #Hpkg #Hstore
  unfold isHandler
  rw [show (Contract.ofApp stockApp names : Contract GF).pre = fun requestId request =>
      stockApp.remaining names requestId (stockProcedure request) from rfl,
    show (Contract.ofApp stockApp names : Contract GF).post = fun requestId _ response =>
      stockApp.remaining names requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP names s w r request requestId $$ [$Hpkg $Hstore $Hr $Hw $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.examples.stock

end Perennial
