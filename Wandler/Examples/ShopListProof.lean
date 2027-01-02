/-
The list of orders in examples/shop/shop.go follows the model of `Wandler/Examples/Shop.lean`: the
query of `GET /orders` (`wp_pageOf`), the view with its answer (`wp_list`), and the lines of the
answer (`wp_orderLines`). What the two tables that it reads say together is in
`Wandler/Examples/ShopPages.lean`.
-/
module

public import Wandler.Examples.ShopPages
public import Wandler.Examples.ShopProof
public import Wandler.Proof.Url
public import Wandler.Service.JobsView

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.Shop

open Perennial

/-- What `ParseUint` says of a limit is what `pageOf` says of it. -/
theorem limit_of_parsed {digits : GoString} {number : w64} {ok : Bool}
    (parsed : if ok then digits ≠ [] ∧ digits.all Byte.isDigit = true ∧
        uint.nat number = decimalOf digits ∧ uint.nat number ≤ uint.nat (W64 1000)
      else digits = [] ∨ digits.all Byte.isDigit = false ∨
        uint.nat (W64 1000) < decimalOf digits) (after : OrderKey) :
    (Bytes.toNat? digits).bind (fun limit =>
      if 1 ≤ limit ∧ limit ≤ 1000 then some (⟨after, limit⟩ : Page) else none) =
        if ok = true ∧ number ≠ W64 0 then some ⟨after, uint.nat number⟩ else none := by
  have limit : uint.nat (W64 1000) = 1000 := by decide
  rw [limit] at parsed
  unfold Bytes.toNat?
  cases ok with
  | true =>
    obtain ⟨nonempty, isNumber, same, small⟩ := parsed
    rw [ite_eq_left ⟨nonempty, isNumber⟩, Option.bind_some]
    change (if 1 ≤ decimalOf digits ∧ decimalOf digits ≤ 1000 then
      some (⟨after, decimalOf digits⟩ : Page) else none) = _
    rw [← same]
    by_cases isZero : number = W64 0
    · subst isZero
      rw [ite_eq_right (by decide), ite_eq_right (by simp)]
    · have positive : 1 ≤ uint.nat number := by
        refine Nat.one_le_iff_ne_zero.2 fun zero => isZero ?_
        word
      rw [ite_eq_left ⟨positive, small⟩, ite_eq_left ⟨rfl, isZero⟩]
  | false =>
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    rcases parsed with none | notDigits | over
    · rw [ite_eq_right fun h => h.1 none]; rfl
    · rw [ite_eq_right fun h => by rw [notDigits] at h; exact Bool.false_ne_true h.2]; rfl
    · split
      · rw [Option.bind_some]
        exact ite_eq_right fun h => absurd h.2 (Nat.not_le.2 over)
      · rfl

theorem text_of_orderState {text : Bytes} {orderState : OrderState}
    (isState : orderStateOf text = some orderState) : text = orderState.text := by
  by_cases known : ∃ orderState' : OrderState, text = orderState'.text
  · obtain ⟨orderState', rfl⟩ := known
    rw [orderStateOf_text] at isState
    cases isState; rfl
  · have other (orderState' : OrderState) : text ≠ orderState'.text := fun same => known ⟨_, same⟩
    rw [orderStateOf_of_ne (other .placed) (other (.settled .paid)) (other (.settled .declined))]
      at isState
    cases isState

theorem valueOf_eq (params : List Param) (name otherwise : Bytes) :
    valueOf params name otherwise =
      if 1 < (Param.values params name).length then none
      else if (Param.values params name).length = 0 then some otherwise
      else some ((Param.values params name).headD []) := by
  unfold valueOf
  cases Param.values params name with
  | nil => rfl
  | cons value values => cases values <;> simp

/-- A parameter that was not sent is read as empty. -/
theorem valueOf_empty (params : List Param) (name : Bytes) :
    valueOf params name [] =
      if 1 < (Param.values params name).length then none
      else some ((Param.values params name).headD []) := by
  unfold valueOf
  cases Param.values params name with
  | nil => rfl
  | cons value values => cases values <;> simp

end Wandler.Shop

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.shop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.shop.Assumptions]
variable (settings : Shop.Settings) (provider : Shop.Provider) (initial : Shop.State) (names : JobNames)

/-- `pageOf` reads the query of the request as the model does. -/
theorem wp_pageOf (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }}
      (App (Val (@! pageOf)) (Val #r))
    {{ (after : GoString) (limit : w64) (isPage : Bool),
        RET (PairV (PairV #after #limit) #isPage); ownRequest r request ∗
        ⌜Shop.pageOf request = if isPage then some ⟨after, uint.nat limit⟩ else none⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply wp_Request_Query $$ [$Hr] as %sl %isQuery ⟨Hr, Hquery⟩
  unfold Shop.pageOf
  cases isQuery with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hquery with %noQuery
    wp_auto
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; rw [noQuery]; rfl
  | true =>
  simp only [↓reduceIte]
  icases Hquery with ⟨%params, %isQuery, Hparams⟩
  rw [isQuery]
  simp only [Option.bind_eq_bind, Option.bind_some, Shop.valueOf_empty,
    Shop.valueOf_eq params (ascii "limit")]
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hparams] as ⟨Hparams, %few⟩
  wp_apply wandler.wp_Lookup $$ [$Hparams] as -
  rw [show (go!"after" : GoString) = ascii "after" from rfl,
    show (go!"limit" : GoString) = ascii "limit" from rfl]
  have fewAfters : (Param.values params (ascii "after")).length ≤ params.length := by
    unfold Param.values; rw [List.length_map]; exact List.length_filter_le _ _
  have fewLimits : (Param.values params (ascii "limit")).length ≤ params.length := by
    unfold Param.values; rw [List.length_map]; exact List.length_filter_le _ _
  generalize (Param.values params (ascii "after")).headD [] = after
  generalize (Param.values params (ascii "limit")).headD [] = digits
  generalize (Param.values params (ascii "after")).length = afters at fewAfters ⊢
  generalize (Param.values params (ascii "limit")).length = limits at fewLimits ⊢
  wp_if_destruct
  · have twice : 1 < afters := by word
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; rw [ite_eq_left twice]; rfl
  have afterOnce : ¬ 1 < afters := fun h => Hif (by word)
  rw [ite_eq_right afterOnce, Option.bind_some]
  clear Hif
  wp_if_destruct
  · have twice : 1 < limits := by word
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; rw [ite_eq_left twice]; rfl
  have limitOnce : ¬ 1 < limits := fun h => Hif (by word)
  rw [ite_eq_right limitOnce]
  clear Hif
  wp_join iprop(∃ sent : GoString, "digits" ∷ digits_ptr ↦ sent ∗
      "%isSent" ∷ ⌜(if limits = 0 then some (ascii "100") else some digits) = some sent⌝)
    with [digits] as HJ
  · have none : limits = 0 := by word
    iexists _
    iframe
    ipureintro; rw [ite_eq_left none]; rfl
  · iexists _
    iframe
    ipureintro; exact ite_eq_right fun none => Hif (by rw [none]; rfl)
  iNamed HJ
  rw [isSent, Option.bind_some]
  wp_auto
  wp_apply wp_ParseUint as %limit %isNumber %parsed
  rw [Shop.limit_of_parsed parsed]
  cases isNumber with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; simp
  | true =>
  wp_auto
  by_cases isZero : limit = W64 0
  · rw [decide_true_of isZero]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; simp [isZero]
  · rw [decide_false_of isZero]
    wp_auto
    iapply HΦ $$ %_ %_ %true
    iframe
    ipureintro; exact ite_eq_left ⟨rfl, isZero⟩

/-- What `orderLines` makes of a page of the amounts and the same page of the states: the body of
the answer that the model gives, or false if they do not fit together. -/
theorem wp_orderLines (amountRows stateRows : GoSlice) (amounts states : List KvRow) :
    {{ (amountRows ↦* amounts.map KvRow.toGo ∗ stateRows ↦* states.map KvRow.toGo : IProp GF) }}
      (App (App (Val (@! orderLines)) (Val #amountRows)) (Val #stateRows))
    {{ (lines : GoSlice) (fit : Bool), RET (PairV #lines #fit);
        if fit then ∃ rows : List (Shop.OrderKey × Shop.Order),
          ⌜Shop.ordersOf amounts states = some rows⌝ ∗ lines ↦* Shop.pageBody rows
        else ⌜Shop.ordersOf amounts states = none⌝ }} := by
  wp_start as ⟨Hamounts, Hstates⟩
  wp_auto
  ihave %amountsLen := ownSlice_len $$ Hamounts
  ihave %statesLen := ownSlice_len $$ Hstates
  simp only [List.length_map] at amountsLen statesLen
  by_cases same : amounts.length = states.length
  rotate_left
  · rw [decide_false_of (show ¬ amountRows.len = stateRows.len from fun h => same (by word))]
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; exact Shop.ordersOf_length same
  rw [decide_true_of (show amountRows.len = stateRows.len by word)]
  wp_auto
  ihave HI : (∃ (done : Nat) (rows : List (Shop.OrderKey × Shop.Order)) (sl : GoSlice)
      (row : kv.Row)
      (number : w64),
      "i" ∷ i_ptr ↦ W64 (done : Int) ∗ "number" ∷ at_ptr ↦ number ∗ "row" ∷ row_ptr ↦ row ∗
      "lines" ∷ lines_ptr ↦ sl ∗
      "Hlines" ∷ sl ↦* Shop.pageBody rows ∗
      "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
      "Hamounts" ∷ amountRows ↦* amounts.map KvRow.toGo ∗
      "Hstates" ∷ stateRows ↦* states.map KvRow.toGo ∗
      "%Hdone" ∷ ⌜done ≤ amounts.length⌝ ∗
      "%Hrows" ∷ ⌜Shop.ordersOf (amounts.take done) (states.take done) = some rows⌝ : IProp GF)
    $$ [i «at» row lines Hamounts Hstates]
  · iexists 0, [], slice.nil, _, _
    rw [show (zero_val GoSlice) = slice.nil from rfl,
      show Shop.pageBody [] = [] from rfl]
    iframe
    isplitr
    · unfold named; iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    ipureintro; exact ⟨Nat.zero_le _, rfl⟩
  wp_for HI
  by_cases more : done < amounts.length
  rotate_left
  · obtain rfl : done = amounts.length := by omega
    rw [decide_false_of (by word), ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    iapply HΦ $$ %_ %true
    simp only [↓reduceIte]
    iexists rows
    iframe
    ipureintro
    rwa [List.take_length, same, List.take_length] at Hrows
  have more' : done < states.length := same ▸ more
  rw [loop_on (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index amountRows _ _ _ amounts[done].toGo (by word) $$ [Hamounts]
    as Hamounts
  · iframe Hamounts
    ipureintro
    rw [show (sint.Z (W64 (done : Int))).toNat = done by word, List.getElem?_map,
      List.getElem?_eq_getElem more]
    rfl
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index stateRows _ _ _ states[done].toGo (by word) $$ [Hstates] as Hstates
  · iframe Hstates
    ipureintro
    rw [show (sint.Z (W64 (done : Int))).toNat = done by word, List.getElem?_map,
      List.getElem?_eq_getElem more']
    rfl
  -- what the two rows mean for the pages
  have goesOn (row : Shop.OrderKey × Shop.Order)
      (isRow : Shop.orderOf amounts[done] states[done] = some row) :
      Shop.ordersOf (amounts.take (done + 1)) (states.take (done + 1)) = some (rows ++ [row]) := by
    rw [← List.take_append_getElem more, ← List.take_append_getElem more']
    exact Shop.ordersOf_append Hrows (by simp only [Shop.ordersOf, isRow]; rfl)
  have ends (broken : Shop.orderOf amounts[done] states[done] = none) :
      Shop.ordersOf amounts states = none := by
    have both := Shop.ordersOf_broken (amounts := amounts.take done) (states := states.take done)
      (amounts' := amounts.drop (done + 1)) (states' := states.drop (done + 1))
      (by rw [List.length_take, List.length_take, same]) broken
    rwa [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop,
      List.take_append_drop] at both
  generalize amounts[done] = amount at goesOn ends
  generalize states[done] = state at goesOn ends
  unfold Shop.orderOf at goesOn ends
  by_cases sameKey : state.1 = amount.1
  rotate_left
  · rw [decide_false_of sameKey]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; exact ends (ite_eq_right sameKey)
  rw [decide_true_of sameKey]
  rw [ite_eq_left sameKey] at goesOn ends
  wp_auto
  cases isState : Shop.orderStateOf state.2 with
  | none =>
    rw [isState] at ends
    have other (text : Shop.OrderState) : ¬ state.2 = text.text := fun same => by
      rw [same, Shop.orderStateOf_text] at isState; cases isState
    rw [decide_false_of (show ¬ state.2 = go!"placed" from other .placed)]
    wp_auto
    rw [decide_false_of (show ¬ state.2 = go!"paid" from other (.settled .paid))]
    wp_auto
    rw [decide_false_of (show ¬ state.2 = go!"declined" from other (.settled .declined))]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; exact ends rfl
  | some orderState =>
  have isText := Shop.text_of_orderState isState
  obtain ⟨added, further, body⟩ : ∃ added : Shop.OrderKey × Shop.Order,
      Shop.ordersOf (amounts.take (done + 1)) (states.take (done + 1)) = some (rows ++ [added]) ∧
      Shop.pageBody (rows ++ [added]) = Shop.pageBody rows ++
        (go!"/orders/" ++ amount.1 ++ go!" " ++ state.2 ++ go!" " ++ amount.2 ++ go!"\n") :=
    ⟨(amount.1, ⟨amount.2, orderState⟩), goesOn _ (by rw [isState]; rfl), by
      rw [isText]; simp [Shop.pageBody, Shop.Order.listed, ascii]⟩
  clear goesOn ends isState
  rcases orderState with _ | _ | _
  all_goals
    first
    | rw [decide_true_of (show state.2 = go!"placed" from isText)]
    | rw [decide_false_of (show ¬ state.2 = go!"placed" by rw [isText]; decide)]
      wp_auto
      first
      | rw [decide_true_of (show state.2 = go!"paid" from isText)]
      | rw [decide_false_of (show ¬ state.2 = go!"paid" by rw [isText]; decide)]
        wp_auto
        rw [decide_true_of (show state.2 = go!"declined" from isText)]
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hlines $Hcap $Hbytes] as %sl' ⟨Hlines, Hcap, -⟩
    wp_for_post
    iframe
    iexists done + 1, rows ++ [added], sl', _, _
    rw [show W64 ((done + 1 : Nat) : Int) = W64 (done : Int) + W64 1 by word]
    iframe
    isplitl
    · rw [body]
      iexact Hlines
    ipureintro; exact ⟨more, further⟩

/-- `tenantIn` finds the tenant that the session has in what the view sees. -/
theorem wp_tenantIn (v : kv.View) (sees : Option KvStore) (token : GoString) (now : w64)
    (seen : ∀ store, sees = some store → ∃ state, Shop.Stores settings store state) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗ kv.ownView v sees }}
      (App (App (App (Val (@! tenantIn)) (Val #v)) (Val #token)) (Val #now))
    {{ (tenant : Option GoString), RET (PairV #(tenant.getD (go!"")) #tenant.isSome);
        kv.ownView v sees ∗
        ⌜∀ store, sees = some store → tenant = Shop.tenantIn store token (uint.nat now)⌝ }} := by
  iintro %Φ ⟨#Hkv, Hv⟩ HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply secret.wp_Digest
  rw [show (go!"sessions" : GoString) = ascii "sessions" from rfl,
    show (go!"tenants" : GoString) = ascii "tenants" from rfl]
  have noTenant : (PairV #(go!"") #false : val) =
      PairV #((none : Option GoString).getD (go!"")) #(none : Option GoString).isSome := rfl
  wp_apply kv.wp_View_Get $$ [$Hkv $Hv] as %row ⟨Hv, %isRow⟩
  wp_apply wp_Cut as %digits %user %isOpen %cut
  cases isOpen with
  | false =>
    wp_auto
    rw [noTenant]
    iapply HΦ $$ %none
    iframe Hv
    ipureintro
    intro store same
    unfold Shop.tenantIn
    rw [← isRow store same, show Wandler.cutByte Byte.space (row.getD []) = none from cut]
    rfl
  | true =>
    have number (store : KvStore) (same : sees = some store) : ∃ ends : Nat,
        digits = Bytes.ofNat ends ∧ ends < 2 ^ 64 ∧
        Shop.tenantIn store token (uint.nat now) =
          if ends ≤ uint.nat now then none else store !! (ascii "tenants", user) := by
      obtain ⟨state, stores⟩ := seen store same
      obtain ⟨value, stored, cut'⟩ := Shop.row_of_cut (row := some row) cut
      obtain ⟨ends, -, isNumber, fits⟩ :=
        stores.open_session ((isRow store same).symm.trans stored) cut'
      refine ⟨ends, isNumber, fits, ?_⟩
      unfold Shop.tenantIn
      rw [← isRow store same,
        show Wandler.cutByte Byte.space (row.getD []) = some (digits, user) from cut]
      simp only [Option.bind_eq_bind, Option.bind_some, isNumber, Bytes.toNat?_ofNat]
    wp_auto
    wp_apply wp_ParseUint as %ends %ok %parsed
    wp_if_destruct
    · rw [noTenant]
      iapply HΦ $$ %none
      iframe Hv
      ipureintro
      intro store same
      obtain ⟨ends', isNumber, fits, found⟩ := number store same
      rw [found, ite_eq_left (parsed_number parsed isNumber fits ▸ Int.ofNat_le.1 Hif)]
    · wp_apply kv.wp_View_Get $$ [$Hkv $Hv] as %tenant ⟨Hv, %isTenant⟩
      iapply HΦ $$ %tenant
      iframe Hv
      ipureintro
      intro store same
      obtain ⟨ends', isNumber, fits, found⟩ := number store same
      obtain rfl := parsed_number parsed isNumber fits
      rw [found, ite_eq_right fun over => Hif (Int.ofNat_le.2 over)]
      exact isTenant store same

/-- `refuse` takes an action that needs a tenant, if the session has none. -/
theorem wp_refuse (s w : Loc) (token : GoString) (now : w64) (action : Shop.Action)
    (needs : Shop.NeedsTenant token (uint.nat now) action) :
    Answers (GF := GF) settings provider initial names s w (uint.nat now) action
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"refuse"))
        (Val #w)) (Val #token)) (Val #now)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  unfold Shop.answer
  wp_auto
  ipersist token
  ipersist now
  wp_apply wp_transact settings provider initial names s (.request requestId) action _ _
    iprop(True) (fun result => iprop(⌜result = .refused⌝)) (fun _ => by iintro -; itrivial)
    $$ [$Hpkg $Hserver $Hleft] as %committed Hout
  · isplitr
    · itrivial
    iintro !> %t %Ψ !> ⟨-, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_tenantOf settings provider initial names $$ [$Hdb $Hcalls $Happ $Ht]
      as %tenant %txn ⟨Ht, %Hfinds⟩
    cases tenant with
    | none =>
      simp only [Option.isSome_none, Bool.not_false]
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists .refused
      ipureintro; exact ⟨Hfinds action needs, rfl⟩
    | some tenant =>
      simp only [Option.isSome_some, Bool.not_true]
      iapply HΨ $$ %false %_
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    iapply HΦ $$ %(Shop.Result.unavailable.responseAt (uint.nat now))
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isRefused⟩
    subst isRefused
    wp_auto
    unfold timed
    wp_apply wp_forbid w [Shop.timeField (uint.nat now)] $$ [$Hw] as Hw
    iapply HΦ $$ %(Shop.Result.refused.responseAt (uint.nat now))
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h

/-- `GET /orders`. -/
theorem wp_list (s w : Loc) (token after : GoString) (limit now : w64) :
    Answers (GF := GF) settings provider initial names s w (uint.nat now)
      (.list token ⟨after, uint.nat limit⟩ (uint.nat now))
      (App (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"list"))
        (Val #w)) (Val #token)) (Val #after)) (Val #limit)) (Val #now)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  wp_auto
  rw [show (go!"amounts/" : GoString) = ascii "amounts/" from rfl,
    show (go!"states/" : GoString) = ascii "states/" from rfl]
  obtain ⟨next, isNext, taken⟩ : ∃ next : CallResult Shop.Result → Shop.ShopProcedure,
      Shop.answer (uint.nat now) (.list token ⟨after, uint.nat limit⟩ (uint.nat now)) =
        .perform (.own (.list token ⟨after, uint.nat limit⟩ (uint.nat now))) next ∧
      ∀ result : Shop.Result, next (.own result) = .respond (result.responseAt (uint.nat now)) :=
    ⟨_, rfl, fun _ => rfl⟩
  rw [isNext]
  wp_apply kv.wp_BeginViewAs names (Shop.Stores settings) (.request requestId)
    (.list token ⟨after, uint.nat limit⟩ (uint.nat now)) next
    (Shop.listIn token ⟨after, uint.nat limit⟩ (uint.nat now)) Shop.step_listIn
    $$ [$Hdb $Hcalls $Happ $Hleft] as %v %sees ⟨Hv, %seen, Hleft⟩
  wp_apply wp_tenantIn settings v sees token now seen $$ [$Hv] as %tenant ⟨Hv, %isTenant⟩
  cases tenant with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    wp_apply kv.wp_View_End $$ [$Hv]
    have noResult :
        sees.bind (Shop.listIn token ⟨after, uint.nat limit⟩ (uint.nat now)) = none := by
      cases sees with
      | none => rfl
      | some store =>
        rw [Option.bind_some, Shop.listIn, ← isTenant store rfl]; rfl
    rw [leftInView_none noResult, ← isNext]
    wp_apply wp_refuse settings provider initial names s w token now
      (.list token ⟨after, uint.nat limit⟩ (uint.nat now)) ⟨rfl, rfl⟩ requestId
      $$ [$Hpkg $Hserver $Hw $Hleft]
      as %response ⟨Hw, %isValid, Hleft⟩
    iapply HΦ $$ %response
    iframe
    ipureintro; exact isValid
  | some tenant =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    wp_apply kv.wp_View_List $$ [$Hv] as %amounts %amountRows ⟨Hamounts, Hv, -, %amountsPage⟩
    wp_apply kv.wp_View_List $$ [$Hv] as %states %stateRows ⟨Hstates, Hv, -, %statesPage⟩
    wp_apply kv.wp_View_End $$ [$Hv]
    cases sees with
    | none =>
      rw [leftInView_none (Option.bind_none _), Option.isSome_none]
      wp_auto
      imod App.refuseAs names (Shop.Stores settings) (.request requestId) _ _ .unavailable
        (fun _ => .unavailable) $$ Hdb Hcalls Happ Hleft with Hleft
      rw [taken]
      wp_apply wp_unavailable $$ [$Hw] as Hw
      iapply HΦ $$ %(Shop.Result.unavailable.responseAt (uint.nat now))
      iframe
      ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
    | some store =>
    have isResult : Shop.listIn token ⟨after, uint.nat limit⟩ (uint.nat now) store =
        some (Shop.listResult amounts states) := by
      rw [Shop.listIn, ← isTenant store rfl, Option.map_some,
        (store.isPage_page _).unique (amountsPage store rfl),
        (store.isPage_page _).unique (statesPage store rfl)]
    rw [leftInView_some (resultOf := Shop.listIn token ⟨after, uint.nat limit⟩ (uint.nat now))
      (sees := some store) isResult, taken, Option.isSome_some]
    wp_auto
    wp_apply wp_orderLines $$ [$Hamounts $Hstates] as %lines %fit Hlines
    unfold Shop.listResult
    cases fit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hlines with %apart
      rw [apart]
      wp_auto
      wp_apply wp_unavailable $$ [$Hw] as Hw
      iapply HΦ $$ %(Shop.Result.unavailable.responseAt (uint.nat now))
      iframe
      ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
    | true =>
      simp only [↓reduceIte]
      icases Hlines with ⟨%rows, %together, Hlines⟩
      rw [together]
      wp_auto
      wp_apply wp_bytes_to_string $$ [$Hlines] as -
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %((Shop.Result.page rows).responseAt (uint.nat now))
      iframe
      ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h

end proof

end github_com.iasakura.wandler.examples.shop

end Perennial
