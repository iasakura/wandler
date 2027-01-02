/-
The functions of examples/ledger/ledger.go that need no database: how it reads requests and rows, and
writes rows and JSON. Each theorem `wp_f` says what the Go function `f` returns, in the words of the model
(`Wandler/Examples/Ledger.lean`) and of its database (`Wandler/Examples/LedgerStores.lean`). The handlers
are in `Wandler/Examples/LedgerProof.lean`.
-/
module

public import Wandler.Examples.LedgerStores
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Input
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Http
public import Wandler.Proof.Json.Init
public import Wandler.Proof.Json.Lists
public import Wandler.Proof.Kv
public import Wandler.Proof.Number
public import Wandler.Proof.Program
public import Wandler.Proof.Request
public import Wandler.Proof.Retry
public import Wandler.Proof.Url
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.ledger

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.ledger

open json (isValue areElements areMembers Value)

/-- The Go value of a transfer. -/
def goTransfer [GooseExts] [GoGlobalContext] (x : Ledger.Transfer) : transfer :=
  ⟨x.id, x.source, x.target, W64 (x.amount : Int)⟩

/-- `transferOf?`, as `readTransfer` computes it. -/
theorem transferOf_eq {id : Ledger.TransferId} {request : Wandler.Request} {json : Json}
    (isJson : request.json = some json) {source target : Bytes} {amount : Int}
    {hasSource hasTarget hasAmount : Bool}
    (isSource : (json.get (ascii "from")).string? = if hasSource then some source else none)
    (isTarget : (json.get (ascii "to")).string? = if hasTarget then some target else none)
    (isAmount : (json.get (ascii "amount")).int64? = if hasAmount then some amount else none) :
    Ledger.transferOf? id request =
      if hasSource = true ∧ hasTarget = true ∧ hasAmount = true ∧ Wandler.IsName id ∧
        Wandler.IsName source ∧ Wandler.IsName target ∧ source ≠ target ∧ 1 ≤ amount then
        some ⟨id, source, target, amount.toNat⟩ else none := by
  unfold Ledger.transferOf?
  simp only [isJson, isSource, isTarget, isAmount, Option.bind_eq_bind, Option.bind_some]
  cases hasSource <;> cases hasTarget <;> cases hasAmount <;> simp

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.ledger.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.examples.ledger

/-! ## Requests -/

/-- `readTransfer(id, r)` returns the transfer that the request describes, if it describes one. -/
theorem wp_readTransfer (id : GoString) (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }}
      (App (App (Val (@! readTransfer)) (Val #id)) (Val #r))
    {{ (x : transfer) (ok : Bool), RET (PairV #x #ok);
        ⌜match Ledger.transferOf? id request with
          | some described => ok = true ∧ x = goTransfer described
          | none => ok = false⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply json.wp_Body $$ [$Hr] as %body %isJson ⟨-, Hbody⟩
  cases Hjson : request.json with
  | none =>
    icases Hbody with %Hbody
    subst Hbody
    wp_auto
    iapply HΦ $$ %(zero_val transfer) %false
    ipureintro
    rw [show Ledger.transferOf? id request = none by unfold Ledger.transferOf?; rw [Hjson]; rfl]
  | some value =>
    icases Hbody with ⟨%Hok, #Hbody⟩
    subst Hok
    wp_auto
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member #Hmember
    wp_apply json.wp_Value_AsString $$ [$Hmember] as %source %hasSource %isSource
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member' #Hmember'
    wp_apply json.wp_Value_AsString $$ [$Hmember'] as %target %hasTarget %isTarget
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member'' #Hmember''
    wp_apply json.wp_Value_AsInt $$ [$Hmember''] as %amount %hasAmount %isAmount
    have answer := transferOf_eq (id := id) Hjson isSource isTarget isAmount
    have refuse (wrong : ¬ (hasSource = true ∧ hasTarget = true ∧ hasAmount = true ∧
        Wandler.IsName id ∧ Wandler.IsName source ∧ Wandler.IsName target ∧ source ≠ target ∧
        1 ≤ sint.Z amount)) : Ledger.transferOf? id request = none :=
      answer.trans (ite_eq_right wrong)
    cases hasSource with
    | false => wp_auto; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp)]
    | true =>
    cases hasTarget with
    | false => wp_auto; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp)]
    | true =>
    cases hasAmount with
    | false => wp_auto; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp)]
    | true =>
    wp_auto
    wp_apply input.wp_IsName
    by_cases nameId : Wandler.IsName id
    case neg =>
      wp_if nameId; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp [nameId])]
    wp_if nameId
    wp_apply input.wp_IsName
    by_cases nameSource : Wandler.IsName source
    case neg =>
      wp_if nameSource; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp [nameSource])]
    wp_if nameSource
    wp_apply input.wp_IsName
    by_cases nameTarget : Wandler.IsName target
    case neg =>
      wp_if nameTarget; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp [nameTarget])]
    wp_if nameTarget
    by_cases same : source = target
    · wp_if same; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp [same])]
    wp_if same
    wp_if_destruct
    · iapply HΦ $$ %(zero_val transfer) %false; ipureintro
      rw [refuse fun h => by have := h.2.2.2.2.2.2.2; word]
    · iapply HΦ $$ %_ %true
      ipureintro
      have positive : 1 ≤ sint.Z amount := by word
      rw [answer, ite_eq_left ⟨rfl, rfl, rfl, nameId, nameSource, nameTarget, same, positive⟩]
      refine ⟨rfl, ?_⟩
      unfold goTransfer
      rw [show W64 (((sint.Z amount).toNat : Nat) : Int) = amount by word]

/-! ## Rows -/

theorem wp_transfer_row (x : Ledger.Transfer) (fits : x.amount < 2 ^ 64) :
    {{ (True : IProp GF) }}
      (App (Val (goTransfer x @!! transfer.ty @!! go!"row")) (Val #()))
    {{ RET #(x.row : GoString); True }} := by
  wp_start
  wp_auto
  wp_apply wp_FormatUint
  rw [show uint.nat (W64 (x.amount : Int)) = x.amount by word,
    show x.id ++ [32#8] ++ x.source ++ [32#8] ++ x.target ++ [32#8] ++ Bytes.ofNat x.amount = x.row
      from rfl]
  iapply HΦ
  itrivial

theorem wp_transferIn (x : Ledger.Transfer) (valid : x.Valid) (fits : x.amount < 2 ^ 64) :
    {{ (True : IProp GF) }} (App (Val (@! transferIn)) (Val #(x.row : GoString)))
    {{ RET #(goTransfer x); True }} := by
  wp_start
  obtain ⟨cutId, cutSource, cutTarget⟩ := valid.cut
  wp_auto
  wp_apply wp_Cut as %id %afterId %found %cut
  rw [show Wandler.cutByte (W8 32) x.row = _ from cutId] at cut
  cases found with
  | false => cases cut
  | true =>
  cases cut
  wp_apply wp_Cut as %source %afterSource %found %cut
  rw [show Wandler.cutByte (W8 32) _ = _ from cutSource] at cut
  cases found with
  | false => cases cut
  | true =>
  cases cut
  wp_apply wp_Cut as %target %digits %found %cut
  rw [show Wandler.cutByte (W8 32) _ = _ from cutTarget] at cut
  cases found with
  | false => cases cut
  | true =>
  cases cut
  wp_apply wp_ParseUint as %amount %ok %parsed
  have same := parsed_number parsed rfl fits
  rw [show amount = W64 (x.amount : Int) by word,
    show transfer.mk x.id x.source x.target (W64 (x.amount : Int)) = goTransfer x from rfl]
  iapply HΦ
  itrivial

theorem wp_accountRow (balance entries : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! accountRow)) (Val #balance)) (Val #entries))
    {{ RET #(Ledger.accountRow (uint.nat balance) (uint.nat entries) : GoString); True }} := by
  wp_start
  wp_auto
  wp_apply wp_FormatUint
  wp_apply wp_FormatUint
  rw [show Bytes.ofNat (uint.nat balance) ++ [32#8] ++ Bytes.ofNat (uint.nat entries) =
    Ledger.accountRow (uint.nat balance) (uint.nat entries) from rfl]
  iapply HΦ
  itrivial

/-- `accountIn` reads what `accountRow` has written. -/
theorem wp_accountIn (row : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! accountIn)) (Val #row))
    {{ (has count : w64), RET (PairV #has #count);
        ⌜∀ balance entries : Nat, row = Ledger.accountRow balance entries → balance < 2 ^ 64 →
          entries < 2 ^ 64 → uint.nat has = balance ∧ uint.nat count = entries⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_Cut as %first %second %found %cut
  wp_apply wp_ParseUint as %has %ok %parsed
  wp_apply wp_ParseUint as %count %ok' %parsed'
  iapply HΦ $$ %has %count
  ipureintro
  rintro balance entries rfl small small'
  rw [show Wandler.cutByte (W8 32) _ = _ from Ledger.cut_accountRow balance entries] at cut
  cases found with
  | false => cases cut
  | true => cases cut; exact ⟨parsed_number parsed rfl small, parsed_number parsed' rfl small'⟩

theorem wp_entryKey (number : w64) (few : uint.nat number ≤ Ledger.maxEntries + 1) :
    {{ (True : IProp GF) }} (App (Val (@! entryKey)) (Val #number))
    {{ RET #(Ledger.entryKey (uint.nat number) : GoString); True }} := by
  wp_start
  wp_auto
  wp_apply wp_FormatUint
  rw [show uint.nat (W64 10000000000000000 + number) = 10 ^ 16 + uint.nat number by
    unfold Ledger.maxEntries at few; word,
    show Bytes.ofNat (10 ^ 16 + uint.nat number) = Ledger.entryKey (uint.nat number) from rfl]
  iapply HΦ
  itrivial

/-! ## JSON -/

/-- `value()` is the transfer in JSON. -/
theorem wp_transfer_value (x : Ledger.Transfer) (fits : x.amount < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (Val (goTransfer x @!! transfer.ty @!! go!"value")) (Val #()))
    {{ (v : Value), RET #v; isValue v x.toJson }} := by
  wp_start
  wp_auto
  wp_apply json.wp_String as %id #Hid
  wp_apply json.wp_String as %source #Hsource
  wp_apply json.wp_String as %target #Htarget
  wp_apply json.wp_Int as %amount #Hamount
  rw [show sint.Z (W64 (x.amount : Int)) = (x.amount : Int) by word]
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply json.wp_Object _ _ _ [(go!"id", .string x.id), (go!"from", .string x.source),
    (go!"to", .string x.target), (go!"amount", .int x.amount)] $$ [$Hsl] as %v #Hv
  · rw [show ∀ a b c d z : json.Member, (([a, z, z, z].set (sint.nat (W64 (0 + 1))) b).set
      (sint.nat (W64 (0 + 1 + 1))) c).set (sint.nat (W64 (0 + 1 + 1 + 1))) d = [a, b, c, d] from
        fun _ _ _ _ _ => rfl]
    iapply json.areMembers_cons
    iframe Hid
    iapply json.areMembers_cons
    iframe Hsource
    iapply json.areMembers_cons
    iframe Htarget
    iapply json.areMembers_cons
    iframe Hamount
    iapply json.areMembers_nil
  iapply HΦ
  rw [show x.toJson = .object [(go!"id", .string x.id), (go!"from", .string x.source),
    (go!"to", .string x.target), (go!"amount", .int x.amount)] from rfl]
  iexact Hv

/-- `sumOf` adds the balances `has` that the rows say, in the arithmetic of 64-bit numbers. -/
theorem wp_sumOf (slice : GoSlice) (rows : List KvRow) :
    {{ (slice ↦* rows.map KvRow.toGo : IProp GF) }} (App (Val (@! sumOf)) (Val #slice))
    {{ (sum : w64), RET #sum; slice ↦* rows.map KvRow.toGo ∗
        ⌜∀ has : KvRow → Nat, (∀ row ∈ rows, ∃ count : Nat,
            row.2 = Ledger.accountRow (has row) count ∧ has row < 2 ^ 64 ∧ count < 2 ^ 64) →
          sum = W64 (rows.map fun row => (has row : Int)).sum⌝ }} := by
  wp_start as Hrows
  wp_auto
  ihave %rowsLen := ownSlice_len $$ Hrows
  simp only [List.length_map] at rowsLen
  ihave HI : (∃ (done : Nat) (sum : w64),
      "i" ∷ i_ptr ↦ W64 (done : Int) ∗ "sum" ∷ sum_ptr ↦ sum ∗
      "Hrows" ∷ slice ↦* rows.map KvRow.toGo ∗
      "%Hdone" ∷ ⌜done ≤ rows.length⌝ ∗
      "%Hsum" ∷ ⌜∀ has : KvRow → Nat, (∀ row ∈ rows, ∃ count : Nat,
            row.2 = Ledger.accountRow (has row) count ∧ has row < 2 ^ 64 ∧ count < 2 ^ 64) →
          sum = W64 ((rows.take done).map fun row => (has row : Int)).sum⌝ : IProp GF)
    $$ [i sum Hrows]
  · iexists 0, _
    iframe
    ipureintro; exact ⟨Nat.zero_le _, fun _ _ => rfl⟩
  wp_for HI
  by_cases more : done < rows.length
  rotate_left
  · obtain rfl : done = rows.length := by omega
    rw [decide_false_of (by word), ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    iapply HΦ $$ %sum
    iframe
    ipureintro; rwa [List.take_length] at Hsum
  rw [loop_on (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply kv.wp_rows_value slice _ _ _ rows[done] (by word) $$ [$Hrows] as Hrows
  · ipureintro
    rw [show (sint.Z (W64 (done : Int))).toNat = done by word]; exact List.getElem?_eq_getElem more
  wp_apply wp_accountIn as %has' %count' %isRow
  wp_for_post
  iframe
  iexists done + 1, _
  rw [show W64 ((done + 1 : Nat) : Int) = W64 (done : Int) + W64 1 by word]
  iframe
  ipureintro
  refine ⟨more, fun has are => ?_⟩
  obtain ⟨count, same, small, small'⟩ := are _ (List.getElem_mem more)
  have same := (isRow _ _ same small small').1
  rw [← List.take_append_getElem more, List.map_append, List.sum_append, Hsum has are]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  word

end proof

end github_com.iasakura.wandler.examples.ledger

end Perennial
