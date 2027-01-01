/-
The functions of examples/ledger/ledger.go that need no database: how it reads requests and rows, and
writes rows and JSON. Each theorem `wp_f` says what the Go function `f` returns, in the words of the model
(`Wandler/Examples/Ledger.lean`) and of its database (`Wandler/Examples/LedgerStores.lean`). The handlers
are in `Wandler/Examples/LedgerProof.lean`.
-/
module

public import Wandler.Examples.LedgerStores
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Http
public import Wandler.Proof.Json.Lists
public import Wandler.Proof.Kv
public import Wandler.Proof.Number
public import Wandler.Proof.Request
public import Wandler.Proof.Retry
public import Wandler.Proof.Url
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.ledger

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.examples.ledger

open json (isValue areElements areMembers Value)

/-- The Go value of a transfer. -/
def goTransfer [GooseExts] [GoGlobalContext] (x : Ledger.Transfer) : transfer := ⟨x.id, x.source, x.target, W64 (x.amount : Int)⟩

/-- `transferOf?`, as `readTransfer` computes it. -/
theorem transferOf_eq {id : Ledger.TransferId} {request : Wandler.Request} {json : Json}
    (isJson : request.json = some json) {source target : Bytes} {amount : Int}
    {hasSource hasTarget hasAmount : Bool}
    (isSource : (json.get (ascii "from")).string? = if hasSource then some source else none)
    (isTarget : (json.get (ascii "to")).string? = if hasTarget then some target else none)
    (isAmount : (json.get (ascii "amount")).int64? = if hasAmount then some amount else none) :
    Ledger.transferOf? id request =
      if hasSource = true ∧ hasTarget = true ∧ hasAmount = true ∧ Ledger.IsName id ∧
        Ledger.IsName source ∧ Ledger.IsName target ∧ source ≠ target ∧ 1 ≤ amount then
        some ⟨id, source, target, amount.toNat⟩ else none := by
  unfold Ledger.transferOf?
  simp only [isJson, isSource, isTarget, isAmount, Option.bind_eq_bind, Option.bind_some]
  cases hasSource <;> cases hasTarget <;> cases hasAmount <;> simp

/-- `ParseUint` reads the number that is there. -/
theorem parsed_number {digits : GoString} {number : w64} {ok : Bool}
    (parsed : if ok then digits ≠ [] ∧ digits.all Byte.isDigit = true ∧
        uint.nat number = decimalOf digits ∧ uint.nat number ≤ uint.nat (W64 18446744073709551615)
      else digits = [] ∨ digits.all Byte.isDigit = false ∨
        uint.nat (W64 18446744073709551615) < decimalOf digits)
    {n : Nat} (isNumber : digits = Bytes.ofNat n) (fits : n < 2 ^ 64) : uint.nat number = n := by
  subst isNumber
  rw [decimalOf_ofNat, ofNat_all_digits] at parsed
  cases ok with
  | true => exact parsed.2.2.1
  | false =>
    have limit : uint.nat (W64 18446744073709551615) = 2 ^ 64 - 1 := by decide
    rcases parsed with none | notDigits | over
    · exact absurd none (Bytes.ofNat_ne_nil n)
    · cases notDigits
    · rw [limit] at over; omega

/-- `numberOf`, as the Go function of the same name computes it. -/
theorem numberOf_parsed {digits : GoString} {number max : w64} {ok : Bool}
    (parsed : if ok then digits ≠ [] ∧ digits.all Byte.isDigit = true ∧
        uint.nat number = decimalOf digits ∧ uint.nat number ≤ uint.nat max
      else digits = [] ∨ digits.all Byte.isDigit = false ∨ uint.nat max < decimalOf digits) :
    (Bytes.toNat? digits).filter (· ≤ uint.nat max) =
      if ok then some (uint.nat number) else none := by
  unfold Bytes.toNat?
  cases ok with
  | true =>
    obtain ⟨nonempty, isNumber, same, small⟩ := parsed
    rw [ite_eq_left ⟨nonempty, isNumber⟩, same]
    rw [same] at small
    exact Option.filter_some_pos (decide_eq_true small)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases parsed with none | notDigits | over
    · rw [ite_eq_right fun h => h.1 none]; rfl
    · rw [ite_eq_right fun h => by rw [notDigits] at h; exact Bool.false_ne_true h.2]; rfl
    · split
      · exact Option.filter_some_neg (Bool.not_eq_true _ ▸ decide_false_of (Nat.not_le.2 over))
      · rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.ledger.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger :=
  build_get_is_pkg_init_wf

/-! ## Names -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
/-- The bytes of a name, as the comparisons in `isNameByte`. -/
theorem isNameByte_iff (b : w8) : (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") ↔
    (uint.Z (W8 65) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 90)) ∨
      (uint.Z (W8 97) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 122)) ∨
      (uint.Z (W8 48) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 57)) ∨ b = W8 45 ∨ b = W8 95 := by
  rw [show b ∈ ascii "-_" ↔ b = W8 45 ∨ b = W8 95 by simp [ascii]]
  simp only [Byte.isAlpha, Byte.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> rcases h with h | h | h <;> word

theorem wp_isNameByte (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isNameByte)) (Val #b))
    {{ RET #(decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_")); True }} := by
  wp_start
  generalize h : decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") = r
  wp_auto
  repeat' wp_if_destruct
  all_goals cases r
  all_goals
    first
    | iapply HΦ; itrivial
    | have isByte := (isNameByte_iff _).1 (of_decide_eq_true h)
      grind
    | have notByte := mt (isNameByte_iff _).2 (of_decide_eq_false h)
      grind

theorem wp_isName (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isName)) (Val #name))
    {{ RET #(decide (Ledger.IsName name)); True }} := by
  wp_start
  generalize Hr : decide (Ledger.IsName name) = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜name = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜∀ byte ∈ pre, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"⌝ :
      IProp GF) $$ [i]
  · iexists [], name
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    simp only [List.append_nil] at Hr Hl ⊢
    wp_auto
    by_cases isEmpty : pre = []
    · obtain rfl : false = r := by
        rw [← Hr, isEmpty]; rfl
      rw [decide_true_of isEmpty]
      wp_auto
      iapply HΦ; itrivial
    · have isSome : 1 ≤ pre.length := List.length_pos_iff.2 isEmpty
      rw [decide_false_of isEmpty]
      wp_auto
      wp_apply wp_string_len as %_
      obtain rfl : decide (uint.Z (W64 (pre.length : Int)) ≤ uint.Z (W64 64)) = r := by
        rw [← Hr]
        exact decide_eq_decide.2 ⟨fun h => ⟨isSome, by word, Hpre⟩, fun h => by have := h.2.1; word⟩
      iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isNameByte
    by_cases Hb : Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_"
    · rw [decide_true_of Hb]
      wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      refine ⟨by simp, fun byte mem => ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact Hpre byte mem
      · rw [List.mem_singleton.1 mem]; exact Hb
    · obtain rfl : false = r := by
        rw [← Hr]; exact (decide_false_of fun isName => Hb (isName.2.2 b (by simp))).symm
      rw [decide_false_of Hb]
      wp_auto
      wp_for_post
      iapply HΦ; itrivial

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
        Ledger.IsName id ∧ Ledger.IsName source ∧ Ledger.IsName target ∧ source ≠ target ∧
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
    wp_apply wp_isName
    by_cases nameId : Ledger.IsName id
    case neg =>
      rw [decide_false_of nameId]
      wp_auto; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp [nameId])]
    rw [decide_true_of nameId]
    wp_auto
    wp_apply wp_isName
    by_cases nameSource : Ledger.IsName source
    case neg =>
      rw [decide_false_of nameSource]
      wp_auto; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp [nameSource])]
    rw [decide_true_of nameSource]
    wp_auto
    wp_apply wp_isName
    by_cases nameTarget : Ledger.IsName target
    case neg =>
      rw [decide_false_of nameTarget]
      wp_auto; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp [nameTarget])]
    rw [decide_true_of nameTarget]
    wp_auto
    by_cases same : source = target
    · rw [decide_true_of same]
      wp_auto; iapply HΦ $$ %(zero_val transfer) %false; ipureintro; rw [refuse (by simp [same])]
    rw [decide_false_of same]
    wp_auto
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

/-- `numberOf` reads a parameter as the model does. -/
theorem wp_numberOf (params : GoSlice) (values : List Wandler.Param) (name : GoString)
    (otherwise max : w64) (dq : DFrac) :
    {{ (params ↦*{dq} values.map Wandler.Param.toGo : IProp GF) }}
      (App (App (App (App (Val (@! numberOf)) (Val #params)) (Val #name)) (Val #otherwise)) (Val #max))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok); params ↦*{dq} values.map Wandler.Param.toGo ∗
        ⌜Ledger.numberOf values name (uint.nat otherwise) (uint.nat max) =
          if ok then some (uint.nat n) else none⌝ }} := by
  wp_start as Hparams
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hparams] as ⟨Hparams, %few⟩
  have fewer : (Param.values values name).length ≤ values.length := by
    unfold Param.values; rw [List.length_map]; exact List.length_filter_le _ _
  unfold Ledger.numberOf
  cases sent : Param.values values name with
  | nil =>
    rw [decide_true_of (by rfl)]
    wp_auto
    iapply HΦ $$ %_ %true
    iframe
    ipureintro; rfl
  | cons digits others =>
    rw [sent] at fewer
    simp only [List.length_cons] at fewer ⊢
    rw [decide_false_of (by word)]
    wp_auto
    cases others with
    | nil =>
      rw [decide_false_of (by decide)]
      wp_auto
      wp_apply wp_ParseUint as %n %ok %parsed
      iapply HΦ $$ %n %ok
      iframe
      ipureintro; exact numberOf_parsed parsed
    | cons other others =>
      simp only [List.length_cons] at fewer ⊢
      rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ $$ %_ %false
      iframe
      ipureintro; rfl

/-- `pageOf` reads the query of the request as the model does. -/
theorem wp_pageOf (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }} (App (Val (@! pageOf)) (Val #r))
    {{ (after limit : w64) (ok : Bool), RET (PairV (PairV #after #limit) #ok);
        ⌜Ledger.pageOf request =
          if ok then some ⟨uint.nat after, uint.nat limit⟩ else none⌝ ∗
        ⌜ok = true → uint.nat after ≤ Ledger.maxEntries⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply wp_Request_Query $$ [$Hr] as %sl %isQuery ⟨Hr, Hquery⟩
  unfold Ledger.pageOf
  cases isQuery with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hquery with %noQuery
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rw [noQuery]; exact ⟨rfl, nofun⟩
  | true =>
  simp only [↓reduceIte]
  icases Hquery with ⟨%params, %isQuery, Hparams⟩
  rw [isQuery]
  simp only [Option.bind_eq_bind, Option.bind_some]
  wp_auto
  wp_apply wp_numberOf $$ [$Hparams] as %after %hasAfter ⟨Hparams, %isAfter⟩
  wp_apply wp_numberOf $$ [$Hparams] as %limit %hasLimit ⟨Hparams, %isLimit⟩
  rw [show uint.nat (W64 0) = 0 by decide, show uint.nat (W64 10000000000000000) = 10 ^ 16 by decide]
    at isAfter
  rw [show uint.nat (W64 100) = 100 by decide, show uint.nat (W64 1000) = 1000 by decide] at isLimit
  rw [show ascii "after" = go!"after" from rfl, show ascii "limit" = go!"limit" from rfl, isAfter,
    isLimit]
  have small (has : hasAfter = true) : uint.nat after ≤ Ledger.maxEntries := by
    subst has
    unfold Ledger.numberOf at isAfter
    split at isAfter
    · have := Option.some.inj isAfter; omega
    · have := (Option.filter_eq_some_iff.1 isAfter).2; simpa using this
    · cases isAfter
  cases hasAfter with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact ⟨rfl, nofun⟩
  | true =>
  cases hasLimit with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact ⟨rfl, nofun⟩
  | true =>
  wp_auto
  by_cases isZero : limit = W64 0
  · rw [decide_true_of isZero, Bool.not_true]
    iapply HΦ $$ %_ %_ %false
    ipureintro; subst isZero; exact ⟨rfl, nofun⟩
  · rw [decide_false_of isZero, Bool.not_false]
    iapply HΦ $$ %_ %_ %true
    ipureintro
    refine ⟨?_, fun _ => small rfl⟩
    have positive : 1 ≤ uint.nat limit := Nat.one_le_iff_ne_zero.2 fun zero => isZero (by word)
    simp [positive]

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

end proof

end github_com.iasakura.wandler.examples.ledger

end Perennial
