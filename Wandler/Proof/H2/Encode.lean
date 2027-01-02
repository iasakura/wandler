/-
The Go functions that write a frame and a field block write the octets of the Lean ones
(`Wandler/Http/H2/Frame.lean`, `Wandler/Http/H2/Block.lean`).
-/
module

public import Wandler.Http.H2.Block
public import Wandler.Proof.H2.Parse

@[expose] public section

noncomputable section

namespace Wandler.H2

/-- The frames that the Go function `Encode` writes, which are those that a server sends: no padding,
no priority, and no frame that only a client sends, or that is not in the RFC. -/
def Frame.Plain : Frame → Prop
  | .data _ _ _ padding => padding = none
  | .headers _ _ _ prio _ padding => prio = none ∧ padding = none
  | .priority .. | .pushPromise .. | .unknown .. => False
  | _ => True

end Wandler.H2

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.h2.Assumptions]

namespace github_com.iasakura.wandler.h2

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-! ## Numbers -/

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem toUint_four (n : w64) : H2.toUint 4 (uint.nat n) =
    [W8 (uint.Z (n >>> W64 24)), W8 (uint.Z (n >>> W64 16)), W8 (uint.Z (n >>> W64 8)),
      W8 (uint.Z n)] := by
  simp only [H2.toUint]
  congr 1
  · word
  congr 1
  · word
  congr 1
  · word
  congr 1
  word

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- The value of `[]byte{a, b, c, d}`. -/
theorem literal_four (a b c d z : w8) :
    (([a, z, z, z].set (sint.nat (W64 (0 + 1))) b).set (sint.nat (W64 (0 + 1 + 1))) c).set
      (sint.nat (W64 (0 + 1 + 1 + 1))) d = [a, b, c, d] := rfl

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- The value of `[]byte{a, b, c, d, e}`. -/
theorem literal_five (a b c d e z : w8) :
    ((([a, z, z, z, z].set (sint.nat (W64 (0 + 1))) b).set (sint.nat (W64 (0 + 1 + 1))) c).set
      (sint.nat (W64 (0 + 1 + 1 + 1))) d).set (sint.nat (W64 (0 + 1 + 1 + 1 + 1))) e =
      [a, b, c, d, e] := rfl

theorem wp_octets4 (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! octets4)) (Val #n))
    {{ RET #(H2.toUint 4 (uint.nat n)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hs, -⟩
  wp_apply wp_bytes_to_string $$ Hs as -
  rw [literal_four, ← toUint_four]
  iapply HΦ
  itrivial

/-! ## SETTINGS -/

/-- 6.5.1: a parameter, from its Go value. -/
def settingOctets (setting : Setting) : GoString :=
  [W8 (uint.Z (setting.ID' >>> W64 8)), W8 (uint.Z setting.ID')] ++
    H2.toUint 4 (uint.nat setting.Value')

theorem wp_encodeSettings (sl : GoSlice) (list : List Setting) (dq : DFrac) :
    {{ (sl ↦*{dq} list : IProp GF) }}
      (App (Val (@! encodeSettings)) (Val #sl))
    {{ RET #(list.flatMap settingOctets); sl ↦*{dq} list }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : list.length = sint.nat sl.len ∧ list.length < 2 ^ 63 := by
    constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Setting) (f : Setting) (sl' : GoSlice),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "setting" ∷ setting_ptr ↦ f ∗
      "payload" ∷ payload_ptr ↦ sl' ∗ "Hp" ∷ sl' ↦* before.flatMap settingOctets ∗
      "Hcap" ∷ ownSliceCap w8 sl' (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜list = before ++ after⌝ : IProp GF) $$ [i setting payload]
  · iexists [], list, _, _
    rw [List.flatMap_nil]
    iframe
    isplitl
    · iapply ownSlice_nil
    isplitl
    · iapply ownSliceCap_nil
    ipureintro; rfl
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    subst Hsplit
    rw [loop_off (by word)]
    wp_auto
    wp_apply wp_bytes_to_string $$ Hp as -
    iapply HΦ $$ Hs
  | cons setting after =>
    have Hlt : before.length + after.length + 1 = list.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index sl _ _ _ setting (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl₂ ⟨Hs₂, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hp $Hcap $Hs₂] as %sl₃ ⟨Hp, Hcap, -⟩
    wp_apply wp_octets4
    wp_apply wp_string_to_bytes as %sl₄ ⟨Hs₄, -⟩
    wp_apply wp_slice_append $$ [$Hp $Hcap $Hs₄] as %sl₅ ⟨Hp, Hcap, -⟩
    wp_for_post
    iframe
    iexists before ++ [setting], after, setting, sl₅
    rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [setting]).length : Int) by
      simp only [List.length_append, List.length_singleton]; word,
      show (before ++ [setting]).flatMap settingOctets = before.flatMap settingOctets ++
          [W8 (uint.Z (setting.ID' >>> W64 8)), W8 (uint.Z setting.ID')] ++
          H2.toUint 4 (uint.nat setting.Value') by
        simp [settingOctets]]
    iframe
    ipureintro; simp [Hsplit]

/-! ## Frames -/

/-- The payload that `Encode` writes for a Go value with the parameters `list`. -/
def payloadOf (v : Frame) (list : List Setting) : GoString :=
  if v.Type' = W64 0x08 then H2.toUint 4 (uint.nat v.Increment')
  else if v.Type' = W64 0x07 then
    H2.toUint 4 (uint.nat v.Last') ++ H2.toUint 4 (uint.nat v.Code') ++ v.Data'
  else if v.Type' = W64 0x04 then list.flatMap settingOctets
  else if v.Type' = W64 0x03 then H2.toUint 4 (uint.nat v.Code')
  else v.Data'

/-- The flags that `Encode` writes. -/
def flagsOf (v : Frame) : w8 :=
  (if v.EndStream' || v.Ack' then W8 1 else W8 0) ||| (if v.EndHeaders' then W8 4 else W8 0)

/-- The octets that `Encode` writes. -/
def octetsOf (v : Frame) (list : List Setting) : GoString :=
  [W8 (uint.Z (W64 ((payloadOf v list).length : Int) >>> W64 16)),
    W8 (uint.Z (W64 ((payloadOf v list).length : Int) >>> W64 8)),
    W8 (uint.Z (W64 ((payloadOf v list).length : Int))), W8 (uint.Z v.Type'), flagsOf v] ++
    H2.toUint 4 (uint.nat v.Stream') ++ payloadOf v list

theorem wp_Encode_octets (v : Frame) (sl : GoSlice) (list : List Setting) (dq : DFrac)
    (isSettings : v.Settings' = sl) :
    {{ (sl ↦*{dq} list : IProp GF) }}
      (App (Val (@! Encode)) (Val #v))
    {{ RET #(octetsOf v list);
        sl ↦*{dq} list ∗ ⌜(payloadOf v list).length < 2 ^ 63⌝ }} := by
  subst isSettings
  wp_start as Hs
  unfold ResetFrame SettingsFrame GoawayFrame WindowUpdateFrame flagEndStream flagEndHeaders
  wp_auto
  irename payload => Hpayload
  wp_join iprop(∃ (payload : GoString), "Hpayload" ∷ payload_ptr ↦ payload ∗ "f" ∷ f_ptr ↦ v ∗
      "Hs" ∷ v.Settings' ↦*{dq} list ∗
      "%now" ∷ ⌜payload = if v.Type' = W64 3 then H2.toUint 4 (uint.nat v.Code') else v.Data'⌝)
      with [Hpayload f Hs] as ⟨%payload₁, Hpayload, f, Hs, %first⟩
  · have type : v.Type' = W64 3 := by assumption
    wp_apply wp_octets4
    isplitr
    · ipureintro; rfl
    iexists _
    iframe
    ipureintro
    rw [ite_eq_left type]
  · have type : ¬ v.Type' = W64 3 := by assumption
    iexists _
    iframe
    ipureintro
    rw [ite_eq_right type]
  wp_join iprop(∃ (payload : GoString), "Hpayload" ∷ payload_ptr ↦ payload ∗ "f" ∷ f_ptr ↦ v ∗
      "Hs" ∷ v.Settings' ↦*{dq} list ∗
      "%now" ∷ ⌜payload = if v.Type' = W64 4 then list.flatMap settingOctets else payload₁⌝)
      with [Hpayload f Hs] as ⟨%payload₂, Hpayload, f, Hs, %second⟩
  · have type : v.Type' = W64 4 := by assumption
    wp_apply wp_encodeSettings $$ Hs as Hs
    isplitr
    · ipureintro; rfl
    iexists _
    iframe
    ipureintro
    rw [ite_eq_left type]
  · have type : ¬ v.Type' = W64 4 := by assumption
    iexists _
    iframe
    ipureintro
    rw [ite_eq_right type]
  wp_join iprop(∃ (payload : GoString), "Hpayload" ∷ payload_ptr ↦ payload ∗ "f" ∷ f_ptr ↦ v ∗
      "Hs" ∷ v.Settings' ↦*{dq} list ∗
      "%now" ∷ ⌜payload = if v.Type' = W64 7 then H2.toUint 4 (uint.nat v.Last') ++ H2.toUint 4 (uint.nat v.Code') ++ v.Data' else payload₂⌝)
      with [Hpayload f Hs] as ⟨%payload₃, Hpayload, f, Hs, %third⟩
  · have type : v.Type' = W64 7 := by assumption
    wp_apply wp_octets4
    wp_apply wp_octets4
    isplitr
    · ipureintro; rfl
    iexists _
    iframe
    ipureintro
    rw [ite_eq_left type]
  · have type : ¬ v.Type' = W64 7 := by assumption
    iexists _
    iframe
    ipureintro
    rw [ite_eq_right type]
  wp_join iprop(∃ (payload : GoString), "Hpayload" ∷ payload_ptr ↦ payload ∗ "f" ∷ f_ptr ↦ v ∗
      "Hs" ∷ v.Settings' ↦*{dq} list ∗
      "%now" ∷ ⌜payload = if v.Type' = W64 8 then H2.toUint 4 (uint.nat v.Increment') else payload₃⌝)
      with [Hpayload f Hs] as ⟨%payload₄, Hpayload, f, Hs, %fourth⟩
  · have type : v.Type' = W64 8 := by assumption
    wp_apply wp_octets4
    isplitr
    · ipureintro; rfl
    iexists _
    iframe
    ipureintro
    rw [ite_eq_left type]
  · have type : ¬ v.Type' = W64 8 := by assumption
    iexists _
    iframe
    ipureintro
    rw [ite_eq_right type]
  have whole : payload₄ = payloadOf v list := by
    rw [fourth, third, second, first]; rfl
  subst whole
  clear first second third fourth
  irename flags => Hflags
  wp_join (v := #(v.EndStream' || v.Ack')) at (if: _ then #true else _) with [f] as f
  · cases v.EndStream' with
    | true =>
      wp_auto
      iframe
      ipureintro; rfl
    | false =>
      wp_auto
      iframe
      ipureintro; rfl
  generalize hfirst : (v.EndStream' || v.Ack') = first
  wp_join iprop("Hflags" ∷ flags_ptr ↦ (if first then W8 1 else W8 0)) at (if: _ then _ else _)
      with [Hflags] as Hflags
  · cases first with
    | true =>
      wp_auto
      wp_join_done
    | false =>
      wp_auto
      wp_join_done
  generalize hsecond : v.EndHeaders' = second
  wp_join iprop("Hflags" ∷ flags_ptr ↦ flagsOf v) at (if: _ then _ else _)
      with [Hflags] as Hflags
  · unfold flagsOf
    rw [hfirst, hsecond]
    cases second with
    | true =>
      wp_auto
      wp_join_done
    | false =>
      wp_auto
      wp_join_done
      rw [ite_eq_right (by decide : ¬ false = true), show ∀ flags : w8, flags ||| W8 0 = flags from
        fun _ => BitVec.or_zero]
      iframe
  wp_apply wp_string_len as %Hl
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hheader, -⟩
  wp_auto
  rw [literal_five]
  wp_apply wp_bytes_to_string $$ Hheader as -
  wp_apply wp_octets4
  rw [show _ ++ H2.toUint 4 (uint.nat v.Stream') ++ payloadOf v list = octetsOf v list from rfl]
  iapply HΦ
  iframe Hs
  ipureintro; exact Hl

/-! What `Encode` writes for the Go value of a frame is what the frame is. -/

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem toUint_three {n : Nat} (small : n < 2 ^ 63) : H2.toUint 3 n =
    [W8 (uint.Z (W64 (n : Int) >>> W64 16)), W8 (uint.Z (W64 (n : Int) >>> W64 8)),
      W8 (uint.Z (W64 (n : Int)))] := by
  simp only [H2.toUint]
  congr 1
  · word
  congr 1
  · word
  congr 1
  word

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem settings_octets {list : List (Nat × Nat)}
    (fits : ∀ setting ∈ list, setting.1 < 2 ^ 16 ∧ setting.2 < 2 ^ 32) :
    (list.map H2.settingToGo).flatMap settingOctets =
      list.flatMap fun (identifier, value) => H2.toUint 2 identifier ++ H2.toUint 4 value := by
  induction list with
  | nil => rfl
  | cons setting list ih =>
    obtain ⟨identifier, value⟩ := setting
    obtain ⟨small₁, small₂⟩ := fits _ (.head _)
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih fun _ h => fits _ (.tail _ h)]
    congr 1
    have same : [W8 (uint.Z (W64 (identifier : Int) >>> W64 8)), W8 (uint.Z (W64 (identifier : Int)))] =
        H2.toUint 2 identifier := by
      simp only [H2.toUint]
      dsimp only at small₁
      congr 1
      · word
      congr 1
      word
    dsimp only [settingOctets, H2.settingToGo]
    rw [same, word_nat (by omega)]

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem octetsOf_eq {v : Frame} {list : List Setting} {type stream : Nat} {flags : List (Byte × Bool)}
    {payload : Bytes} (isType : v.Type' = W64 (type : Int))
    (isStream : uint.nat v.Stream' = stream) (isFlags : flagsOf v = H2.flagsOctet flags)
    (isPayload : payloadOf v list = payload) (short : (payloadOf v list).length < 2 ^ 63) :
    octetsOf v list = H2.writeFrame type flags stream payload := by
  subst isPayload isStream
  unfold octetsOf H2.writeFrame
  rw [isType, isFlags, toUint_three short,
    show W8 (uint.Z (W64 (type : Int))) = BitVec.ofNat 8 type by clear short; word]
  simp

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem flagsOf_eq {v : Frame} {flags : List (Byte × Bool)} (first second : Bool)
    (isFirst : (v.EndStream' || v.Ack') = first) (isSecond : v.EndHeaders' = second)
    (same : H2.flagsOctet [(W8 1, first), (W8 4, second)] = H2.flagsOctet flags) :
    flagsOf v = H2.flagsOctet flags := by
  unfold flagsOf
  rw [← same, isFirst, isSecond]
  cases first <;> cases second <;> decide

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem octetsOf_toGo (settings : GoSlice) {frame : H2.Frame} (plain : frame.Plain)
    (sendable : frame.Sendable) (short : (payloadOf (frame.toGo settings)
      (frame.parameters.map H2.settingToGo)).length < 2 ^ 63) :
    octetsOf (frame.toGo settings) (frame.parameters.map H2.settingToGo) = frame.encode := by
  cases frame with
  | data id endStream content padding =>
    cases plain
    obtain ⟨-, small, -⟩ := sendable
    exact octetsOf_eq rfl (word_nat (by omega))
      (flagsOf_eq endStream false (Bool.or_false _) rfl (by cases endStream <;> decide)) rfl short
  | headers id endStream endHeaders prio fragment padding =>
    obtain ⟨rfl, rfl⟩ := plain
    obtain ⟨-, small, -⟩ := sendable
    exact octetsOf_eq rfl (word_nat (by omega))
      (flagsOf_eq endStream endHeaders (Bool.or_false _) rfl
        (by cases endStream <;> cases endHeaders <;> decide)) rfl short
  | rstStream id code =>
    obtain ⟨-, small, smallCode⟩ := sendable
    exact octetsOf_eq rfl (word_nat (by omega)) (flagsOf_eq false false rfl rfl (by decide))
      (congrArg (H2.toUint 4) (word_nat (by omega))) short
  | settings list =>
    exact octetsOf_eq rfl rfl (flagsOf_eq false false rfl rfl (by decide))
      (settings_octets sendable) short
  | settingsAck =>
    exact octetsOf_eq rfl rfl (flagsOf_eq true false rfl rfl (by decide)) rfl short
  | ping ack octets =>
    exact octetsOf_eq rfl rfl
      (flagsOf_eq ack false rfl rfl (by cases ack <;> decide)) rfl short
  | goaway last code debug =>
    obtain ⟨smallLast, smallCode⟩ := sendable
    refine octetsOf_eq rfl rfl (flagsOf_eq false false rfl rfl (by decide)) ?_ short
    show H2.toUint 4 (uint.nat (W64 (last : Int))) ++ H2.toUint 4 (uint.nat (W64 (code : Int))) ++
      debug = _
    rw [word_nat (by omega), word_nat (by omega)]
  | windowUpdate id increment =>
    obtain ⟨small, -, smallIncrement⟩ := sendable
    exact octetsOf_eq rfl (word_nat (by omega)) (flagsOf_eq false false rfl rfl (by decide))
      (congrArg (H2.toUint 4) (word_nat (by omega))) short
  | continuation id endHeaders fragment =>
    obtain ⟨-, small⟩ := sendable
    exact octetsOf_eq rfl (word_nat (by omega)) 
      (flagsOf_eq false endHeaders rfl rfl (by cases endHeaders <;> decide)) rfl short
  | priority | pushPromise | unknown => exact plain.elim

/-- `Encode` is `Frame.encode`. -/
theorem wp_Encode (v : Frame) (frame : H2.Frame) (dq : DFrac) (plain : frame.Plain)
    (sendable : frame.Sendable) :
    {{ (ownFrame dq v frame : IProp GF) }}
      (App (Val (@! Encode)) (Val #v))
    {{ RET #frame.encode; ownFrame dq v frame }} := by
  unfold ownFrame
  iintro %Φ ⟨%settings, %hv, Hs⟩ HΦ
  subst hv
  by_cases isSettings : ∃ list, frame = .settings list
  · obtain ⟨list, rfl⟩ := isSettings
    have same := octetsOf_toGo settings plain sendable
    rw [show (H2.Frame.settings list).parameters = list from rfl] at same ⊢
    wp_apply wp_Encode_octets _ settings (list.map H2.settingToGo) dq rfl $$ Hs as ⟨Hs, %short⟩
    rw [same short]
    iapply HΦ
    iexists settings
    iframe
    ipureintro; rfl
  · have none : frame.parameters = [] := by
      cases frame <;> first | rfl | exact absurd ⟨_, rfl⟩ isSettings
    have nil : (frame.toGo settings).Settings' = slice.nil := by
      cases frame <;> first | rfl | exact absurd ⟨_, rfl⟩ isSettings
    have same := octetsOf_toGo settings plain sendable
    rw [none, List.map_nil] at same
    wp_apply wp_Encode_octets (frame.toGo settings) slice.nil [] dq nil as ⟨-, %short⟩
    · iapply ownSlice_nil
    rw [same short]
    iapply HΦ
    iexists settings
    iframe
    ipureintro; rfl

/-- `Encode` for a frame without parameters, which owns nothing. -/
theorem wp_Encode_plain {v : Frame} (frame : H2.Frame) (plain : frame.Plain)
    (sendable : frame.Sendable) (none : frame.parameters = []) (isFrame : v = frame.toGo slice.nil) :
    {{ (True : IProp GF) }} (App (Val (@! Encode)) (Val #v))
    {{ RET #frame.encode; (True : IProp GF) }} := by
  iintro %Φ - HΦ
  wp_apply wp_Encode v frame (DFrac.own 1) plain sendable as -
  · unfold ownFrame
    rw [none, List.map_nil]
    iexists slice.nil
    isplitl
    · ipureintro; exact isFrame
    · iapply ownSlice_nil
  iapply HΦ
  itrivial

/-- `DataHeader` is what a DATA frame has before its payload `content`. -/
theorem wp_DataHeader (id : Nat) (isStream : id < 2 ^ 31) (endStream : Bool) (size : w64)
    (content : GoString) (isSize : uint.nat size = content.length)
    (small : content.length < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! DataHeader)) (Val #(W64 (id : Int)))) (Val #endStream)) (Val #size))
    {{ (header : GoString), RET #header;
        ⌜header ++ content = (H2.Frame.data id endStream content none).encode⌝ }} := by
  wp_start
  unfold DataFrame flagEndStream
  wp_auto
  wp_join iprop("stream" ∷ stream_ptr ↦ W64 (id : Int) ∗ "size" ∷ size_ptr ↦ size ∗
      "flags" ∷ flags_ptr ↦ (if endStream then W8 1 else W8 0)) with [stream size flags] as Hnext
  iNamed Hnext
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hs, -⟩
  wp_apply wp_bytes_to_string $$ Hs as -
  iapply HΦ
  ipureintro
  have same : size = W64 (content.length : Int) := by word
  show _ = H2.toUint 3 content.length ++ BitVec.ofNat 8 0 ::
    H2.flagsOctet [(H2.Flag.endStream, endStream), (H2.Flag.padded, false)] ::
      H2.toUint 4 id ++ content
  rw [toUint_three small, ← word_nat (n := id) (by omega), toUint_four, word_nat (by omega), ← same]
  cases endStream <;> rfl

/-! ## Field blocks -/

/-- `EncodeBlock` writes the frames of `H2.blockFrames`. -/
theorem wp_EncodeBlock (id : Nat) (endStream : Bool) (block : GoString) (size : Nat)
    (isStream : id ≠ 0 ∧ id < 2 ^ 31) (isSize : 0 < size ∧ size < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! EncodeBlock)) (Val #(W64 (id : Int)))) (Val #endStream))
        (Val #block)) (Val #(W64 (size : Int))))
    {{ RET #(H2.encodeBlock id endStream block size); (True : IProp GF) }} := by
  have header : ∀ endHeaders fragment,
      (H2.Frame.headers id endStream endHeaders none fragment none).Sendable :=
    fun _ _ => ⟨isStream.1, isStream.2, trivial, fun _ h => by cases h⟩
  wp_start
  unfold HeadersFrame ContinuationFrame
  wp_auto
  wp_apply wp_string_len as %Hl
  unfold H2.encodeBlock H2.blockFrames
  by_cases short : block.length ≤ size
  · rw [decide_true_of (by word), ite_eq_left short]
    wp_auto
    wp_apply wp_Encode_plain
      (v := ⟨W64 1, W64 (id : Int), endStream, true, false, block, 0, slice.nil, 0, 0, 0⟩)
      (.headers id endStream true none block none) ⟨rfl, rfl⟩ (header _ _) rfl rfl
    rw [List.flatMap_singleton]
    iapply HΦ
    itrivial
  rw [decide_false_of (by word), ite_eq_right short, List.flatMap_cons]
  wp_auto
  rw [slice_to_word (b := size) (by word) (by omega)]
  wp_auto
  wp_apply wp_Encode_plain
    (v := ⟨W64 1, W64 (id : Int), endStream, false, false, block.take size, 0, slice.nil, 0, 0, 0⟩)
    (.headers id endStream false none (block.take size) none) ⟨rfl, rfl⟩ (header _ _) rfl rfl
  wp_apply wp_string_to_bytes as %sl ⟨Hs, Hcap⟩
  wp_apply wp_string_len as -
  rw [slice_from_word (k := size) Hl (by word) (by omega) rfl]
  wp_auto
  generalize (H2.Frame.headers id endStream false none (block.take size) none).encode = front
  ihave HI : (∃ (sl : GoSlice) (written rest : GoString),
      "out" ∷ out_ptr ↦ sl ∗ "rest" ∷ rest_ptr ↦ rest ∗ "Hs" ∷ sl ↦* written ∗
      "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
      "%Hrest" ∷ ⌜rest.length < 2 ^ 63 ∧
        front ++ (H2.continuations id size (block.drop size)).flatMap H2.Frame.encode =
          written ++ (H2.continuations id size rest).flatMap H2.Frame.encode⌝ : IProp GF)
    $$ [out rest Hs Hcap]
  · iexists sl, front, block.drop size
    iframe
    ipureintro
    exact ⟨by simp; omega, rfl⟩
  wp_for HI
  obtain ⟨small, sofar⟩ := Hrest
  wp_apply wp_string_len as -
  by_cases last : rest.length ≤ size
  · rw [decide_false_of (P := uint.Z (W64 (size : Int)) < uint.Z (W64 (rest.length : Int))) (by word),
      loop_false]
    wp_auto
    wp_apply wp_Encode_plain
      (v := ⟨W64 9, W64 (id : Int), false, true, false, rest, 0, slice.nil, 0, 0, 0⟩)
      (.continuation id true rest) trivial isStream rfl rfl
    wp_apply wp_string_to_bytes as %sl₁ ⟨Hs₁, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl₂ ⟨Hs, -, -⟩
    wp_apply wp_bytes_to_string $$ Hs as -
    rw [sofar, H2.continuations, ite_eq_left (.inl last), List.flatMap_singleton]
    iapply HΦ
    itrivial
  · rw [decide_true_of (P := uint.Z (W64 (size : Int)) < uint.Z (W64 (rest.length : Int))) (by word),
      loop_true]
    wp_auto
    rw [slice_to_word (b := size) (by word) (by omega)]
    wp_auto
    wp_apply wp_Encode_plain
      (v := ⟨W64 9, W64 (id : Int), false, false, false, rest.take size, 0, slice.nil, 0, 0, 0⟩)
      (.continuation id false (rest.take size)) trivial isStream rfl rfl
    wp_apply wp_string_to_bytes as %sl₁ ⟨Hs₁, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl₂ ⟨Hs, Hcap, -⟩
    wp_apply wp_string_len as -
    rw [slice_from_word (k := size) small (by word) (by omega) rfl]
    wp_auto
    wp_for_post
    iframe
    iexists sl₂, _, rest.drop size
    iframe
    ipureintro
    refine ⟨by simp; omega, ?_⟩
    rw [sofar]
    conv => lhs; rw [H2.continuations, ite_eq_right (by omega), List.flatMap_cons]
    rw [List.append_assoc]

end github_com.iasakura.wandler.h2

end proof

end Perennial
