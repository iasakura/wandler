/-
The Go functions that read a frame compute the Lean ones (`Wandler/Http/H2/Read.lean`).
-/
module

public import Wandler.Http.H2.Step
public import Wandler.Proof.Hpack.Words
public import Wandler.Code.github_com.iasakura.wandler.h2
public import Wandler.GeneratedProof.github_com.iasakura.wandler.h2

@[expose] public section

noncomputable section

namespace Wandler.H2

open Perennial

variable [GooseExts]

/-- The Go value of a raw frame. It does not have the reserved bit, which a receiver ignores. -/
def RawFrame.toGo (raw : RawFrame) : github_com.iasakura.wandler.h2.rawFrame :=
  ⟨W64 (raw.type : Int), raw.flags, W64 (raw.stream : Int), raw.payload⟩

/-- 7: the error codes of the Go package are the numbers of the RFC. -/
def ErrorCode.toGo (code : ErrorCode) : w64 := W64 (code.toNat : Int)

/-- The Go value of an error. An error of the connection has stream 0. -/
def Error.toGo : Error → github_com.iasakura.wandler.h2.Error
  | .connection code => ⟨W64 0, code.toGo⟩
  | .stream id code => ⟨W64 (id : Int), code.toGo⟩

/-- 6.5: the parameters of a SETTINGS frame. Other frames have none. -/
def Frame.parameters : Frame → List (Nat × Nat)
  | .settings list => list
  | _ => []

def settingToGo (setting : Nat × Nat) : github_com.iasakura.wandler.h2.Setting :=
  ⟨W64 (setting.1 : Int), W64 (setting.2 : Int)⟩

/-- The Go value with no field set. -/
abbrev emptyFrame : github_com.iasakura.wandler.h2.Frame :=
  ⟨W64 0, W64 0, false, false, false, [], W64 0, slice.nil, W64 0, W64 0, W64 0⟩

/-- The Go value of a frame, if the slice `list` has the parameters. A priority and a promised
stream are left out, and of a padding only how much it counts for flow control (6.1) is there. -/
def Frame.toGo (list : GoSlice) : Frame → github_com.iasakura.wandler.h2.Frame
  | .data id endStream content padding =>
    { emptyFrame with
      Type' := W64 0x00, Stream' := W64 (id : Int), EndStream' := endStream, Data' := content,
      Padding' := W64 ((dataLength content padding - content.length : Nat) : Int) }
  | .headers id endStream endHeaders _ fragment _ =>
    { emptyFrame with
      Type' := W64 0x01, Stream' := W64 (id : Int), EndStream' := endStream,
      EndHeaders' := endHeaders, Data' := fragment }
  | .priority id _ =>
    { emptyFrame with Type' := W64 0x02, Stream' := W64 (id : Int) }
  | .rstStream id code =>
    { emptyFrame with
      Type' := W64 0x03, Stream' := W64 (id : Int), Code' := W64 (code : Int) }
  | .settings _ =>
    { emptyFrame with Type' := W64 0x04, Settings' := list }
  | .settingsAck =>
    { emptyFrame with Type' := W64 0x04, Ack' := true }
  | .pushPromise id endHeaders _ fragment _ =>
    { emptyFrame with
      Type' := W64 0x05, Stream' := W64 (id : Int), EndHeaders' := endHeaders,
      Data' := fragment }
  | .ping ack octets =>
    { emptyFrame with Type' := W64 0x06, Ack' := ack, Data' := octets }
  | .goaway last code debug =>
    { emptyFrame with
      Type' := W64 0x07, Last' := W64 (last : Int), Code' := W64 (code : Int), Data' := debug }
  | .windowUpdate id increment =>
    { emptyFrame with
      Type' := W64 0x08, Stream' := W64 (id : Int), Increment' := W64 (increment : Int) }
  | .continuation id endHeaders fragment =>
    { emptyFrame with
      Type' := W64 0x09, Stream' := W64 (id : Int), EndHeaders' := endHeaders,
      Data' := fragment }
  | .unknown type id payload =>
    { emptyFrame with
      Type' := W64 (type : Int), Stream' := W64 (id : Int), Data' := payload }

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

/-! ## Parts of a string -/

omit [GooseSemantics] [GooseInterp] in
/-- `s[i:j]`, where `i` and `j` are the numbers `a` and `b`. -/
theorem slice_word {s : GoString} {i j : w64} {a b : Nat} {e : Expr} (hi : sint.Z i = (a : Int))
    (hj : sint.Z j = (b : Int)) (ordered : a ≤ b) (inside : b ≤ s.length) :
    (if 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z j ∧ sint.Z j ≤ (s.length : Int) then
      Val #((s.drop (sint.nat i)).take (sint.nat j - sint.nat i)) else e) =
      Val #((s.drop a).take (b - a)) := by
  rw [ite_eq_left (by omega), show sint.nat i = a by word, show sint.nat j = b by word]

omit [GooseSemantics] [GooseInterp] in
/-- `s[:j]`, where `j` is the number `b`. -/
theorem slice_to_word {s : GoString} {j : w64} {b : Nat} {e : Expr}
    (hj : sint.Z j = (b : Int)) (inside : b ≤ s.length) :
    (if 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z j ∧ sint.Z j ≤ (s.length : Int) then
      Val #((s.drop 0).take (sint.nat j - 0)) else e) = Val #(s.take b) := by
  have := slice_word (e := e) (i := W64 0) (a := 0) rfl hj (Nat.zero_le _) inside
  rw [List.drop_zero, Nat.sub_zero] at this
  exact this

omit [GooseSemantics] [GooseInterp] in
/-- `s[i:j]`, where `i` and `j` are constants. -/
theorem slice_const {s : GoString} {i j : w64} {a b : Nat} {e : Expr} (hi : sint.Z i = (a : Int))
    (hj : sint.Z j = (b : Int)) (ordered : a ≤ b) (inside : b ≤ s.length) :
    (if 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z j ∧ sint.Z j ≤ (s.length : Int) then
      Val #((s.drop a).take (b - a)) else e) = Val #((s.drop a).take (b - a)) :=
  ite_eq_left (by omega)

omit [GooseSemantics] [GooseInterp] in
/-- `s[i:]`, where `i` is a constant. -/
theorem slice_from_const {s : GoString} {i : w64} {a : Nat} {e : Expr} (h : s.length < 2 ^ 63)
    (hi : sint.Z i = (a : Int)) (inside : a ≤ s.length) :
    (if 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z (W64 (s.length : Int)) ∧
        sint.Z (W64 (s.length : Int)) ≤ (s.length : Int) then
      Val #((s.drop a).take (sint.nat (W64 (s.length : Int)) - a)) else e) = Val #(s.drop a) := by
  rw [ite_eq_left (by word), List.take_of_length_le (by simp; word)]

/-! ## Numbers -/

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem word_mod {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    W64 (n : Int) % W64 (k : Int) = W64 ((n % k : Nat) : Int) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn)]

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem uint_append (front : Bytes) (octet : Byte) :
    H2.uint (front ++ [octet]) = H2.uint front * 256 + octet.toNat := by
  simp [H2.uint]

theorem wp_number (octets : GoString) (short : octets.length ≤ 7) :
    {{ (True : IProp GF) }} (App (Val (@! number)) (Val #octets))
    {{ RET #(W64 (H2.uint octets : Int)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ W64 (H2.uint pre : Int) ∗ "%Hs" ∷ ⌜octets = pre ++ post⌝ : IProp GF) $$ [i n]
  · iexists [], octets
    iframe
    ipureintro; rfl
  wp_for HI
  subst Hs
  cases post with
  | nil =>
    wp_apply wp_string_len as %Hl
    rw [loop_end]
    wp_auto
    rw [List.append_nil]
    iapply HΦ
    itrivial
  | cons octet post =>
    wp_apply wp_string_len as %Hl
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [octet], post
    have small := H2.uint_lt pre
    have power : 256 ^ pre.length ≤ 256 ^ 6 :=
      Nat.pow_le_pow_right (by decide) (by simp at short; omega)
    have isOctet := octet.isLt
    rw [next_index, uint_append, show W64 (H2.uint pre : Int) * W64 256 + W64 (uint.Z octet) =
      W64 ((H2.uint pre * 256 + octet.toNat : Nat) : Int) by word]
    iframe
    ipureintro; simp

theorem wp_number31 (octets : GoString) (short : octets.length ≤ 7) :
    {{ (True : IProp GF) }} (App (Val (@! number31)) (Val #octets))
    {{ (n : Nat), RET #(W64 (n : Int)); ⌜n = (H2.readBit31 octets).2⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_number _ short
  have small := H2.uint_lt octets
  have power : 256 ^ octets.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) short
  rw [show W64 (H2.uint octets : Int) % W64 2147483648 =
    W64 (((H2.readBit31 octets).2 : Nat) : Int) by rw [H2.readBit31]; word]
  iapply HΦ
  ipureintro; rfl

theorem wp_rawFrame_has (raw : H2.RawFrame) (flag : w8) :
    {{ (True : IProp GF) }} (App (Val (raw.toGo @!! rawFrame.ty @!! go!"has")) (Val #flag))
    {{ RET #(raw.has flag); (True : IProp GF) }} := by
  wp_start
  wp_auto
  rw [show (!decide (raw.flags &&& flag = W8 0)) = raw.has flag by simp [H2.RawFrame.has]]
  iapply HΦ
  itrivial

/-! ## The result of `parse` -/

/-- `v` is the Go value of `frame`, and owns its settings. -/
def ownFrame (dq : DFrac) (v : Frame) (frame : H2.Frame) : IProp GF :=
  iprop(∃ settings : GoSlice, ⌜v = frame.toGo settings⌝ ∗
    settings ↦*{dq} frame.parameters.map H2.settingToGo)

/-- What `parse` returns, where the specification reads `result`. -/
def parsed (v : Frame) (error : Error) (ok : Bool) : Except H2.Error H2.Frame → IProp GF
  | .ok frame => iprop(ownFrame (DFrac.own 1) v frame ∗ ⌜error = ⟨W64 0, W64 0⟩ ∧ ok = true⌝)
  | .error why => iprop(⌜v = H2.emptyFrame ∧ error = why.toGo ∧ ok = false⌝)

/-- Proves `parsed` of an error, when the values are known. -/
macro "parsed_error" : tactic =>
  `(tactic| (unfold parsed; dsimp only; ipureintro; exact ⟨rfl, rfl, rfl⟩))

/-- Proves `parsed` of a frame that is not SETTINGS, when the values are known. -/
macro "parsed_ok" : tactic =>
  `(tactic| (
    unfold parsed ownFrame
    dsimp only [H2.Frame.parameters, List.map_nil]
    isplitl
    · iexists slice.nil
      isplitl
      · ipureintro; rfl
      · first | iapply ownSlice_nil | (rw [List.map_nil]; iapply ownSlice_nil)
    · ipureintro; exact ⟨rfl, rfl⟩))

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem zero_frame : zero_val Frame = H2.emptyFrame := rfl

/-- `refuse` makes an error of the connection. -/
theorem wp_refuse (code : w64) :
    {{ (True : IProp GF) }} (App (Val (@! refuse)) (Val #code))
    {{ RET (PairV (PairV #H2.emptyFrame #(Error.mk (W64 0) code)) #false);
        (True : IProp GF) }} := by
  wp_start
  wp_auto
  rw [zero_frame, show (0 : w64) = W64 0 from rfl]
  iapply HΦ
  itrivial

/-! ## Padding -/

/-- What `unpad` returns: the content and `NoError`, or the error. -/
def unpadded : H2.Unpadded → GoString × w64
  | .content content _ => (content, W64 0)
  | .empty => ([], W64 6)
  | .tooLong => ([], W64 1)

theorem wp_unpad (raw : H2.RawFrame) :
    {{ (True : IProp GF) }} (App (Val (@! unpad)) (Val #raw.toGo))
    {{ (content : GoString) (code : w64), RET (PairV #content #code);
        ⌜unpadded (H2.unpad (raw.has H2.Flag.padded) raw.payload) = (content, code)⌝ }} := by
  wp_start
  unfold NoError FrameSizeError ProtocolError flagPadded
  wp_auto
  wp_apply wp_rawFrame_has raw (W8 8)
  rw [show H2.Flag.padded = W8 8 from rfl]
  cases raw.has (W8 8) with
  | false =>
    wp_auto
    iapply HΦ
    ipureintro; rfl
  | true =>
  wp_auto
  unfold H2.unpad
  rw [ite_eq_left rfl]
  obtain ⟨type, flags, reserved, stream, payload⟩ := raw
  dsimp only
  cases payload with
  | nil =>
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ
    ipureintro; rfl
  | cons length rest =>
  rw [decide_false_of (by simp)]
  wp_auto
  wp_apply wp_string_len as %Hl
  rw [slice_tail Hl]
  wp_auto
  wp_apply wp_string_len as -
  simp only [List.length_cons] at Hl
  have isOctet := length.isLt
  by_cases enough : length.toNat ≤ rest.length
  · rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_to_word (b := rest.length - length.toNat) (by word) (by omega)]
    wp_auto
    simp only [↓reduceIte, enough]
    iapply HΦ
    ipureintro; rfl
  · rw [decide_true_of (by word)]
    wp_auto
    simp only [↓reduceIte, enough]
    iapply HΦ
    ipureintro; rfl

/-! ## Each type of frame -/

/-- The numbers of a raw frame, as they are in its header. -/
def Fits (raw : H2.RawFrame) : Prop := raw.type < 256 ∧ raw.stream < 2 ^ 31

theorem wp_parseReset (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parseReset)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readRstStream raw) }} := by
  wp_start
  unfold ProtocolError FrameSizeError ResetFrame
  wp_auto
  unfold H2.readRstStream
  obtain ⟨-, isStream⟩ := fits
  by_cases connection : raw.stream = 0
  · rw [decide_true_of (by rw [connection]; rfl), ite_eq_left connection]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [decide_false_of (by word), ite_eq_right connection]
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases size : raw.payload.length = 4
  · rw [decide_true_of (by rw [size]; rfl), ite_eq_right (not_not_intro size)]
    wp_auto
    wp_apply wp_number _ (by omega)
    iapply HΦ
    parsed_ok
  · rw [decide_false_of (by word), ite_eq_left size]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error

theorem wp_parsePriority (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parsePriority)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readPriorityFrame raw) }} := by
  wp_start
  unfold ProtocolError FrameSizeError PriorityFrame
  wp_auto
  unfold H2.readPriorityFrame
  obtain ⟨-, isStream⟩ := fits
  by_cases connection : raw.stream = 0
  · rw [decide_true_of (by rw [connection]; rfl), ite_eq_left connection]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [decide_false_of (by word), ite_eq_right connection]
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases size : raw.payload.length = 5
  · rw [decide_true_of (by rw [size]; rfl), ite_eq_right (not_not_intro size)]
    wp_auto
    iapply HΦ
    parsed_ok
  · rw [decide_false_of (by word), ite_eq_left size]
    wp_auto
    iapply HΦ
    parsed_error

theorem wp_parsePing (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parsePing)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readPing raw) }} := by
  wp_start
  unfold ProtocolError FrameSizeError PingFrame flagAck
  wp_auto
  unfold H2.readPing
  obtain ⟨-, isStream⟩ := fits
  by_cases connection : raw.stream ≠ 0
  · rw [decide_false_of (by word), ite_eq_left connection]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [ite_eq_right connection]
  replace connection := Decidable.not_not.mp connection
  rw [decide_true_of (by rw [connection]; rfl)]
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases size : raw.payload.length = 8
  · rw [decide_true_of (by rw [size]; rfl), ite_eq_right (not_not_intro size)]
    wp_auto
    wp_apply wp_rawFrame_has raw (W8 1)
    iapply HΦ
    parsed_ok
  · rw [decide_false_of (by word), ite_eq_left size]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error

theorem wp_parseContinuation (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parseContinuation)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readContinuation raw) }} := by
  wp_start
  unfold ProtocolError ContinuationFrame flagEndHeaders
  wp_auto
  unfold H2.readContinuation
  obtain ⟨-, isStream⟩ := fits
  by_cases connection : raw.stream = 0
  · rw [decide_true_of (by rw [connection]; rfl), ite_eq_left connection]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [decide_false_of (by word), ite_eq_right connection]
  wp_auto
  wp_apply wp_rawFrame_has raw (W8 4)
  iapply HΦ
  parsed_ok

theorem wp_parseWindowUpdate (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parseWindowUpdate)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readWindowUpdate raw) }} := by
  wp_start
  unfold ProtocolError FrameSizeError WindowUpdateFrame
  wp_auto
  unfold H2.readWindowUpdate
  obtain ⟨-, isStream⟩ := fits
  wp_apply wp_string_len as %Hl
  by_cases size : raw.payload.length ≠ 4
  · rw [decide_false_of (by word), ite_eq_left size]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [ite_eq_right size]
  replace size := Decidable.not_not.mp size
  rw [decide_true_of (by rw [size]; rfl)]
  wp_auto
  wp_apply wp_number31 _ (by omega) as %increment %read
  have small : increment < 2 ^ 31 := by rw [read]; exact Nat.mod_lt _ (by decide)
  rw [← read]
  by_cases zero : increment = 0
  · rw [decide_true_of (by rw [zero]; rfl), ite_eq_left zero]
    wp_auto
    iapply HΦ
    by_cases connection : raw.stream = 0
    · rw [ite_eq_left connection, connection]
      parsed_error
    · rw [ite_eq_right connection]
      parsed_error
  · rw [decide_false_of (by word), ite_eq_right zero]
    wp_auto
    iapply HΦ
    parsed_ok

theorem wp_parseGoaway (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parseGoaway)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readGoaway raw) }} := by
  wp_start
  unfold ProtocolError FrameSizeError GoawayFrame
  wp_auto
  unfold H2.readGoaway
  obtain ⟨-, isStream⟩ := fits
  by_cases connection : raw.stream ≠ 0
  · rw [decide_false_of (by word), ite_eq_left connection]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [ite_eq_right connection]
  replace connection := Decidable.not_not.mp connection
  rw [decide_true_of (by rw [connection]; rfl)]
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases size : raw.payload.length < 8
  · rw [decide_true_of (by word), ite_eq_left size]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [decide_false_of (by word), ite_eq_right size]
  wp_auto
  rw [slice_const (by decide) (by decide) (by decide) (by omega)]
  wp_auto
  wp_apply wp_number31 _ (by simp; omega) as %last %read
  rw [slice_const (by decide) (by decide) (by decide) (by omega)]
  wp_auto
  wp_apply wp_number _ (by simp; omega)
  wp_apply wp_string_len as -
  rw [slice_from_const Hl (by decide) (by omega)]
  wp_auto
  rw [List.drop_zero, Nat.sub_zero] at read
  rw [← read]
  iapply HΦ
  parsed_ok

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- 6.9.1: a DATA frame counts with its whole payload. -/
theorem dataLength_unpad {padded : Bool} {payload content : Bytes} {padding : Option Bytes}
    (h : H2.unpad padded payload = .content content padding) :
    H2.dataLength content padding = payload.length := by
  unfold H2.unpad at h
  split at h
  · split at h
    · cases h
    · next length rest =>
      split at h
      · next enough =>
        cases h
        simp only [H2.dataLength, List.length_take, List.length_drop, List.length_cons]
        omega
      · cases h
  · cases h
    rfl

theorem wp_parseData (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parseData)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readData raw) }} := by
  wp_start
  unfold NoError ProtocolError FrameSizeError DataFrame flagEndStream
  wp_auto
  unfold H2.readData
  obtain ⟨-, isStream⟩ := fits
  by_cases connection : raw.stream = 0
  · rw [decide_true_of (by rw [connection]; rfl), ite_eq_left connection]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [decide_false_of (by word), ite_eq_right connection]
  wp_auto
  wp_apply wp_unpad raw as %content %code %Hunpad
  cases hunpad : H2.unpad (raw.has H2.Flag.padded) raw.payload with
  | content _ padding =>
    rw [hunpad] at Hunpad
    cases Hunpad
    rw [decide_false_of (by decide)]
    wp_auto
    wp_apply wp_rawFrame_has raw (W8 1)
    wp_apply wp_string_len as %Hl
    wp_apply wp_string_len as -
    have whole := dataLength_unpad hunpad
    have part : content.length ≤ raw.payload.length := by rw [← whole]; exact Nat.le_add_right _ _
    rw [show W64 (raw.payload.length : Int) - W64 (content.length : Int) =
      W64 ((H2.dataLength content padding - content.length : Nat) : Int) by rw [whole]; word]
    iapply HΦ
    parsed_ok
  | empty =>
    rw [hunpad] at Hunpad
    cases Hunpad
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ
    parsed_error
  | tooLong =>
    rw [hunpad] at Hunpad
    cases Hunpad
    rw [decide_false_of (by decide)]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error

theorem wp_parseHeaders (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parseHeaders)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readHeaders raw) }} := by
  wp_start
  unfold NoError ProtocolError FrameSizeError HeadersFrame flagEndStream flagEndHeaders
    flagPriority
  wp_auto
  unfold H2.readHeaders
  obtain ⟨-, isStream⟩ := fits
  by_cases connection : raw.stream = 0
  · rw [decide_true_of (by rw [connection]; rfl), ite_eq_left connection]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [decide_false_of (by word), ite_eq_right connection]
  wp_auto
  wp_apply wp_unpad raw as %content %code %Hunpad
  cases hunpad : H2.unpad (raw.has H2.Flag.padded) raw.payload with
  | content _ padding =>
    rw [hunpad] at Hunpad
    cases Hunpad
    wp_auto
    wp_apply wp_rawFrame_has raw (W8 32)
    rw [show H2.Flag.priority = W8 32 from rfl]
    cases raw.has (W8 32) with
    | false =>
      wp_auto
      wp_apply wp_rawFrame_has raw (W8 1)
      wp_apply wp_rawFrame_has raw (W8 4)
      iapply HΦ
      dsimp only
      rw [ite_eq_right (by decide)]
      parsed_ok
    | true =>
    wp_auto
    wp_apply wp_string_len as %Hl
    by_cases size : content.length < 5
    · rw [decide_true_of (by word)]
      wp_auto
      wp_apply wp_refuse
      iapply HΦ
      dsimp only
      rw [ite_eq_left rfl, ite_eq_left size]
      parsed_error
    · rw [decide_false_of (by word)]
      wp_auto
      wp_apply wp_string_len as -
      rw [slice_from_const Hl (by decide) (by omega)]
      wp_auto
      wp_apply wp_rawFrame_has raw (W8 1)
      wp_apply wp_rawFrame_has raw (W8 4)
      iapply HΦ
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right size]
      parsed_ok
  | empty =>
    rw [hunpad] at Hunpad
    cases Hunpad
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  | tooLong =>
    rw [hunpad] at Hunpad
    cases Hunpad
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error

theorem wp_parsePushPromise (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parsePushPromise)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readPushPromise raw) }} := by
  wp_start
  unfold NoError ProtocolError FrameSizeError PushPromiseFrame flagEndHeaders
  wp_auto
  unfold H2.readPushPromise
  obtain ⟨-, isStream⟩ := fits
  by_cases connection : raw.stream = 0
  · rw [decide_true_of (by rw [connection]; rfl), ite_eq_left connection]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [decide_false_of (by word), ite_eq_right connection]
  wp_auto
  wp_apply wp_unpad raw as %content %code %Hunpad
  cases hunpad : H2.unpad (raw.has H2.Flag.padded) raw.payload with
  | content _ padding =>
    rw [hunpad] at Hunpad
    cases Hunpad
    wp_auto
    wp_apply wp_string_len as %Hl
    by_cases size : content.length < 4
    · rw [decide_true_of (by word)]
      wp_auto
      wp_apply wp_refuse
      iapply HΦ
      dsimp only
      rw [ite_eq_left size]
      parsed_error
    · rw [decide_false_of (by word)]
      wp_auto
      wp_apply wp_rawFrame_has raw (W8 4)
      wp_apply wp_string_len as -
      rw [slice_from_const Hl (by decide) (by omega)]
      wp_auto
      iapply HΦ
      dsimp only
      rw [ite_eq_right size]
      parsed_ok
  | empty =>
    rw [hunpad] at Hunpad
    cases Hunpad
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  | tooLong =>
    rw [hunpad] at Hunpad
    cases Hunpad
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem readSettings_parts {payload : Bytes} (enough : 6 ≤ payload.length) :
    H2.readSettings payload = (H2.uint (payload.take 2), H2.uint ((payload.drop 2).take 4)) ::
      H2.readSettings (payload.drop 6) := by
  match payload, enough with
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

theorem wp_parseSettings (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parseSettings)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readSettingsFrame raw) }} := by
  wp_start
  unfold ProtocolError FrameSizeError SettingsFrame flagAck
  wp_auto
  unfold H2.readSettingsFrame
  obtain ⟨-, isStream⟩ := fits
  by_cases connection : raw.stream ≠ 0
  · rw [decide_false_of (by word), ite_eq_left connection]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    parsed_error
  rw [ite_eq_right connection]
  replace connection := Decidable.not_not.mp connection
  rw [decide_true_of (by rw [connection]; rfl)]
  wp_auto
  wp_apply wp_rawFrame_has raw (W8 1)
  rw [show H2.Flag.ack = W8 1 from rfl]
  cases raw.has (W8 1) with
  | true =>
    wp_auto
    by_cases size : raw.payload ≠ []
    · rw [decide_false_of size]
      wp_auto
      wp_apply wp_refuse
      iapply HΦ
      rw [ite_eq_left rfl, ite_eq_left size]
      parsed_error
    · rw [decide_true_of (Decidable.not_not.mp size)]
      wp_auto
      iapply HΦ
      rw [ite_eq_left rfl, ite_eq_right size]
      parsed_ok
  | false =>
  wp_auto
  wp_apply wp_string_len as %Hl
  rw [ite_eq_right (by decide : ¬ false = true), show W64 (raw.payload.length : Int) % W64 6 =
    W64 ((raw.payload.length % 6 : Nat) : Int) from word_mod (by omega) (by decide)]
  by_cases size : raw.payload.length % 6 ≠ 0
  · rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_refuse
    iapply HΦ
    rw [ite_eq_left size]
    parsed_error
  rw [ite_eq_right size]
  replace size := Decidable.not_not.mp size
  rw [decide_true_of (by rw [size]; rfl)]
  wp_auto
  ihave HI : (∃ (settings : GoSlice) (rest : GoString) (before : List (Nat × Nat)),
      "settings" ∷ settings_ptr ↦ settings ∗ "rest" ∷ rest_ptr ↦ rest ∗
      "Hs" ∷ settings ↦* before.map H2.settingToGo ∗
      "Hcap" ∷ ownSliceCap Setting settings (DFrac.own 1) ∗
      "%Hrest" ∷ ⌜rest.length % 6 = 0 ∧ rest.length < 2 ^ 63 ∧
        H2.readSettings raw.payload = before ++ H2.readSettings rest⌝ : IProp GF)
    $$ [settings rest]
  · iexists slice.nil, raw.payload, []
    iframe
    rw [List.map_nil]
    isplitl
    · iapply ownSlice_nil
    isplitl
    · iapply ownSliceCap_nil
    ipureintro; exact ⟨size, Hl, rfl⟩
  wp_for HI
  obtain ⟨multiple, short, sofar⟩ := Hrest
  by_cases over : rest = []
  · subst over
    rw [decide_true_of rfl, Bool.not_true, loop_false, sofar, show H2.readSettings [] = [] from rfl, List.append_nil]
    wp_auto
    iapply HΦ
    unfold parsed ownFrame
    dsimp only [H2.Frame.parameters]
    isplitl [Hs]
    · iexists settings
      iframe
      ipureintro; rfl
    · ipureintro; exact ⟨rfl, rfl⟩
  · have enough : 6 ≤ rest.length := by
      have := List.length_pos_iff.mpr over
      omega
    rw [decide_false_of over, Bool.not_false, loop_true]
    wp_auto
    rw [slice_const (by decide) (by decide) (by decide) (by omega)]
    wp_auto
    wp_apply wp_number _ (by simp; omega)
    rw [slice_const (by decide) (by decide) (by decide) (by omega)]
    wp_auto
    wp_apply wp_number _ (by simp; omega)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl₁ ⟨Hs₁, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
    wp_for_post
    wp_apply wp_string_len as -
    rw [slice_from_const short (by decide) enough]
    wp_auto
    iframe
    iexists sl', rest.drop 6, before ++ [(H2.uint (rest.take 2), H2.uint ((rest.drop 2).take 4))]
    rw [List.map_append]
    iframe
    ipureintro
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    rw [sofar, readSettings_parts enough, List.append_assoc]
    rfl

/-- `parse` is `readFrame`. -/
theorem wp_parse (raw : H2.RawFrame) (fits : Fits raw) :
    {{ (True : IProp GF) }} (App (Val (@! parse)) (Val #raw.toGo))
    {{ (v : Frame) (error : Error) (ok : Bool), RET (PairV (PairV #v #error) #ok);
        parsed v error ok (H2.readFrame raw) }} := by
  wp_start
  unfold DataFrame HeadersFrame PriorityFrame ResetFrame SettingsFrame PushPromiseFrame PingFrame
    GoawayFrame WindowUpdateFrame ContinuationFrame
  wp_auto
  unfold H2.readFrame
  have isType := fits.1
  by_cases type : raw.type = 0x00
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parseData raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  clear type
  by_cases type : raw.type = 0x01
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parseHeaders raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  clear type
  by_cases type : raw.type = 0x02
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parsePriority raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  clear type
  by_cases type : raw.type = 0x03
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parseReset raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  clear type
  by_cases type : raw.type = 0x04
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parseSettings raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  clear type
  by_cases type : raw.type = 0x05
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parsePushPromise raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  clear type
  by_cases type : raw.type = 0x06
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parsePing raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  clear type
  by_cases type : raw.type = 0x07
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parseGoaway raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  clear type
  by_cases type : raw.type = 0x08
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parseWindowUpdate raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  clear type
  by_cases type : raw.type = 0x09
  · rw [decide_true_of (by rw [type]; rfl), ite_eq_left type]
    wp_auto
    wp_apply wp_parseContinuation raw fits as %v %error %ok Hresult
    iapply HΦ $$ Hresult
  rw [decide_false_of (by word), ite_eq_right type]
  wp_auto
  iapply HΦ
  parsed_ok

end github_com.iasakura.wandler.h2

end proof

end Perennial
