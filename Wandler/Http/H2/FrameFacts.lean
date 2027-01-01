/-
What is proved of HTTP/2 frames.

* `isRawFrame_iff`, `IsRawFrame.unique`: octets are at most one raw frame, and say where it ends.
  The function `readRaw` computes it.
* `isFrame_iff`: a raw frame is at most one frame. The function `readFrame` computes it.
* `layoutError_of_readFrame`, `readFrame_of_layoutError`: a raw frame is a frame, or has an error of
  layout, and not both. So the rules of `LayoutError` are all the ways in which a frame can be
  wrong by itself.
-/
module

public import Wandler.Http.H2.Read

@[expose] public section

namespace Wandler.H2

/-! ## Numbers -/

theorem uint_cons (octet : Byte) (octets : Bytes) :
    uint (octet :: octets) = octet.toNat * 256 ^ octets.length + uint octets := by
  have fold : ∀ (octets : Bytes) (n : Nat),
      octets.foldl (fun n octet => n * 256 + octet.toNat) n =
        n * 256 ^ octets.length + octets.foldl (fun n octet => n * 256 + octet.toNat) 0 := by
    intro octets
    induction octets with
    | nil => intro n; simp
    | cons first octets ih =>
      intro n
      rw [List.foldl_cons, List.foldl_cons, ih (n * 256 + first.toNat), ih (0 * 256 + first.toNat),
        List.length_cons, Nat.pow_succ]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      rw [Nat.mul_comm (256 ^ octets.length) 256]
  unfold uint
  rw [List.foldl_cons, fold octets (0 * 256 + octet.toNat)]
  simp

theorem uint_lt (octets : Bytes) : uint octets < 256 ^ octets.length := by
  induction octets with
  | nil => simp [uint]
  | cons octet octets ih =>
    rw [uint_cons, List.length_cons, Nat.pow_succ]
    have h1 : octet.toNat < 256 := octet.isLt
    have h2 : (octet.toNat + 1) * 256 ^ octets.length ≤ 256 * 256 ^ octets.length :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    rw [Nat.mul_comm (256 ^ octets.length) 256]
    omega

theorem isBit31_iff {octets : Bytes} {bit : Bool} {value : Nat} :
    IsBit31 octets bit value ↔ octets.length = 4 ∧ readBit31 octets = (bit, value) := by
  unfold IsBit31 readBit31
  constructor
  · rintro ⟨length, number, small⟩
    refine ⟨length, ?_⟩
    rw [number]
    cases bit
    · simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add, Prod.mk.injEq,
        decide_eq_false_iff_not]
      omega
    · simp only [Bool.toNat_true, Nat.one_mul, Prod.mk.injEq, decide_eq_true_eq]
      omega
  · rintro ⟨length, read⟩
    have small := uint_lt octets
    rw [length] at small
    simp only [Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    refine ⟨length, ?_, Nat.mod_lt _ (by decide)⟩
    by_cases high : 2 ^ 31 ≤ uint octets
    · simp only [high, decide_true, Bool.toNat_true]; omega
    · simp only [high, decide_false, Bool.toNat_false]; omega

/-! ## The frame header -/

theorem length_three {octets : Bytes} (h : octets.length = 3) : ∃ a b c, octets = [a, b, c] := by
  match octets, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

theorem length_four {octets : Bytes} (h : octets.length = 4) :
    ∃ a b c d, octets = [a, b, c, d] := by
  match octets, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- `readRaw` reads the raw frame at the start of a stream, whatever follows it. -/
theorem readRaw_of_isRawFrame {octets : Bytes} {raw : RawFrame} (h : IsRawFrame octets raw)
    (rest : Bytes) : readRaw (octets ++ rest) = some (raw, rest) := by
  obtain ⟨length3, number, bit31⟩ := h
  obtain ⟨l0, l1, l2, rfl⟩ := length_three length3
  obtain ⟨length4, read⟩ := isBit31_iff.1 bit31
  obtain ⟨i0, i1, i2, i3, rfl⟩ := length_four length4
  simp only [List.cons_append, List.nil_append, readRaw, number, read, List.length_append]
  rw [ite_eq_right (by omega), List.take_left' rfl, List.drop_left' rfl]

/-- What `readRaw` reads is a raw frame, and the octets before the rest are its octets. -/
theorem isRawFrame_of_readRaw {octets rest : Bytes} {raw : RawFrame}
    (h : readRaw octets = some (raw, rest)) :
    ∃ frame, octets = frame ++ rest ∧ IsRawFrame frame raw := by
  unfold readRaw at h
  split at h
  · next l0 l1 l2 type flags i0 i1 i2 i3 tail =>
    split at h
    · cases h
    · next enough =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[l0, l1, l2] ++ type :: flags :: [i0, i1, i2, i3] ++
        tail.take (uint [l0, l1, l2]), by simp, ?_⟩
      exact .frame rfl (by rw [List.length_take]; omega) (isBit31_iff.2 ⟨rfl, rfl⟩)
  · cases h

theorem isRawFrame_iff {octets rest : Bytes} {raw : RawFrame} :
    readRaw octets = some (raw, rest) ↔ ∃ frame, octets = frame ++ rest ∧ IsRawFrame frame raw :=
  ⟨isRawFrame_of_readRaw, fun ⟨_, split, isFrame⟩ => split ▸ readRaw_of_isRawFrame isFrame rest⟩

/-- Octets are at most one raw frame, and say where it ends: a stream of octets is cut into frames
in one way. -/
theorem IsRawFrame.unique {first second rest rest' : Bytes} {raw raw' : RawFrame}
    (isFirst : IsRawFrame first raw) (isSecond : IsRawFrame second raw')
    (same : first ++ rest = second ++ rest') : first = second ∧ raw = raw' ∧ rest = rest' := by
  have h := readRaw_of_isRawFrame isFirst rest
  rw [same, readRaw_of_isRawFrame isSecond rest'] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨List.append_cancel_right same, rfl, rfl⟩

/-! ## The parts of a payload -/

theorem isPadded_iff {padded : Bool} {payload content : Bytes} {padding : Option Bytes} :
    IsPadded padded payload content padding ↔ unpad padded payload = .content content padding := by
  constructor
  · intro h
    cases h with
    | plain => rfl
    | @padded octet content padding length =>
      have fits : octet.toNat ≤ (content ++ padding).length := by
        rw [List.length_append]; omega
      have rest : (content ++ padding).length - octet.toNat = content.length := by
        rw [List.length_append]; omega
      simp only [unpad, ↓reduceIte, List.cons_append]
      rw [ite_eq_left fits, rest, List.take_left' rfl, List.drop_left' rfl]
  · intro h
    unfold unpad at h
    split at h
    · next isPadded =>
      subst isPadded
      split at h
      · cases h
      · next length rest =>
        split at h
        · next fits =>
          cases h
          have split := List.take_append_drop (rest.length - length.toNat) rest
          rw [show length :: rest =
            length :: (rest.take (rest.length - length.toNat) ++
              rest.drop (rest.length - length.toNat)) by rw [split]]
          exact .padded (by rw [List.length_drop]; omega)
        · cases h
    · next notPadded =>
      cases h
      rw [Bool.not_eq_true] at notPadded
      subst notPadded
      exact .plain

theorem unpad_empty {padded : Bool} {payload : Bytes} :
    unpad padded payload = .empty ↔ padded = true ∧ payload = [] := by
  unfold unpad
  constructor
  · intro h
    split at h
    · next isPadded =>
      split at h
      · exact ⟨isPadded, rfl⟩
      · split at h <;> cases h
    · cases h
  · rintro ⟨rfl, rfl⟩
    rfl

theorem unpad_tooLong {padded : Bool} {payload : Bytes} :
    unpad padded payload = .tooLong ↔ padded = true ∧ PaddingTooLong payload := by
  unfold unpad PaddingTooLong
  constructor
  · intro h
    split at h
    · next isPadded =>
      split at h
      · cases h
      · next length rest =>
        split at h
        · cases h
        · next long => exact ⟨isPadded, length, rest, rfl, by omega⟩
    · cases h
  · rintro ⟨rfl, length, rest, rfl, long⟩
    simp only [↓reduceIte]
    rw [ite_eq_right (by omega)]

theorem contentOf_of_unpad {padded : Bool} {payload content : Bytes} {padding : Option Bytes}
    (h : unpad padded payload = .content content padding) :
    contentOf padded payload = some content := by
  unfold unpad at h
  unfold contentOf
  split at h
  · next isPadded =>
    rw [ite_eq_left isPadded]
    split at h
    · cases h
    · split at h
      · next fits => cases h; simp only [ite_eq_left fits]
      · cases h
  · next notPadded => cases h; rw [ite_eq_right notPadded]

theorem unpad_of_contentOf {padded : Bool} {payload content : Bytes}
    (h : contentOf padded payload = some content) :
    ∃ padding, unpad padded payload = .content content padding := by
  unfold contentOf at h
  unfold unpad
  split at h
  · next isPadded =>
    rw [ite_eq_left isPadded]
    split at h
    · cases h
    · split at h
      · next fits => cases h; exact ⟨_, by simp only []; rw [ite_eq_left fits]⟩
      · cases h
  · next notPadded => cases h; exact ⟨none, by rw [ite_eq_right notPadded]⟩

theorem length_five {octets : Bytes} (h : octets.length = 5) :
    ∃ a b c d e, octets = [a, b, c, d, e] := by
  match octets, h with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

theorem isPriority_iff {octets : Bytes} {priority : Priority} :
    IsPriority octets priority ↔ octets.length = 5 ∧ readPriority octets = priority := by
  constructor
  · rintro ⟨bit31⟩
    obtain ⟨length4, read⟩ := isBit31_iff.1 bit31
    obtain ⟨a, b, c, d, rfl⟩ := length_four length4
    refine ⟨rfl, ?_⟩
    simp only [readPriority, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
      read]
    rfl
  · rintro ⟨length5, rfl⟩
    obtain ⟨a, b, c, d, weight, rfl⟩ := length_five length5
    exact IsPriority.priority (first := [a, b, c, d]) (isBit31_iff.2 ⟨rfl, rfl⟩)

theorem areSettings_of_read : ∀ octets : Bytes, octets.length % 6 = 0 →
    AreSettings octets (readSettings octets)
  | [], _ => .nil
  | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h => by
    simp at h
  | i0 :: i1 :: v0 :: v1 :: v2 :: v3 :: rest, h => by
    have more := areSettings_of_read rest (by simp only [List.length_cons] at h; omega)
    exact AreSettings.cons (identifier := [i0, i1]) (value := [v0, v1, v2, v3]) rfl rfl more

theorem areSettings_iff {octets : Bytes} {settings : List (Nat × Nat)} :
    AreSettings octets settings ↔ octets.length % 6 = 0 ∧ readSettings octets = settings := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨rfl, rfl⟩
    | @cons identifier value rest settings length2 length4 _ ih =>
      obtain ⟨i0, i1, rfl⟩ : ∃ i0 i1, identifier = [i0, i1] := by
        match identifier, length2 with
        | [i0, i1], _ => exact ⟨i0, i1, rfl⟩
      obtain ⟨v0, v1, v2, v3, rfl⟩ := length_four length4
      refine ⟨by simp only [List.cons_append, List.nil_append, List.length_cons]; omega, ?_⟩
      simp only [List.cons_append, List.nil_append, readSettings, ih.2]
  · rintro ⟨multiple, rfl⟩
    exact areSettings_of_read octets multiple

theorem readPriority_append {first : Bytes} (length5 : first.length = 5) (rest : Bytes) :
    readPriority (first ++ rest) = readPriority first := by
  obtain ⟨a, b, c, d, e, rfl⟩ := length_five length5
  rfl

theorem isHeadersContent_priority {content fragment : Bytes} {priority : Option Priority} :
    IsHeadersContent true content priority fragment ↔
      5 ≤ content.length ∧ priority = some (readPriority content) ∧ fragment = content.drop 5 := by
  constructor
  · intro h
    cases h with
    | @priority first fragment priority isPriority =>
      obtain ⟨length5, rfl⟩ := isPriority_iff.1 isPriority
      refine ⟨by rw [List.length_append]; omega, by rw [readPriority_append length5], ?_⟩
      rw [List.drop_left' length5]
  · rintro ⟨long, rfl, rfl⟩
    have length5 : (content.take 5).length = 5 := by rw [List.length_take]; omega
    have h := IsHeadersContent.priority (fragment := content.drop 5)
      (isPriority_iff.2 ⟨length5, rfl⟩)
    have same := readPriority_append length5 (content.drop 5)
    rw [List.take_append_drop] at h same
    rw [same]
    exact h

theorem isHeadersContent_plain {content fragment : Bytes} {priority : Option Priority} :
    IsHeadersContent false content priority fragment ↔ priority = none ∧ fragment = content := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .plain

/-! ## Frames -/

/-- What `readFrame` gives is right: a frame of the raw frame, or an error of its layout. -/
def Agrees (raw : RawFrame) : Except Error Frame → Prop
  | .ok frame => IsFrame raw frame
  | .error error => LayoutError raw error

theorem readData_agrees {raw : RawFrame} (type : raw.type = 0x00) :
    Agrees raw (readData raw) := by
  unfold readData
  split
  · next stream => exact LayoutError.dataStream type stream
  · next stream =>
    split
    · next content padding unpadded => exact IsFrame.data type stream (isPadded_iff.2 unpadded)
    · next empty =>
      exact LayoutError.dataEmpty type (unpad_empty.1 empty).1 (unpad_empty.1 empty).2
    · next tooLong =>
      exact LayoutError.dataPadding type (unpad_tooLong.1 tooLong).1 (unpad_tooLong.1 tooLong).2

theorem readHeaders_agrees {raw : RawFrame} (type : raw.type = 0x01) :
    Agrees raw (readHeaders raw) := by
  unfold readHeaders
  split
  · next stream => exact LayoutError.headersStream type stream
  · next stream =>
    split
    · next content padding unpadded =>
      split
      · next hasPriority =>
        split
        · next short =>
          exact LayoutError.headersSmall type
            (.inr ⟨hasPriority, content, contentOf_of_unpad unpadded, short⟩)
        · next long =>
          refine IsFrame.headers type stream (isPadded_iff.2 unpadded) ?_
          rw [hasPriority]
          exact isHeadersContent_priority.2 ⟨by omega, rfl, rfl⟩
      · next noPriority =>
        refine IsFrame.headers type stream (isPadded_iff.2 unpadded) ?_
        rw [Bool.not_eq_true] at noPriority
        rw [noPriority]
        exact .plain
    · next empty => exact LayoutError.headersSmall type (.inl (unpad_empty.1 empty))
    · next tooLong =>
      exact LayoutError.headersPadding type (unpad_tooLong.1 tooLong).1
        (unpad_tooLong.1 tooLong).2

theorem readPriorityFrame_agrees {raw : RawFrame} (type : raw.type = 0x02) :
    Agrees raw (readPriorityFrame raw) := by
  unfold readPriorityFrame
  split
  · next stream => exact LayoutError.priorityStream type stream
  · next stream =>
    split
    · next size => exact LayoutError.prioritySize type size
    · next size => exact IsFrame.priority type stream (isPriority_iff.2 ⟨by omega, rfl⟩)

theorem readRstStream_agrees {raw : RawFrame} (type : raw.type = 0x03) :
    Agrees raw (readRstStream raw) := by
  unfold readRstStream
  split
  · next stream => exact LayoutError.rstStreamStream type stream
  · next stream =>
    split
    · next size => exact LayoutError.rstStreamSize type size
    · next size => exact IsFrame.rstStream type stream (by omega)

theorem readSettingsFrame_agrees {raw : RawFrame} (type : raw.type = 0x04) :
    Agrees raw (readSettingsFrame raw) := by
  unfold readSettingsFrame
  split
  · next stream => exact LayoutError.settingsStream type stream
  · next stream =>
    split
    · next ack =>
      split
      · next payload => exact LayoutError.settingsAckSize type ack payload
      · next payload =>
        exact IsFrame.settingsAck type (by omega) ack (Classical.not_not.1 payload)
    · next noAck =>
      split
      · next size => exact LayoutError.settingsSize type size
      · next size =>
        exact IsFrame.settings type (by omega) (by simpa using noAck)
          (areSettings_iff.2 ⟨by omega, rfl⟩)

theorem readPushPromise_agrees {raw : RawFrame} (type : raw.type = 0x05) :
    Agrees raw (readPushPromise raw) := by
  unfold readPushPromise
  split
  · next stream => exact LayoutError.pushPromiseStream type stream
  · next stream =>
    split
    · next content padding unpadded =>
      split
      · next short =>
        exact LayoutError.pushPromiseSmall type
          (.inr ⟨content, contentOf_of_unpad unpadded, short⟩)
      · next long =>
        have length4 : (content.take 4).length = 4 := by rw [List.length_take]; omega
        have unpadded' := unpadded
        rw [← List.take_append_drop 4 content] at unpadded'
        exact IsFrame.pushPromise type stream (isPadded_iff.2 unpadded')
          (isBit31_iff.2 ⟨length4, rfl⟩)
    · next empty => exact LayoutError.pushPromiseSmall type (.inl (unpad_empty.1 empty))
    · next tooLong =>
      exact LayoutError.pushPromisePadding type (unpad_tooLong.1 tooLong).1
        (unpad_tooLong.1 tooLong).2

theorem readPing_agrees {raw : RawFrame} (type : raw.type = 0x06) :
    Agrees raw (readPing raw) := by
  unfold readPing
  split
  · next stream => exact LayoutError.pingStream type stream
  · next stream =>
    split
    · next size => exact LayoutError.pingSize type size
    · next size => exact IsFrame.ping type (by omega) (by omega)

theorem readGoaway_agrees {raw : RawFrame} (type : raw.type = 0x07) :
    Agrees raw (readGoaway raw) := by
  unfold readGoaway
  split
  · next stream => exact LayoutError.goawayStream type stream
  · next stream =>
    split
    · next small => exact LayoutError.goawaySmall type small
    · next large =>
      have length4 : (raw.payload.take 4).length = 4 := by rw [List.length_take]; omega
      have code4 : ((raw.payload.drop 4).take 4).length = 4 := by
        rw [List.length_take, List.length_drop]; omega
      refine IsFrame.goaway (first := raw.payload.take 4)
        (code := (raw.payload.drop 4).take 4) (debug := raw.payload.drop 8) type (by omega) ?_
        (isBit31_iff.2 ⟨length4, rfl⟩) code4
      rw [List.append_assoc, show raw.payload.drop 8 = (raw.payload.drop 4).drop 4 by
        rw [List.drop_drop], List.take_append_drop, List.take_append_drop]

theorem readWindowUpdate_agrees {raw : RawFrame} (type : raw.type = 0x08) :
    Agrees raw (readWindowUpdate raw) := by
  unfold readWindowUpdate
  split
  · next size => exact LayoutError.windowUpdateSize type size
  · next size =>
    split
    · next zero =>
      exact LayoutError.windowUpdateZero (reserved := (readBit31 raw.payload).1) type
        (isBit31_iff.2 ⟨by omega, Prod.ext rfl zero⟩)
    · next positive =>
      exact IsFrame.windowUpdate (reserved := (readBit31 raw.payload).1) type
        (isBit31_iff.2 ⟨by omega, rfl⟩) positive

theorem readContinuation_agrees {raw : RawFrame} (type : raw.type = 0x09) :
    Agrees raw (readContinuation raw) := by
  unfold readContinuation
  split
  · next stream => exact LayoutError.continuationStream type stream
  · next stream => exact IsFrame.continuation type stream

theorem readFrame_agrees (raw : RawFrame) : Agrees raw (readFrame raw) := by
  unfold readFrame
  split
  · next type => exact readData_agrees type
  split
  · next type => exact readHeaders_agrees type
  split
  · next type => exact readPriorityFrame_agrees type
  split
  · next type => exact readRstStream_agrees type
  split
  · next type => exact readSettingsFrame_agrees type
  split
  · next type => exact readPushPromise_agrees type
  split
  · next type => exact readPing_agrees type
  split
  · next type => exact readGoaway_agrees type
  split
  · next type => exact readWindowUpdate_agrees type
  split
  · next type => exact readContinuation_agrees type
  · exact IsFrame.unknown (by omega)

theorem isFrame_of_readFrame {raw : RawFrame} {frame : Frame} (h : readFrame raw = .ok frame) :
    IsFrame raw frame := by
  have agrees := readFrame_agrees raw
  rw [h] at agrees
  exact agrees

/-- An error that `readFrame` gives is one of the rules of `LayoutError`. -/
theorem layoutError_of_readFrame {raw : RawFrame} {error : Error}
    (h : readFrame raw = .error error) : LayoutError raw error := by
  have agrees := readFrame_agrees raw
  rw [h] at agrees
  exact agrees

theorem readFrame_of_isFrame {raw : RawFrame} {frame : Frame} (h : IsFrame raw frame) :
    readFrame raw = .ok frame := by
  cases h with
  | data type stream padded =>
    simp [readFrame, readData, type, stream, isPadded_iff.1 padded]
  | headers type stream padded content =>
    cases hasPriority : raw.has Flag.priority with
    | true =>
      rw [hasPriority] at content
      obtain ⟨long, rfl, rfl⟩ := isHeadersContent_priority.1 content
      simp [readFrame, readHeaders, type, stream, isPadded_iff.1 padded, hasPriority]
      omega
    | false =>
      rw [hasPriority] at content
      obtain ⟨rfl, rfl⟩ := isHeadersContent_plain.1 content
      simp [readFrame, readHeaders, type, stream, isPadded_iff.1 padded, hasPriority]
  | priority type stream isPriority =>
    obtain ⟨length5, rfl⟩ := isPriority_iff.1 isPriority
    simp [readFrame, readPriorityFrame, type, stream, length5]
  | rstStream type stream length4 =>
    simp [readFrame, readRstStream, type, stream, length4]
  | settings type stream noAck areSettings =>
    obtain ⟨multiple, rfl⟩ := areSettings_iff.1 areSettings
    simp [readFrame, readSettingsFrame, type, stream, noAck, multiple]
  | settingsAck type stream ack empty =>
    simp [readFrame, readSettingsFrame, type, stream, ack, empty]
  | @pushPromise first fragment reserved promised padding type stream padded bit31 =>
    obtain ⟨length4, read⟩ := isBit31_iff.1 bit31
    simp [readFrame, readPushPromise, type, stream, isPadded_iff.1 padded, List.take_left' length4,
      List.drop_left' length4, read]
    omega
  | ping type stream length8 =>
    simp [readFrame, readPing, type, stream, length8]
  | @goaway first code debug reserved lastStream type stream payload bit31 length4 =>
    obtain ⟨firstLength, read⟩ := isBit31_iff.1 bit31
    obtain ⟨a, b, c, d, rfl⟩ := length_four firstLength
    obtain ⟨e, f, g, h, rfl⟩ := length_four length4
    simp [readFrame, readGoaway, type, stream, payload, read]
  | windowUpdate type bit31 positive =>
    obtain ⟨length4, read⟩ := isBit31_iff.1 bit31
    simp [readFrame, readWindowUpdate, type, length4, read, positive]
  | continuation type stream =>
    simp [readFrame, readContinuation, type, stream]
  | unknown type =>
    have : raw.type ≠ 0 ∧ raw.type ≠ 1 ∧ raw.type ≠ 2 ∧ raw.type ≠ 3 ∧ raw.type ≠ 4 ∧
        raw.type ≠ 5 ∧ raw.type ≠ 6 ∧ raw.type ≠ 7 ∧ raw.type ≠ 8 ∧ raw.type ≠ 9 := by omega
    simp [readFrame, this]

/-- A raw frame is a frame exactly if `readFrame` gives it. -/
theorem isFrame_iff {raw : RawFrame} {frame : Frame} :
    IsFrame raw frame ↔ readFrame raw = .ok frame :=
  ⟨readFrame_of_isFrame, isFrame_of_readFrame⟩

/-- A raw frame is at most one frame. -/
theorem IsFrame.unique {raw : RawFrame} {frame frame' : Frame} (h : IsFrame raw frame)
    (h' : IsFrame raw frame') : frame = frame' := by
  have same := (readFrame_of_isFrame h).symm.trans (readFrame_of_isFrame h')
  cases same
  rfl

theorem ite_eq_ok {c : Prop} [Decidable c] {x y : Except Error Frame} {frame : Frame} :
    (if c then x else y) = .ok frame ↔ (c ∧ x = .ok frame) ∨ (¬ c ∧ y = .ok frame) := by
  split <;> simp_all

/-- A frame has no error of layout. -/
theorem LayoutError.not_isFrame {raw : RawFrame} {error : Error} {frame : Frame}
    (h : LayoutError raw error) (isFrame : IsFrame raw frame) : False := by
  have ok := readFrame_of_isFrame isFrame
  cases h with
  | dataStream type stream => simp [readFrame, readData, type, stream] at ok
  | dataPadding type padded long =>
    have tooLong := unpad_tooLong.2 ⟨padded, long⟩
    simp [readFrame, readData, type, tooLong] at ok
  | dataEmpty type padded empty =>
    have isEmpty := unpad_empty.2 ⟨padded, empty⟩
    simp [readFrame, readData, type, isEmpty, ite_eq_ok] at ok
  | headersStream type stream => simp [readFrame, readHeaders, type, stream] at ok
  | headersPadding type padded long =>
    have tooLong := unpad_tooLong.2 ⟨padded, long⟩
    simp [readFrame, readHeaders, type, tooLong] at ok
  | headersSmall type small =>
    rcases small with empty | ⟨hasPriority, content, isContent, short⟩
    · have isEmpty := unpad_empty.2 empty
      simp [readFrame, readHeaders, type, isEmpty, ite_eq_ok] at ok
    · obtain ⟨padding, unpadded⟩ := unpad_of_contentOf isContent
      simp [readFrame, readHeaders, type, unpadded, hasPriority, short, ite_eq_ok] at ok
  | priorityStream type stream => simp [readFrame, readPriorityFrame, type, stream] at ok
  | prioritySize type size => simp [readFrame, readPriorityFrame, type, size, ite_eq_ok] at ok
  | rstStreamStream type stream => simp [readFrame, readRstStream, type, stream] at ok
  | rstStreamSize type size => simp [readFrame, readRstStream, type, size, ite_eq_ok] at ok
  | settingsStream type stream => simp [readFrame, readSettingsFrame, type, stream] at ok
  | settingsAckSize type ack payload =>
    simp [readFrame, readSettingsFrame, type, ack, payload, ite_eq_ok] at ok
  | settingsSize type size =>
    have payload : raw.payload ≠ [] := fun empty => by rw [empty] at size; simp at size
    simp [readFrame, readSettingsFrame, type, size, payload, ite_eq_ok] at ok
  | pushPromiseStream type stream => simp [readFrame, readPushPromise, type, stream] at ok
  | pushPromisePadding type padded long =>
    have tooLong := unpad_tooLong.2 ⟨padded, long⟩
    simp [readFrame, readPushPromise, type, tooLong] at ok
  | pushPromiseSmall type small =>
    rcases small with empty | ⟨content, isContent, short⟩
    · have isEmpty := unpad_empty.2 empty
      simp [readFrame, readPushPromise, type, isEmpty, ite_eq_ok] at ok
    · obtain ⟨padding, unpadded⟩ := unpad_of_contentOf isContent
      simp [readFrame, readPushPromise, type, unpadded, short, ite_eq_ok] at ok
  | pingStream type stream => simp [readFrame, readPing, type, stream] at ok
  | pingSize type size => simp [readFrame, readPing, type, size, ite_eq_ok] at ok
  | goawayStream type stream => simp [readFrame, readGoaway, type, stream] at ok
  | goawaySmall type small => simp [readFrame, readGoaway, type, small, ite_eq_ok] at ok
  | windowUpdateSize type size => simp [readFrame, readWindowUpdate, type, size] at ok
  | windowUpdateZero type bit31 =>
    obtain ⟨length4, read⟩ := isBit31_iff.1 bit31
    simp [readFrame, readWindowUpdate, type, length4, read] at ok
  | continuationStream type stream => simp [readFrame, readContinuation, type, stream] at ok

/-- A raw frame is a frame or has an error of layout, and not both: the rules of `LayoutError` are
all the ways in which a frame can be wrong by itself. -/
theorem layoutError_iff (raw : RawFrame) :
    (∃ error, LayoutError raw error) ↔ ¬ ∃ frame, IsFrame raw frame := by
  constructor
  · rintro ⟨error, h⟩ ⟨frame, isFrame⟩
    exact h.not_isFrame isFrame
  · intro noFrame
    cases read : readFrame raw with
    | ok frame => exact absurd ⟨frame, isFrame_of_readFrame read⟩ noFrame
    | error error => exact ⟨error, layoutError_of_readFrame read⟩

/-! ## What a sender writes -/

theorem toUint_length (size n : Nat) : (toUint size n).length = size := by
  induction size with
  | zero => rfl
  | succ size ih => simp [toUint, ih]

theorem uint_toUint (size n : Nat) : uint (toUint size n) = n % 256 ^ size := by
  induction size with
  | zero => simp [toUint, uint, Nat.mod_one]
  | succ size ih =>
    rw [toUint, uint_cons, toUint_length, ih, BitVec.toNat_ofNat,
      Nat.mod_pow_succ (x := n) (b := 256) (k := size), Nat.add_comm, Nat.mul_comm]

theorem uint_toUint_of_lt {size n : Nat} (small : n < 256 ^ size) : uint (toUint size n) = n := by
  rw [uint_toUint, Nat.mod_eq_of_lt small]

theorem isBit31_toUint (bit : Bool) {value : Nat} (small : value < 2 ^ 31) :
    IsBit31 (toUint 4 (bit.toNat * 2 ^ 31 + value)) bit value :=
  ⟨toUint_length 4 _, uint_toUint_of_lt (by cases bit <;> simp <;> omega), small⟩

theorem isBit31_toUint_false {value : Nat} (small : value < 2 ^ 31) :
    IsBit31 (toUint 4 value) false value := by
  have h := isBit31_toUint false small
  simpa using h

theorem writeFrame_length (type : Nat) (flags : List (Byte × Bool)) (stream : Nat)
    (payload : Bytes) : (writeFrame type flags stream payload).length = 9 + payload.length := by
  simp [writeFrame, toUint_length]
  omega

theorem isRawFrame_writeFrame {type stream : Nat} (flags : List (Byte × Bool)) {payload : Bytes}
    (isType : type < 256) (isStream : stream < 2 ^ 31) (small : payload.length < 2 ^ 24) :
    IsRawFrame (writeFrame type flags stream payload)
      ⟨type, flagsOctet flags, false, stream, payload⟩ := by
  have h := IsRawFrame.frame (type := BitVec.ofNat 8 type) (flags := flagsOctet flags)
    (payload := payload) (toUint_length 3 payload.length)
    (uint_toUint_of_lt (by simpa using small)) (isBit31_toUint_false isStream)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt isType] at h
  exact h

theorem areSettings_encode : ∀ list : List (Nat × Nat),
    (∀ setting ∈ list, setting.1 < 2 ^ 16 ∧ setting.2 < 2 ^ 32) →
    AreSettings (list.flatMap fun (identifier, value) => toUint 2 identifier ++ toUint 4 value) list
  | [], _ => .nil
  | (identifier, value) :: rest, small => by
    have first := small (identifier, value) (List.mem_cons_self)
    have more := areSettings_encode rest fun setting h => small setting (List.mem_cons_of_mem _ h)
    have h := AreSettings.cons (toUint_length 2 identifier) (toUint_length 4 value) more
    rw [uint_toUint_of_lt (by simpa using first.1), uint_toUint_of_lt (by simpa using first.2)] at h
    simpa [List.flatMap_cons] using h

theorem isPadded_withPadding (content : Bytes) {padding : Option Bytes}
    (zero : ZeroPadding padding) :
    IsPadded padding.isSome (withPadding content padding) content padding := by
  cases padding with
  | none => exact .plain
  | some padding =>
    exact .padded (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt zero.1)

/-- What a sender writes is a raw frame, and the frame that it wrote. -/
theorem isFrame_encode {frame : Frame} (sendable : frame.Sendable)
    (small : frame.payloadLength < 2 ^ 24) :
    ∃ raw, IsRawFrame frame.encode raw ∧ IsFrame raw frame := by
  unfold Frame.payloadLength at small
  cases frame with
  | data stream endStream content padding =>
    obtain ⟨nonzero, isStream, zero⟩ := sendable
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) isStream (by omega), ?_⟩
    have h := IsFrame.data (raw := ⟨0x00, flagsOctet [(Flag.endStream, endStream),
      (Flag.padded, padding.isSome)], false, stream, withPadding content padding⟩) rfl nonzero
      (data := content) (padding := padding)
    have flags : ∀ a b : Bool,
        decide (flagsOctet [(Flag.endStream, a), (Flag.padded, b)] &&& Flag.padded ≠ 0) = b ∧
        decide (flagsOctet [(Flag.endStream, a), (Flag.padded, b)] &&& Flag.endStream ≠ 0) = a := by
      decide
    simp only [RawFrame.has, (flags endStream padding.isSome).1,
      (flags endStream padding.isSome).2] at h
    exact h (isPadded_withPadding content zero)
  | headers stream endStream endHeaders prio fragment padding =>
    obtain ⟨nonzero, isStream, zero, dependency⟩ := sendable
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) isStream (by omega), ?_⟩
    have h := IsFrame.headers (raw := ⟨0x01, flagsOctet [(Flag.endStream, endStream),
      (Flag.endHeaders, endHeaders), (Flag.padded, padding.isSome),
      (Flag.priority, prio.isSome)], false, stream,
      withPadding ((prio.map Priority.encode).getD [] ++ fragment) padding⟩) rfl nonzero
      (content := (prio.map Priority.encode).getD [] ++ fragment) (fragment := fragment)
      (priority := prio) (padding := padding)
    have flags : ∀ a b c d : Bool,
        let octet := flagsOctet [(Flag.endStream, a), (Flag.endHeaders, b), (Flag.padded, c),
          (Flag.priority, d)]
        decide (octet &&& Flag.endStream ≠ 0) = a ∧ decide (octet &&& Flag.endHeaders ≠ 0) = b ∧
        decide (octet &&& Flag.padded ≠ 0) = c ∧ decide (octet &&& Flag.priority ≠ 0) = d := by
      decide
    obtain ⟨f1, f2, f3, f4⟩ := flags endStream endHeaders padding.isSome prio.isSome
    simp only [RawFrame.has, f1, f2, f3, f4] at h
    refine h (isPadded_withPadding _ zero) ?_
    cases prio with
    | none => exact .plain
    | some prio =>
      exact .priority (.priority (isBit31_toUint _ (dependency prio rfl)))
  | priority stream prio =>
    obtain ⟨nonzero, isStream, dependency⟩ := sendable
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) isStream (by omega), ?_⟩
    exact IsFrame.priority (raw := ⟨0x02, _, false, stream, prio.encode⟩) rfl nonzero
      (.priority (isBit31_toUint _ dependency))
  | rstStream stream code =>
    obtain ⟨nonzero, isStream, isCode⟩ := sendable
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) isStream (by omega), ?_⟩
    have h := IsFrame.rstStream (raw := ⟨0x03, flagsOctet [], false, stream, toUint 4 code⟩) rfl
      nonzero (toUint_length 4 code)
    dsimp only at h
    rw [uint_toUint_of_lt (by simpa using isCode)] at h
    exact h
  | settings list =>
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) (by decide) (by omega), ?_⟩
    have noAck : decide (flagsOctet [] &&& Flag.ack ≠ 0) = false := by decide
    exact IsFrame.settings (raw := ⟨0x04, flagsOctet [], false, 0, _⟩) rfl rfl noAck
      (areSettings_encode list sendable)
  | settingsAck =>
    refine ⟨_, isRawFrame_writeFrame _ (by decide) (by decide) (by decide), ?_⟩
    exact IsFrame.settingsAck (raw := ⟨0x04, flagsOctet [(Flag.ack, true)], false, 0, []⟩) rfl rfl
      (by decide) rfl
  | pushPromise stream endHeaders promised fragment padding =>
    obtain ⟨nonzero, isStream, isPromised, zero⟩ := sendable
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) isStream (by omega), ?_⟩
    have h := IsFrame.pushPromise (raw := ⟨0x05, flagsOctet [(Flag.endHeaders, endHeaders),
      (Flag.padded, padding.isSome)], false, stream,
      withPadding (toUint 4 promised ++ fragment) padding⟩) rfl nonzero
      (first := toUint 4 promised) (fragment := fragment) (padding := padding) (reserved := false)
      (promised := promised)
    have flags : ∀ a b : Bool,
        let octet := flagsOctet [(Flag.endHeaders, a), (Flag.padded, b)]
        decide (octet &&& Flag.padded ≠ 0) = b ∧ decide (octet &&& Flag.endHeaders ≠ 0) = a := by
      decide
    simp only [RawFrame.has, (flags endHeaders padding.isSome).1,
      (flags endHeaders padding.isSome).2] at h
    exact h (isPadded_withPadding _ zero) (isBit31_toUint_false isPromised)
  | ping ack octets =>
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) (by decide) (by omega), ?_⟩
    have h := IsFrame.ping (raw := ⟨0x06, flagsOctet [(Flag.ack, ack)], false, 0, octets⟩) rfl rfl
      sendable
    have flag : ∀ a : Bool, decide (flagsOctet [(Flag.ack, a)] &&& Flag.ack ≠ 0) = a := by decide
    simp only [RawFrame.has, flag] at h
    exact h
  | goaway lastStream code debug =>
    obtain ⟨isLast, isCode⟩ := sendable
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) (by decide) (by omega), ?_⟩
    have h := IsFrame.goaway (raw := ⟨0x07, flagsOctet [], false, 0,
      toUint 4 lastStream ++ toUint 4 code ++ debug⟩) (first := toUint 4 lastStream)
      (code := toUint 4 code) (debug := debug) rfl rfl rfl (isBit31_toUint_false isLast)
      (toUint_length 4 code)
    rw [uint_toUint_of_lt (by simpa using isCode)] at h
    exact h
  | windowUpdate stream increment =>
    obtain ⟨isStream, positive, isIncrement⟩ := sendable
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) isStream (by omega), ?_⟩
    exact IsFrame.windowUpdate (raw := ⟨0x08, flagsOctet [], false, stream, toUint 4 increment⟩)
      rfl (isBit31_toUint_false isIncrement) positive
  | continuation stream endHeaders fragment =>
    obtain ⟨nonzero, isStream⟩ := sendable
    rw [Frame.encode, writeFrame_length] at small
    refine ⟨_, isRawFrame_writeFrame _ (by decide) isStream (by omega), ?_⟩
    have h := IsFrame.continuation (raw := ⟨0x09, flagsOctet [(Flag.endHeaders, endHeaders)],
      false, stream, fragment⟩) rfl nonzero
    have flag : ∀ a : Bool,
        decide (flagsOctet [(Flag.endHeaders, a)] &&& Flag.endHeaders ≠ 0) = a := by decide
    simp only [RawFrame.has, flag] at h
    exact h
  | unknown type stream payload => exact sendable.elim

/-- What a sender writes is read back as the frame that it wrote, whatever follows it. -/
theorem read_encode {frame : Frame} (sendable : frame.Sendable)
    (small : frame.payloadLength < 2 ^ 24) (rest : Bytes) :
    read (frame.encode ++ rest) = some (.ok frame, rest) := by
  obtain ⟨raw, isRaw, isFrame⟩ := isFrame_encode sendable small
  simp [read, readRaw_of_isRawFrame isRaw rest, readFrame_of_isFrame isFrame]

end Wandler.H2
