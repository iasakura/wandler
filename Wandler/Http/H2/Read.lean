/-
Reading HTTP/2 frames, as functions: what a server computes from the octets that it has received.

`Wandler/Http/H2/Frame.lean` says what a frame is, as relations to be read next to the RFC. The
functions here compute them. That they agree is proved in `Wandler/Http/H2/FrameFacts.lean`, so
nobody has to review this file to know what a frame is.
-/
module

public import Wandler.Http.H2.Frame

@[expose] public section

namespace Wandler.H2

deriving instance DecidableEq for Except

/-- The bit and the number of `IsBit31`. -/
def readBit31 (octets : Bytes) : Bool × Nat := (decide (2 ^ 31 ≤ uint octets), uint octets % 2 ^ 31)

/-- The frame that a stream of octets starts with, and what follows it. `none` while octets of the
frame are missing. -/
def readRaw (octets : Bytes) : Option (RawFrame × Bytes) :=
  match octets with
  | l0 :: l1 :: l2 :: type :: flags :: i0 :: i1 :: i2 :: i3 :: rest =>
    if rest.length < uint [l0, l1, l2] then none
    else
      some (⟨type.toNat, flags, (readBit31 [i0, i1, i2, i3]).1, (readBit31 [i0, i1, i2, i3]).2,
        rest.take (uint [l0, l1, l2])⟩, rest.drop (uint [l0, l1, l2]))
  | _ => none

/-- What a payload with padding holds. -/
inductive Unpadded where
  | content (content : Bytes) (padding : Option Bytes)
  /-- The octet with the length of the padding is missing. -/
  | empty
  /-- The padding is longer than what follows that octet. -/
  | tooLong

def unpad (padded : Bool) (payload : Bytes) : Unpadded :=
  if padded then
    match payload with
    | [] => .empty
    | length :: rest =>
      if length.toNat ≤ rest.length then
        .content (rest.take (rest.length - length.toNat))
          (some (rest.drop (rest.length - length.toNat)))
      else .tooLong
  else .content payload none

def readPriority (octets : Bytes) : Priority :=
  ⟨(readBit31 (octets.take 4)).1, (readBit31 (octets.take 4)).2, octets.getD 4 0⟩

def readSettings : Bytes → List (Nat × Nat)
  | i0 :: i1 :: v0 :: v1 :: v2 :: v3 :: rest =>
    (uint [i0, i1], uint [v0, v1, v2, v3]) :: readSettings rest
  | _ => []

/-- 6.1: DATA. -/
def readData (raw : RawFrame) : Except Error Frame :=
  if raw.stream = 0 then .error (.connection .protocolError)
  else match unpad (raw.has Flag.padded) raw.payload with
    | .content content padding => .ok (.data raw.stream (raw.has Flag.endStream) content padding)
    | .empty => .error (.stream raw.stream .frameSizeError)
    | .tooLong => .error (.connection .protocolError)

/-- 6.2: HEADERS. -/
def readHeaders (raw : RawFrame) : Except Error Frame :=
  if raw.stream = 0 then .error (.connection .protocolError)
  else match unpad (raw.has Flag.padded) raw.payload with
    | .content content padding =>
      if raw.has Flag.priority then
        if content.length < 5 then .error (.connection .frameSizeError)
        else .ok (.headers raw.stream (raw.has Flag.endStream) (raw.has Flag.endHeaders)
          (some (readPriority content)) (content.drop 5) padding)
      else .ok (.headers raw.stream (raw.has Flag.endStream) (raw.has Flag.endHeaders)
        none content padding)
    | .empty => .error (.connection .frameSizeError)
    | .tooLong => .error (.connection .protocolError)

/-- 6.3: PRIORITY. -/
def readPriorityFrame (raw : RawFrame) : Except Error Frame :=
  if raw.stream = 0 then .error (.connection .protocolError)
  else if raw.payload.length ≠ 5 then .error (.stream raw.stream .frameSizeError)
  else .ok (.priority raw.stream (readPriority raw.payload))

/-- 6.4: RST_STREAM. -/
def readRstStream (raw : RawFrame) : Except Error Frame :=
  if raw.stream = 0 then .error (.connection .protocolError)
  else if raw.payload.length ≠ 4 then .error (.connection .frameSizeError)
  else .ok (.rstStream raw.stream (uint raw.payload))

/-- 6.5: SETTINGS. -/
def readSettingsFrame (raw : RawFrame) : Except Error Frame :=
  if raw.stream ≠ 0 then .error (.connection .protocolError)
  else if raw.has Flag.ack then
    if raw.payload ≠ [] then .error (.connection .frameSizeError) else .ok .settingsAck
  else if raw.payload.length % 6 ≠ 0 then .error (.connection .frameSizeError)
  else .ok (.settings (readSettings raw.payload))

/-- 6.6: PUSH_PROMISE. -/
def readPushPromise (raw : RawFrame) : Except Error Frame :=
  if raw.stream = 0 then .error (.connection .protocolError)
  else match unpad (raw.has Flag.padded) raw.payload with
    | .content content padding =>
      if content.length < 4 then .error (.connection .frameSizeError)
      else .ok (.pushPromise raw.stream (raw.has Flag.endHeaders)
        (readBit31 (content.take 4)).2 (content.drop 4) padding)
    | .empty => .error (.connection .frameSizeError)
    | .tooLong => .error (.connection .protocolError)

/-- 6.7: PING. -/
def readPing (raw : RawFrame) : Except Error Frame :=
  if raw.stream ≠ 0 then .error (.connection .protocolError)
  else if raw.payload.length ≠ 8 then .error (.connection .frameSizeError)
  else .ok (.ping (raw.has Flag.ack) raw.payload)

/-- 6.8: GOAWAY. -/
def readGoaway (raw : RawFrame) : Except Error Frame :=
  if raw.stream ≠ 0 then .error (.connection .protocolError)
  else if raw.payload.length < 8 then .error (.connection .frameSizeError)
  else .ok (.goaway (readBit31 (raw.payload.take 4)).2 (uint ((raw.payload.drop 4).take 4))
    (raw.payload.drop 8))

/-- 6.9: WINDOW_UPDATE. -/
def readWindowUpdate (raw : RawFrame) : Except Error Frame :=
  if raw.payload.length ≠ 4 then .error (.connection .frameSizeError)
  else if (readBit31 raw.payload).2 = 0 then
    .error (if raw.stream = 0 then .connection .protocolError
      else .stream raw.stream .protocolError)
  else .ok (.windowUpdate raw.stream (readBit31 raw.payload).2)

/-- 6.10: CONTINUATION. -/
def readContinuation (raw : RawFrame) : Except Error Frame :=
  if raw.stream = 0 then .error (.connection .protocolError)
  else .ok (.continuation raw.stream (raw.has Flag.endHeaders) raw.payload)

/-- The frame of a raw frame, or the error of its layout. Of several errors, it gives a connection
error before a stream error. -/
def readFrame (raw : RawFrame) : Except Error Frame :=
  if raw.type = 0x00 then readData raw
  else if raw.type = 0x01 then readHeaders raw
  else if raw.type = 0x02 then readPriorityFrame raw
  else if raw.type = 0x03 then readRstStream raw
  else if raw.type = 0x04 then readSettingsFrame raw
  else if raw.type = 0x05 then readPushPromise raw
  else if raw.type = 0x06 then readPing raw
  else if raw.type = 0x07 then readGoaway raw
  else if raw.type = 0x08 then readWindowUpdate raw
  else if raw.type = 0x09 then readContinuation raw
  else .ok (.unknown raw.type raw.stream raw.payload)

/-- The frame at the start of a stream of octets, or the error of its layout, and what follows. -/
def read (octets : Bytes) : Option (Except Error Frame × Bytes) :=
  (readRaw octets).map fun (raw, rest) => (readFrame raw, rest)

end Wandler.H2
