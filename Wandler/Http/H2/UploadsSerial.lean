/-
What a server keeps of a connection of HTTP/2 (`Serial`), when a handler gets a request before its body
has arrived (`h2upload.go`).

* `Serial.Agrees.handArriving`: the handler gets the request. The stream is then as one whose request has
  arrived, which is the stand-in (`standIn`).
* `Serial.Agrees.takeBack`: the server takes the request back, to refuse it or to reset the stream.
* `Serial.Agrees.sendStreamWindowPart`: the server lets the client send a part of what it has read again.
-/
module

public import Wandler.Http.H2.SerialSend
public import Wandler.Http.H2.UploadsHeard

@[expose] public section

namespace Wandler.H2

variable {Table : Type}

/-- What is known of the request on a stream that the server keeps changes, and nothing else. -/
theorem Serial.Agrees.setRequest {state : State Table} {serial : Serial Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {request : RequestState} {progress : Progress}
    (right : progress.Agrees
      { state with client := state.client.setRequest kept.stream request } kept.stream) :
    (serial.keep (front ++ { kept with progress } :: back)).Agrees
      { state with client := state.client.setRequest kept.stream request } := by
  have was := agrees.at isAt
  exact agrees.update isAt rfl { agrees.toAgreesWithout with } rfl
    ⟨Nat.le_refl _, fun other ne => ite_eq_right ne, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun _ isEarly => isEarly⟩
    ⟨was.opened, was.credit, was.sent, was.granted, right, was.early⟩

/-- A handler gets a request whose body arrives. -/
theorem Serial.Agrees.handArriving {state : State Table} {serial : Serial Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {fields : List Field} {content : Bytes}
    (isReceiving : kept.progress = .receiving fields content) (method : Bytes) (tag : Nat) :
    (serial.keep
        (front ++ { kept with progress := .handling (standIn kept.stream method tag) } :: back)).Agrees
      { state with client := state.client.setRequest kept.stream (.ended method) } := by
  have progress := (agrees.at isAt).progress
  rw [isReceiving] at progress
  exact agrees.setRequest isAt ⟨ite_eq_left rfl, progress.2⟩

/-- The server takes a request back from its handler, of which nothing has answered yet. -/
theorem Serial.Agrees.takeBack {state : State Table} {serial : Serial Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {request : Request}
    (isHandling : kept.progress = .handling request) (fields : List Field) (content : Bytes) :
    (serial.keep (front ++ { kept with progress := .receiving fields content } :: back)).Agrees
      { state with client := state.client.setRequest kept.stream (.started fields content) } := by
  have progress := (agrees.at isAt).progress
  rw [isHandling] at progress
  exact agrees.setRequest isAt ⟨ite_eq_left rfl, progress.2⟩

/-- 6.9: the server lets the client send a part of what it has read on a stream again. -/
theorem Serial.Agrees.sendStreamWindowPart {hpack : Compression} {state : State hpack.Table}
    {serial : Serial hpack.Table} {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {increment : Nat}
    (isIncrement : increment ≠ 0 ∧ increment < 2 ^ 31) (read : increment ≤ kept.consumed) :
    ∃ server, MaySendAll hpack state (Frame.windowUpdate kept.stream increment).encode server [] ∧
      (serial.keep (front ++ { kept with consumed := kept.consumed - increment } :: back)).Agrees
        { state with server } := by
  have right := agrees.at isAt
  have granted := right.granted
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have small := Nat.lt_of_le_of_lt (agrees.stream_le mem) agrees.bounds.1
  refine ⟨_, .one (agrees.encodes rfl ⟨small, isIncrement⟩ ?_)
    (.windowUpdate agrees.greeted (.inr right.opened) ?_), ?_⟩
  · simp [Frame.payloadLength, Frame.encode, writeFrame_length, toUint_length]
  · show ((65535 : Nat) + state.server.granted kept.stream + increment : Int) ≤
      (2 ^ 31 - 1 : Nat) + _
    omega
  · refine agrees.update isAt rfl ?_ rfl
      (elsewhere_server (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => id)
        fun other ne => by simp [ne])
      ⟨right.opened, right.credit, right.sent, by simp only [↓reduceIte]; omega, right.progress,
        right.early⟩
    exact
      { agrees.toAgreesWithout with
        ungranted := fun other (above : serial.last < other) => by
          have ne : other ≠ kept.stream := by have := agrees.stream_le mem; omega
          simpa [ne] using agrees.ungranted other above
        window := agrees.window
        granted := by
          have := agrees.granted
          simpa [right.ne_zero.symm] using this }

end Wandler.H2
