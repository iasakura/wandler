/-
# Examples for the words of the theorems about examples/relay

The theorems of `Wandler/Examples/RelayGuarantees.lean` are about items that were handed in, clients that were
told that an item is delivered, and connections on which the other server took an item. Here each of these
words holds of messages as they are on the network:

* `exampleNetwork` is what one client sent to `cmd/relay`, and what it got back. It handed in the item `a`
  with the value `red` (`example_handed`), and was told that it is delivered (`example_told`).
* `exampleExchange` is what was sent and received on one connection to the other server. The item went there
  whole, and the other server took it (`example_taken`). `example_delivery` shows the bytes of a delivery.

What is not shown: that these two belong to one execution of the program, or to one run of the model. So this
file says that the words of the theorems can hold, each alone, and not that their hypotheses hold together
in some execution.
-/
module

public import Wandler.App.Example
public import Wandler.Examples.RelayGuarantees

@[expose] public section

noncomputable section

namespace Wandler.Relay

open Perennial

/-- The client hands in `red` as the item `a`, and later asks how far it is. -/
def exampleNetwork : List NetEvent :=
  [ .accept exampleConn,
    .recv exampleConn (message
      ["PUT /items/a HTTP/1.1", "Host: relay.test", "Content-Type: application/json", "Content-Length: 16"]
      r#"{"value": "red"}"#),
    .send exampleConn (message
      ["HTTP/1.1 202 ", "Content-Length: 20", "Date: Sat, 02 Jan 2027 04:33:11 GMT",
        "content-type: application/json"]
      r#"{"value":"accepted"}"#),
    .recv exampleConn (message ["GET /items/a HTTP/1.1", "Host: relay.test"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 21", "Date: Sat, 02 Jan 2027 04:33:12 GMT",
        "content-type: application/json"]
      r#"{"value":"delivered"}"#) ]

def exampleItem : Item := ⟨ascii "a", ascii "red"⟩

def putRed : Request := sendJson "PUT" "relay.test" "/items/a" "16" r#"{"value": "red"}"#
def getA : Request := getFrom "relay.test" "/items/a"
def saysAccepted : Response := { jsonAnswer r#"{"value":"accepted"}"# with status := 202 }
def saysDelivered : Response := jsonAnswer r#"{"value":"delivered"}"#

/-- The same as requests and responses. -/
theorem example_seen : seen exampleNetwork =
    [ .req (nthRequest 0) putRed, .resp (nthRequest 0) saysAccepted,
      .req (nthRequest 1) getA, .resp (nthRequest 1) saysDelivered ] := by
  decide +kernel

theorem putRed_isPut : IsPut putRed exampleItem := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide +kernel

theorem getA_isGet : IsGet getA (ascii "a") := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- The client handed in the item. -/
theorem example_handed : HandedIn (seen exampleNetwork) exampleItem := by
  rw [example_seen]
  exact ⟨nthRequest 0, putRed, by simp, putRed_isPut⟩

/-- The client was told that the item is delivered. -/
theorem example_told : ToldDelivered (seen exampleNetwork) (ascii "a") := by
  rw [example_seen]
  refine ⟨nthRequest 1, getA, saysDelivered, by simp, getA_isGet, by simp, rfl, ?_⟩
  have same : saysDelivered.body = (Response.json 200 (valueJson (ascii "delivered"))).body := by
    decide +kernel
  unfold Says
  rw [same]
  refine Response.json_read (depth := Json.maxDepth) ?_
  show (valueJson _).WellFormed (127 + 1)
  json_wellFormed [valueJson]

/-- The server that the example delivers to. -/
def exampleTarget : Bytes := ascii "hooks.test:80"

/-- What a delivery of the item sends. -/
theorem example_delivery : (delivery exampleTarget exampleItem).message =
    message ["POST /items/a HTTP/1.1", "host: hooks.test:80", "content-length: 3"] "red" := by
  unfold delivery httpCall Request.asSent
  rw [show (question exampleItem).body.length = 3 by decide]
  simp only [ofNat_literal]
  decide +kernel

/-- One connection to the other server: the delivery, and the answer 200. -/
def exampleExchange : Exchange where
  address := exampleTarget
  sent := message ["POST /items/a HTTP/1.1", "host: hooks.test:80", "content-length: 3"] "red"
  received := message ["HTTP/1.1 200 OK", "Content-Length: 0"]

/-- On this connection the other server took the item. -/
theorem example_taken : Taken exampleTarget exampleExchange exampleItem := by
  refine ⟨rfl, example_delivery.symm, ?_⟩
  have read : (readAnswer (ascii "POST") exampleExchange.received).map (·.status) = some 200 := by
    decide +kernel
  obtain ⟨response, isResponse, status⟩ := Option.map_eq_some_iff.1 read
  exact ⟨response, isResponse, status⟩

end Wandler.Relay
