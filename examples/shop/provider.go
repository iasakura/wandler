package shop

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/json"
)

// A Provider is the payment provider of a shop: a server with an HTTP API. To charge an order, the shop sends
//
//	PUT /charges/TENANT/KEY HTTP/1.1
//	Host: ADDRESS
//	Authorization: Bearer PROVIDER_KEY
//	Content-Type: application/json
//
//	{"amount":"AMOUNT"}
//
// and the provider answers with the status 200 or 201 and a JSON object whose member "state" is "paid" or
// "declined":
//
//	{"id":"ch_17","amount":"AMOUNT","state":"paid"}
//
// What other members the object has does not matter. Any other response is no answer for the shop, and the order
// waits: one with another status, one that was cut off, or one whose object has a name twice.
//
// The provider must charge the order KEY of TENANT once at most, and answer the same whenever it is asked about it
// again. The shop asks again after a crash or without an answer, and wandler.Ask may send a PUT a second time by
// itself. The request about an order is the same, byte for byte, each time, unless the Provider has changed.
//
// A tenant may have any name: in the path, TENANT is the name as wandler.PercentEncode writes it. But servers may
// not find the path of a tenant with the name "", "." or "..".
type Provider struct {
	Address string // the TCP address, "host:port"
	TLS     bool   // whether it speaks HTTPS
	Key     string // the secret that says to the provider that the shop asks
}

// ask has the provider charge an order. It returns "paid" or "declined", or "" if there is no answer.
func (p Provider) ask(tenant string, key string, amount string) string {
	answer, ok := wandler.Ask(p.Address, p.question(tenant, key, amount), wandler.AskConfig{TLS: p.TLS})
	if !ok {
		return ""
	}
	if answer.Status != 200 && answer.Status != 201 {
		return ""
	}
	return outcomeOf(answer.Body)
}

// question is the request to charge an order. An amount has digits only, so JSON needs no escapes for it.
func (p Provider) question(tenant string, key string, amount string) *wandler.Request {
	return &wandler.Request{
		Method: "PUT",
		Target: "/charges/" + wandler.PercentEncode(tenant) + "/" + wandler.PercentEncode(key),
		Fields: []wandler.Field{
			{Name: "authorization", Value: "Bearer " + p.Key},
			{Name: "content-type", Value: "application/json"},
		},
		Body: "{\"amount\":\"" + amount + "\"}",
	}
}

// outcomeOf returns what the body of a response says: "paid", "declined", or "" if it is something else.
func outcomeOf(body string) string {
	answer, ok := json.Parse(body)
	if !ok {
		return ""
	}
	state, ok := answer.Get("state").AsString()
	if !ok {
		return ""
	}
	if state == "paid" || state == "declined" {
		return state
	}
	return ""
}
