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
// and the provider answers with the status 200 or 201 and a JSON object that says how the charge is:
//
//	{"state":"paid"}
//	{"state":"declined"}
//
// The object may have no other member. Any other response is no answer for the shop, such as one with another
// status or one that was cut off, and the order waits.
//
// The provider must charge the order KEY of TENANT once at most, and answer the same whenever it is asked about it
// again. The shop asks again after a crash or without an answer, and wandler.Ask may send a PUT a second time by
// itself. The request about an order is the same, byte for byte, each time, unless the Provider has changed.
//
// The name of a tenant is sent as it is in the database. So it should have only letters, digits, "-", ".", "_" and
// "~". If a path may not have it, such as a name with a space, the shop asks nobody, and the orders of this tenant
// wait.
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
		Target: "/charges/" + tenant + "/" + key,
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
	members, ok := answer.AsObject()
	if !ok || uint64(len(members)) != 1 {
		return ""
	}
	member := members[0]
	if member.Name != "state" {
		return ""
	}
	state, ok := member.Value.AsString()
	if !ok {
		return ""
	}
	if state == "paid" || state == "declined" {
		return state
	}
	return ""
}
