package json

import "github.com/iasakura/wandler"

// Body returns the value of the body of r. It returns false if the body is not a JSON text that Parse
// accepts, or if r does not say that it is one: with one Content-Type header, application/json. A page
// of another site can make a browser send a request with a form or plain text, and the cookies of the
// user, without asking the server first; not with this type.
func Body(r *wandler.Request) (Value, bool) {
	if !r.HasType("application/json") {
		return Value{}, false
	}
	return Parse(r.Body)
}

// Respond answers with the status and v. A handler calls it once, and may add other headers to w.
func Respond(w *wandler.ResponseWriter, status uint64, v Value) {
	w.WriteHeader(status)
	w.AddHeader("Content-Type", "application/json")
	w.Write(v.Encode())
}

// RespondError answers with the status and {"error": message}.
func RespondError(w *wandler.ResponseWriter, status uint64, message string) {
	Respond(w, status, Object([]Member{{Name: "error", Value: String(message)}}))
}

// RespondHealth answers GET /health, with which a load balancer asks whether to send requests here: with 200 and
// {"healthy": true}, or with 503 after health.Stop.
func RespondHealth(w *wandler.ResponseWriter, health *wandler.Health) {
	if !health.Serving() {
		RespondError(w, 503, "try again")
		return
	}
	Respond(w, 200, Object([]Member{{Name: "healthy", Value: Bool(true)}}))
}
