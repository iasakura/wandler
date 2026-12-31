// Package docsdb is the application of examples/docs with all its data in a database: documents
// that users log in to read and share.
//
//	POST /login/NAME      the body is the password; the response sets the cookie "token"
//	POST /logout          revokes the token
//	GET  /docs/DOC        the document, if the user may read it
//	POST /share/DOC       lets the user named in the body read DOC, if the sender may read it
//	POST /unshare/DOC     the reverse
//
// The database is that of package kv. Its tables:
//
//	passwords      NAME     the password of the user NAME
//	contents       DOC      the content of the document DOC
//	readers/DOC    NAME     anything, if the user NAME may read DOC
//	sessions       TOKEN    "+" and the name of the user, or "" after a logout
//
// A request that changes or shows anything does so in one transaction. If the transaction
// fails, the request is denied: the answer to a database that is down is 403.
//
// Its handlers are proved to follow the model in Wandler/Examples/Docs.lean, which is that of
// examples/docs, for any database and source of tokens.
package docsdb

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/kv"
)

// A Server is the application. It is a wandler.Handler. It keeps nothing in memory.
type Server struct {
	newToken func() string
	stop     func()
}

// New makes a server. newToken must return a string of letters, digits and other characters of a
// header field's name. That nobody can guess it is up to newToken: use rand.Text of crypto/rand.
//
// stop is called when the database cannot say whether a transaction was committed. Then the
// server does not know what to answer, so stop must not return: it should end the process.
func New(newToken func() string, stop func()) *Server {
	return &Server{newToken: newToken, stop: stop}
}

// ServeHTTP answers r.
func (s *Server) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	user, isLogin := r.Match("POST", "/login/")
	if isLogin {
		s.login(w, user, r.Body)
		return
	}
	token := r.Cookie("token")
	if token == "" {
		forbid(w)
		return
	}
	if r.Method == "POST" && r.Target == "/logout" {
		s.logout(w, token)
		return
	}
	toRead, isRead := r.Match("GET", "/docs/")
	if isRead {
		s.read(w, token, toRead)
		return
	}
	toShare, isShare := r.Match("POST", "/share/")
	if isShare {
		s.share(w, token, toShare, r.Body)
		return
	}
	toUnshare, isUnshare := r.Match("POST", "/unshare/")
	if isUnshare {
		s.unshare(w, token, toUnshare, r.Body)
		return
	}
	w.WriteHeader(404)
	w.Write("Not Found\n")
}

func forbid(w *wandler.ResponseWriter) {
	w.WriteHeader(403)
	w.Write("Forbidden\n")
}

// commit ends the transaction t and says whether it was committed. If the database cannot say,
// it does not return.
func (s *Server) commit(t uint64) bool {
	outcome := kv.Commit(t)
	if outcome == kv.Unknown {
		s.stop()
	}
	return outcome == kv.Committed
}

func (s *Server) login(w *wandler.ResponseWriter, user string, password string) {
	token := s.newToken()
	t := kv.Begin()
	expected, isUser := kv.Get(t, "passwords", user)
	if !isUser || password != expected {
		kv.Abort(t)
		forbid(w)
		return
	}
	_, isUsed := kv.Get(t, "sessions", token)
	if isUsed {
		kv.Abort(t)
		forbid(w)
		return
	}
	kv.Put(t, "sessions", token, "+"+user)
	if !s.commit(t) {
		forbid(w)
		return
	}
	w.AddHeader("Set-Cookie", "token="+token+"; Path=/; HttpOnly; SameSite=Strict")
	w.Write("Logged in\n")
}

func (s *Server) logout(w *wandler.ResponseWriter, token string) {
	t := kv.Begin()
	session, found := kv.Get(t, "sessions", token)
	if !found || session == "" {
		kv.Abort(t)
		forbid(w)
		return
	}
	kv.Put(t, "sessions", token, "")
	if !s.commit(t) {
		forbid(w)
		return
	}
	w.Write("Logged out\n")
}

// mayRead reads, in the transaction t, whether the user of token may read doc.
func mayRead(t uint64, token string, doc string) bool {
	session, found := kv.Get(t, "sessions", token)
	if !found || session == "" {
		return false
	}
	_, isReader := kv.Get(t, "readers/"+doc, session[1:])
	return isReader
}

func (s *Server) read(w *wandler.ResponseWriter, token string, doc string) {
	t := kv.Begin()
	if !mayRead(t, token, doc) {
		kv.Abort(t)
		forbid(w)
		return
	}
	content, _ := kv.Get(t, "contents", doc)
	if !s.commit(t) {
		forbid(w)
		return
	}
	w.Write(content)
}

func (s *Server) share(w *wandler.ResponseWriter, token string, doc string, user string) {
	t := kv.Begin()
	if !mayRead(t, token, doc) {
		kv.Abort(t)
		forbid(w)
		return
	}
	kv.Put(t, "readers/"+doc, user, "")
	if !s.commit(t) {
		forbid(w)
		return
	}
	w.Write("Shared\n")
}

func (s *Server) unshare(w *wandler.ResponseWriter, token string, doc string, user string) {
	t := kv.Begin()
	if !mayRead(t, token, doc) {
		kv.Abort(t)
		forbid(w)
		return
	}
	kv.Delete(t, "readers/"+doc, user)
	if !s.commit(t) {
		forbid(w)
		return
	}
	w.Write("Unshared\n")
}
