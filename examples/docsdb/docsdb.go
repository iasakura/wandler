// Package docsdb is the application of examples/docs with all its data in a database: documents
// that users log in to read and share.
//
//	POST /login/NAME      the body is the password; the response sets the cookie "token"
//	POST /logout          revokes the token
//	GET  /docs/DOC        the document, if the user may read it
//	POST /share/DOC       lets the user named in the body read DOC, if the sender may read it. The name
//	                      has to be 1 to 64 letters, digits, "-" and "_"
//	POST /unshare/DOC     the reverse
//
// The database is that of package kv. Its tables:
//
//	passwords      NAME     the password of the user NAME
//	contents       DOC      the content of the document DOC
//	readers/DOC    NAME     anything, if the user NAME may read DOC
//	sessions       TOKEN    "+" and the name of the user, or "" after a logout
//
// A request that changes or shows anything does so in one transaction. If the transaction fails, because
// another one changed what it has read, the request tries again, three times in all. Then it is
// denied: the answer to a database that is down is 403.
//
// Its handlers are proved to follow the model in Wandler/Examples/Docs.lean, which is that of
// examples/docs, for any database and source of tokens.
package docsdb

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
)

// A Server is the application. It keeps nothing in memory.
type Server struct {
	newToken func() string
	stop     func()
}

// New makes the handler of the application. newToken must return a string of letters, digits and other characters of a
// header field's name. That nobody can guess it is up to newToken: use rand.Text of crypto/rand.
//
// stop is called when the database cannot say whether a transaction was committed. Then the
// server does not know what to answer, so stop must not return: it should end the process.
func New(newToken func() string, stop func()) *wandler.Mux {
	m := wandler.NewMux()
	s := &Server{newToken: newToken, stop: stop}
	m.Handle("POST", "/login/{user}", s.serveLogin)
	m.Handle("POST", "/logout", s.serveLogout)
	m.Handle("GET", "/docs/{doc}", s.serveRead)
	m.Handle("POST", "/share/{doc}", s.serveShare)
	m.Handle("POST", "/unshare/{doc}", s.serveUnshare)
	return m
}

func (s *Server) serveLogin(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	user, _ := wandler.Lookup(values, "user")
	s.login(w, user, r.Body)
}

func (s *Server) serveLogout(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	token, ok := requireToken(w, r)
	if ok {
		s.logout(w, token)
	}
}

func (s *Server) serveRead(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	token, ok := requireToken(w, r)
	if ok {
		doc, _ := wandler.Lookup(values, "doc")
		s.read(w, token, doc)
	}
}

func (s *Server) serveShare(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	token, ok := requireToken(w, r)
	if ok {
		// Only here does a text of a client become a key.
		if !input.IsName(r.Body) {
			w.WriteHeader(400)
			w.Write("Bad user name\n")
			return
		}
		doc, _ := wandler.Lookup(values, "doc")
		s.share(w, token, doc, r.Body)
	}
}

func (s *Server) serveUnshare(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	token, ok := requireToken(w, r)
	if ok {
		doc, _ := wandler.Lookup(values, "doc")
		s.unshare(w, token, doc, r.Body)
	}
}

// requireToken returns the token of r. A request without one gets a 403.
func requireToken(w *wandler.ResponseWriter, r *wandler.Request) (string, bool) {
	token := r.Cookie("token")
	if token == "" {
		forbid(w)
		return "", false
	}
	return token, true
}

func forbid(w *wandler.ResponseWriter) {
	w.WriteHeader(403)
	w.Write("Forbidden\n")
}

// tries is how many times a request does its transaction, if it fails because another one changed what it
// has read.
const tries uint64 = 3

// transact does the transaction f, and says whether it was committed: see retry.Do. If the database cannot
// say, it does not return.
func (s *Server) transact(f func(t uint64) bool) bool {
	outcome := retry.Do(tries, f)
	if outcome == kv.Unknown {
		s.stop()
	}
	return outcome == kv.Committed
}

func (s *Server) login(w *wandler.ResponseWriter, user string, password string) {
	token := s.newToken()
	committed := s.transact(func(t uint64) bool {
		expected, isUser := kv.Get(t, "passwords", user)
		if !isUser || password != expected {
			return false
		}
		_, isUsed := kv.Get(t, "sessions", token)
		if isUsed {
			return false
		}
		kv.Put(t, "sessions", token, "+"+user)
		return true
	})
	if !committed {
		forbid(w)
		return
	}
	w.AddHeader("Set-Cookie", "token="+token+"; Path=/; HttpOnly; SameSite=Strict")
	w.Write("Logged in\n")
}

func (s *Server) logout(w *wandler.ResponseWriter, token string) {
	committed := s.transact(func(t uint64) bool {
		session, found := kv.Get(t, "sessions", token)
		if !found || session == "" {
			return false
		}
		kv.Put(t, "sessions", token, "")
		return true
	})
	if !committed {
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
	content := ""
	committed := s.transact(func(t uint64) bool {
		if !mayRead(t, token, doc) {
			return false
		}
		content, _ = kv.Get(t, "contents", doc)
		return true
	})
	if !committed {
		forbid(w)
		return
	}
	w.Write(content)
}

func (s *Server) share(w *wandler.ResponseWriter, token string, doc string, user string) {
	committed := s.transact(func(t uint64) bool {
		if !mayRead(t, token, doc) {
			return false
		}
		kv.Put(t, "readers/"+doc, user, "")
		return true
	})
	if !committed {
		forbid(w)
		return
	}
	w.Write("Shared\n")
}

func (s *Server) unshare(w *wandler.ResponseWriter, token string, doc string, user string) {
	committed := s.transact(func(t uint64) bool {
		if !mayRead(t, token, doc) {
			return false
		}
		kv.Delete(t, "readers/"+doc, user)
		return true
	})
	if !committed {
		forbid(w)
		return
	}
	w.Write("Unshared\n")
}
