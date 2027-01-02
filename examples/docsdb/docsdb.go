// Package docsdb is the application of examples/docs with all its data in a database, and with the logins of package
// account: documents that users log in to read and share.
//
//	POST /login/NAME      the body is the password; the response sets the cookie "token"
//	POST /logout          ends the session
//	POST /logout-all      ends all sessions of the user
//	POST /password/NAME   the body is a form with the passwords "current" and "new". It changes the password, and ends
//	                      all sessions of the user
//	GET  /docs/DOC        the document, if the user may read it
//	POST /share/DOC       lets the user named in the body read DOC, if the sender may read it. The name
//	                      has to be 1 to 64 letters, digits, "-" and "_"
//	POST /unshare/DOC     the reverse
//
// The database is that of package kv. Its tables are those of package account, and
//
//	contents       DOC      the content of the document DOC
//	readers/DOC    NAME     anything, if the user NAME may read DOC
//
// Nobody can register here: who may log in is for those who fill the table passwords. With a route for
// account.ServeRegister whoever comes first would get the name of a reader who has no password yet.
//
// A request that changes or shows anything does so in one transaction. If the transaction fails, because
// another one changed what it has read, the request tries again. In the end it answers 503.
//
// Its handlers are proved to follow the model in Wandler/Examples/DocsDbModel.lean.
package docsdb

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/account"
	"github.com/iasakura/wandler/clock"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
)

// tries is how many times a request does its transaction, if it fails because another one changed what it
// has read.
const tries uint64 = 4

// A server is the application. It keeps nothing in memory.
type server struct {
	stop func()
}

// New makes the handler of the application. accounts is for its logins.
//
// stop is called when the database cannot say whether a transaction was committed. Then the
// server does not know what to answer, so stop must not return: it should end the process.
func New(accounts *account.Accounts, stop func()) *wandler.Mux {
	m := wandler.NewMux()
	s := &server{stop: stop}
	m.Handle("POST", "/login/{user}", accounts.ServeLogin)
	m.Handle("POST", "/logout", accounts.ServeLogout)
	m.Handle("POST", "/logout-all", accounts.ServeLogoutAll)
	m.Handle("POST", "/password/{user}", accounts.ServeChangePassword)
	m.Handle("GET", "/docs/{doc}", s.serveRead)
	m.Handle("POST", "/share/{doc}", s.serveShare)
	m.Handle("POST", "/unshare/{doc}", s.serveUnshare)
	return m
}

func (s *server) serveRead(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	doc, _ := wandler.Lookup(values, "doc")
	s.read(w, account.Token(r), doc)
}

func (s *server) serveShare(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	// Only here does a text of a client become a key.
	if !input.IsName(r.Body) {
		respond(w, 400, "Bad user name\n")
		return
	}
	doc, _ := wandler.Lookup(values, "doc")
	s.share(w, account.Token(r), doc, r.Body, true)
}

func (s *server) serveUnshare(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	doc, _ := wandler.Lookup(values, "doc")
	s.share(w, account.Token(r), doc, r.Body, false)
}

// mayRead reads, in the transaction t, whether the user who has the session of token may read doc.
func mayRead(t uint64, token string, now uint64, doc string) bool {
	user, isUser := account.UserOf(t, token, now)
	if !isUser {
		return false
	}
	_, isReader := kv.Get(t, "readers/"+doc, user)
	return isReader
}

func (s *server) read(w *wandler.ResponseWriter, token string, doc string) {
	now := clock.Unix()
	isReader := false
	content := ""
	committed := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		isReader = mayRead(t, token, now, doc)
		if isReader {
			content, _ = kv.Get(t, "contents", doc)
		}
		return true
	})
	if !committed {
		respond(w, 503, "Service Unavailable\n")
		return
	}
	if !isReader {
		respond(w, 403, "Forbidden\n")
		return
	}
	respond(w, 200, content)
}

// share lets user read doc, or no longer.
func (s *server) share(w *wandler.ResponseWriter, token string, doc string, user string, isShared bool) {
	now := clock.Unix()
	isReader := false
	committed := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		isReader = mayRead(t, token, now, doc)
		if !isReader {
			return true
		}
		if isShared {
			kv.Put(t, "readers/"+doc, user, "")
		} else {
			kv.Delete(t, "readers/"+doc, user)
		}
		return true
	})
	if !committed {
		respond(w, 503, "Service Unavailable\n")
		return
	}
	if !isReader {
		respond(w, 403, "Forbidden\n")
		return
	}
	if isShared {
		respond(w, 200, "Shared\n")
		return
	}
	respond(w, 200, "Unshared\n")
}

func respond(w *wandler.ResponseWriter, status uint64, body string) {
	w.WriteHeader(status)
	w.Write(body)
}
