// Package docssnap is the application of examples/docs with all its data in a database with
// snapshot isolation: documents that users log in to read and share.
//
//	POST /login/NAME      the body is the password; the response sets the cookie "token"
//	POST /logout          revokes the token
//	GET  /docs/DOC        the document, if the user may read it
//	POST /share/DOC       lets the user named in the body read DOC, if the sender may read it. The name
//	                      has to be 1 to 64 letters, digits, "-" and "_"
//	POST /unshare/DOC     the reverse
//
// The database is that of package snapkv. Its tables are those of examples/docsdb:
//
//	passwords      NAME     the password of the user NAME
//	contents       DOC      the content of the document DOC
//	readers/DOC    NAME     anything, if the user NAME may read DOC
//	sessions       TOKEN    "+" and the name of the user, or "" after a logout
//
// A request that changes or shows anything does so in one transaction, which is tried again a
// few times when the database refuses. The database does not check at the commit what a
// transaction has read. So a transaction that changes something because of what it read writes
// those rows back as they are: then a transaction that changes one of them at the same time
// makes it fail. Without that, a share could be committed for a user who has just logged out.
//
// A read can fail, and the transaction learns of it when it commits. So no handler answers
// from what it read before its transaction is committed, also when it writes nothing.
//
// Its handlers are proved to follow the model in Wandler/Examples/Docs.lean, which is that of
// examples/docs, for any database and source of tokens.
package docssnap

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/snapkv"
)

// retries is how many times a transaction is tried again after the database has refused it.
const retries uint64 = 3

// A Server is the application. It is a wandler.Handler. It keeps nothing in memory.
type Server struct {
	mux      *wandler.Mux
	newToken func() string
	stop     func()
}

// New makes a server. newToken must return a string of letters, digits and other characters of a
// header field's name. That nobody can guess it is up to newToken: use rand.Text of crypto/rand.
//
// stop is called when the database cannot say whether a transaction was committed. Then the
// server does not know what to answer, so stop must not return: it should end the process.
func New(newToken func() string, stop func()) *Server {
	m := wandler.NewMux()
	s := &Server{mux: m, newToken: newToken, stop: stop}
	m.Handle("POST", "/login/{user}", s.serveLogin)
	m.Handle("POST", "/logout", s.serveLogout)
	m.Handle("GET", "/docs/{doc}", s.serveRead)
	m.Handle("POST", "/share/{doc}", s.serveShare)
	m.Handle("POST", "/unshare/{doc}", s.serveUnshare)
	return s
}

// ServeHTTP answers r.
func (s *Server) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	s.mux.ServeHTTP(w, r)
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

// finish ends try number i of a transaction, where the first try is number 0: it commits t. It
// says whether the transaction is committed, and if it is not, whether to try again. If the
// database cannot say whether it committed, finish does not return.
func (s *Server) finish(t uint64, i uint64) (bool, bool) {
	outcome := snapkv.Commit(t)
	if outcome == snapkv.Unknown {
		s.stop()
	}
	return outcome == snapkv.Committed, i < retries
}

// A request is answered in a loop of tries. A try begins a transaction, lets a function below
// read and note what to write, and commits. The functions return what they found. It is to be
// used only when the transaction is committed: a read that failed returns nothing.

// loginIn notes, in the transaction t, the session of user with token, if password is right and
// token is not in use. It says whether it did.
func loginIn(t uint64, user string, password string, token string) bool {
	expected, isUser := snapkv.Get(t, "passwords", user)
	_, isUsed := snapkv.Get(t, "sessions", token)
	if !isUser || password != expected || isUsed {
		return false
	}
	snapkv.Put(t, "passwords", user, expected)
	snapkv.Put(t, "sessions", token, "+"+user)
	return true
}

func (s *Server) login(w *wandler.ResponseWriter, user string, password string) {
	token := s.newToken()
	for i := uint64(0); ; i++ {
		t := snapkv.Begin()
		allowed := loginIn(t, user, password, token)
		committed, again := s.finish(t, i)
		if committed {
			if allowed {
				w.AddHeader("Set-Cookie", "token="+token+"; Path=/; HttpOnly; SameSite=Strict")
				w.Write("Logged in\n")
			} else {
				forbid(w)
			}
			return
		}
		if !again {
			forbid(w)
			return
		}
	}
}

// logoutIn notes, in the transaction t, the end of the session of token, if it has one. It says
// whether it did.
func logoutIn(t uint64, token string) bool {
	session, found := snapkv.Get(t, "sessions", token)
	if !found || session == "" {
		return false
	}
	snapkv.Put(t, "sessions", token, "")
	return true
}

func (s *Server) logout(w *wandler.ResponseWriter, token string) {
	for i := uint64(0); ; i++ {
		t := snapkv.Begin()
		valid := logoutIn(t, token)
		committed, again := s.finish(t, i)
		if committed {
			if valid {
				w.Write("Logged out\n")
			} else {
				forbid(w)
			}
			return
		}
		if !again {
			forbid(w)
			return
		}
	}
}

// reader reads, in the transaction t, the session of token and what the table of doc has for
// its user. It returns both, and whether the user may read doc.
func reader(t uint64, token string, doc string) (string, string, bool) {
	session, found := snapkv.Get(t, "sessions", token)
	if !found || session == "" {
		return "", "", false
	}
	mark, isReader := snapkv.Get(t, "readers/"+doc, session[1:])
	return session, mark, isReader
}

// keep writes back, in the transaction t, the two rows that reader read. The transaction then
// fails if another one writes one of them before it commits: a logout with token, or the
// removal of its user from the readers of doc. session is not empty.
func keep(t uint64, token string, doc string, session string, mark string) {
	snapkv.Put(t, "sessions", token, session)
	snapkv.Put(t, "readers/"+doc, session[1:], mark)
}

// readIn reads, in the transaction t, the content of doc, and whether the user of token may
// read it.
func readIn(t uint64, token string, doc string) (string, bool) {
	_, _, allowed := reader(t, token, doc)
	content, _ := snapkv.Get(t, "contents", doc)
	return content, allowed
}

func (s *Server) read(w *wandler.ResponseWriter, token string, doc string) {
	for i := uint64(0); ; i++ {
		t := snapkv.Begin()
		content, allowed := readIn(t, token, doc)
		committed, again := s.finish(t, i)
		if committed {
			if allowed {
				w.Write(content)
			} else {
				forbid(w)
			}
			return
		}
		if !again {
			forbid(w)
			return
		}
	}
}

// shareIn notes, in the transaction t, that user may read doc, if the user of token may. It
// says whether it did.
func shareIn(t uint64, token string, doc string, user string) bool {
	session, mark, allowed := reader(t, token, doc)
	if !allowed {
		return false
	}
	keep(t, token, doc, session, mark)
	snapkv.Put(t, "readers/"+doc, user, "")
	return true
}

func (s *Server) share(w *wandler.ResponseWriter, token string, doc string, user string) {
	for i := uint64(0); ; i++ {
		t := snapkv.Begin()
		allowed := shareIn(t, token, doc, user)
		committed, again := s.finish(t, i)
		if committed {
			if allowed {
				w.Write("Shared\n")
			} else {
				forbid(w)
			}
			return
		}
		if !again {
			forbid(w)
			return
		}
	}
}

// unshareIn notes, in the transaction t, that user may not read doc, if the user of token may.
// It says whether it did.
func unshareIn(t uint64, token string, doc string, user string) bool {
	session, mark, allowed := reader(t, token, doc)
	if !allowed {
		return false
	}
	keep(t, token, doc, session, mark)
	snapkv.Delete(t, "readers/"+doc, user)
	return true
}

func (s *Server) unshare(w *wandler.ResponseWriter, token string, doc string, user string) {
	for i := uint64(0); ; i++ {
		t := snapkv.Begin()
		allowed := unshareIn(t, token, doc, user)
		committed, again := s.finish(t, i)
		if committed {
			if allowed {
				w.Write("Unshared\n")
			} else {
				forbid(w)
			}
			return
		}
		if !again {
			forbid(w)
			return
		}
	}
}
