// Package docs is an example application: documents that users log in to read and share.
//
//	POST /login/NAME      the body is the password; the response sets the cookie "token"
//	POST /logout          revokes the token
//	GET  /docs/DOC        the document, if the user may read it
//	POST /share/DOC       lets the user named in the body read DOC, if the sender may read it. The name
//	                      has to be 1 to 64 letters, digits, "-" and "_"
//	POST /unshare/DOC     the reverse
//
// Its handlers are proved to follow the model in Wandler/Examples/Docs.lean, for any passwords,
// documents and source of tokens.
package docs

import (
	"sync"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
)

// An Access is the permission of User to read Doc.
type Access struct {
	Doc  string
	User string
}

// A session is what the server knows of a token that it issued.
type session struct {
	user  string
	valid bool // false after a logout
}

// A Server is the application. It is a wandler.Handler.
type Server struct {
	mux      *wandler.Mux
	newToken func() string

	mu        *sync.Mutex // protects the maps
	passwords map[string]string
	contents  map[string]string
	readers   map[Access]bool
	sessions  map[string]session // every token ever issued
}

// New makes a server that owns the three maps. newToken must return a string of letters, digits and
// other characters of a header field's name. That nobody can guess it is up to newToken: use
// rand.Text of crypto/rand.
func New(newToken func() string, passwords map[string]string, contents map[string]string,
	readers map[Access]bool) *Server {
	m := wandler.NewMux()
	s := &Server{
		mux:       m,
		newToken:  newToken,
		mu:        new(sync.Mutex),
		passwords: passwords,
		contents:  contents,
		readers:   readers,
		sessions:  make(map[string]session),
	}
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

func (s *Server) login(w *wandler.ResponseWriter, user string, password string) {
	s.mu.Lock()
	expected, isUser := s.passwords[user]
	if !isUser || password != expected {
		s.mu.Unlock()
		forbid(w)
		return
	}
	token := s.unusedToken()
	s.sessions[token] = session{user: user, valid: true}
	s.mu.Unlock()
	w.AddHeader("Set-Cookie", "token="+token+"; Path=/; HttpOnly; SameSite=Strict")
	w.Write("Logged in\n")
}

// unusedToken returns a token that was never issued. The caller holds s.mu.
func (s *Server) unusedToken() string {
	for {
		token := s.newToken()
		_, isUsed := s.sessions[token]
		if !isUsed {
			return token
		}
	}
}

func (s *Server) logout(w *wandler.ResponseWriter, token string) {
	s.mu.Lock()
	current := s.sessions[token]
	if !current.valid {
		s.mu.Unlock()
		forbid(w)
		return
	}
	s.sessions[token] = session{user: current.user, valid: false}
	s.mu.Unlock()
	w.Write("Logged out\n")
}

// mayRead says whether the user of token may read doc. The caller holds s.mu.
func (s *Server) mayRead(token string, doc string) bool {
	current := s.sessions[token]
	return current.valid && s.readers[Access{Doc: doc, User: current.user}]
}

func (s *Server) read(w *wandler.ResponseWriter, token string, doc string) {
	s.mu.Lock()
	allowed := s.mayRead(token, doc)
	content := s.contents[doc]
	s.mu.Unlock()
	if !allowed {
		forbid(w)
		return
	}
	w.Write(content)
}

func (s *Server) share(w *wandler.ResponseWriter, token string, doc string, user string) {
	s.mu.Lock()
	allowed := s.mayRead(token, doc)
	if allowed {
		s.readers[Access{Doc: doc, User: user}] = true
	}
	s.mu.Unlock()
	if !allowed {
		forbid(w)
		return
	}
	w.Write("Shared\n")
}

func (s *Server) unshare(w *wandler.ResponseWriter, token string, doc string, user string) {
	s.mu.Lock()
	allowed := s.mayRead(token, doc)
	if allowed {
		delete(s.readers, Access{Doc: doc, User: user})
	}
	s.mu.Unlock()
	if !allowed {
		forbid(w)
		return
	}
	w.Write("Unshared\n")
}
