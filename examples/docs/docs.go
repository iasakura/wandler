// Package docs is an example application: documents that users log in to read and share.
//
//	POST /login/NAME      the body is the password; the response sets the cookie "token"
//	POST /logout          revokes the token
//	GET  /docs/DOC        the document, if the user may read it
//	POST /share/DOC       lets the user named in the body read DOC, if the sender may read it
//	POST /unshare/DOC     the reverse
//
// Its handlers are proved to follow the model in Wandler/Examples/Docs.lean, for any passwords,
// documents and source of tokens.
package docs

import (
	"sync"

	"github.com/iasakura/wandler"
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
	return &Server{
		newToken:  newToken,
		mu:        new(sync.Mutex),
		passwords: passwords,
		contents:  contents,
		readers:   readers,
		sessions:  make(map[string]session),
	}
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
