// Package board is an example application for a browser: a board on which users write posts that everybody can read.
//
//	GET  /                      the newest posts, with a form for a new one if the client has logged in
//	GET  /?before=N             the newest posts with a number less than N
//	GET  /login                 a form to log in, and one to register
//	POST /login                 logs in: the form has name and password
//	POST /register              makes an account: the form has name and password
//	POST /logout                ends the session
//	POST /posts                 writes a post: the form has text
//	POST /posts/NUMBER/delete   deletes the post NUMBER, if the client has logged in as its author
//	GET  /style.css             how the pages look
//	GET  /health                200 if a load balancer should send requests here, and 503 if not
//
// The answers but the last two are pages. A POST that has done what it says sends the browser to another page with a 303,
// so that loading the page again does not send the form again. Otherwise it answers with a page that says what is wrong:
//
//	400   the name, the password or the text is not as the page asks
//	403   the password does not fit, the client has not logged in, the post is not its own, or the form was not on a page
//	      of this site (browser.Guard)
//	404   there is no such post
//	409   somebody has the name
//	429   too many passwords for this name were wrong (package account)
//	503   the database has failed, or others have changed the same rows again and again. Nothing has changed
//
// The pages need no script. What users have written is in them as text, whatever it is (package html).
//
// The database is that of package kv. Its tables are those of package account, and
//
//	posts      KEY     "TIME LENGTH AUTHOR" and then the text, without anything between the two. LENGTH is that of AUTHOR.
//	                   TIME is in seconds since the start of 1970
//	counters   posts   the number of posts that were written, also if they are deleted
//
// The KEY of the post with the number N is 2e16 - N. All have 17 digits, so the newest post is the first one.
//
// The database may be empty when the first server starts.
//
// Its handlers are proved to follow the model in Wandler/Examples/Board.lean.
package board

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/account"
	"github.com/iasakura/wandler/browser"
	"github.com/iasakura/wandler/clock"
	"github.com/iasakura/wandler/html"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/json"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
	"github.com/iasakura/wandler/static"
)

// A server answers the requests. It keeps nothing in memory.
type server struct {
	accounts *account.Accounts
	stop     func()
	health   *wandler.Health
}

// New makes the handler of the application. accounts is for its users, and sheet is the style sheet.
//
// stop is called when the database cannot say whether a transaction was committed. Then the server does not know what to
// answer, so stop must not return: it should end the process.
//
// health answers GET /health. The program calls its Stop before it ends.
func New(accounts *account.Accounts, sheet *static.File, stop func(), health *wandler.Health) *wandler.Mux {
	s := &server{accounts: accounts, stop: stop, health: health}
	m := wandler.NewMux()
	m.Handle("GET", "/", s.serveList)
	m.Handle("GET", "/login", s.serveEntrance)
	m.Handle("POST", "/login", browser.Guard(s.serveLogin))
	m.Handle("POST", "/register", browser.Guard(s.serveRegister))
	m.Handle("POST", "/logout", browser.Guard(s.serveLogout))
	m.Handle("POST", "/posts", browser.Guard(s.servePost))
	m.Handle("POST", "/posts/{number}/delete", browser.Guard(s.serveDelete))
	m.Handle("GET", "/style.css", sheet.ServeRoute)
	m.Handle("GET", "/health", s.serveHealth)
	return m
}

const (
	// pageSize is how many posts a page has.
	pageSize uint64 = 20
	// maxText is how many bytes a post may have. The form allows 1000 characters, and none has more than 3 bytes, if one
	// counts as the form does.
	maxText uint64 = 3000
	// numbers is more than the number of any post.
	numbers uint64 = 10000000000000000
	// tries is how many times a request does its transaction, if it fails because another one has changed what it has read.
	tries uint64 = 4
)

func (s *server) serveList(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	params, isQuery := r.Query()
	if !isQuery {
		noPage(w)
		return
	}
	before, isNumber := input.Number(params, "before", numbers, numbers)
	if !isNumber {
		noPage(w)
		return
	}
	s.list(w, account.Token(r), before)
}

func (s *server) serveEntrance(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	html.Respond(w, 200, entrancePage(""))
}

func (s *server) serveLogin(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	token, _, status := s.accounts.Login(formValue(r, "name"), formValue(r, "password"))
	if status == account.LoggedIn {
		browser.SeeOther(w, "/")
		s.accounts.SetCookie(w, token)
		return
	}
	if status == account.Refused {
		html.Respond(w, 403, entrancePage("The name or the password is wrong."))
		return
	}
	if status == account.Limited {
		html.Respond(w, 429, entrancePage("Too many passwords for this name were wrong. Please try again in a minute."))
		return
	}
	unavailable(w)
}

func (s *server) serveRegister(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	name, password := formValue(r, "name"), formValue(r, "password")
	if !account.IsAccount(name, password) {
		html.Respond(w, 400, entrancePage("This name or this password cannot be used."))
		return
	}
	status := s.accounts.Register(name, password)
	if status == account.Registered {
		html.Respond(w, 201, entrancePage("You are registered, and can log in now."))
		return
	}
	if status == account.Taken {
		html.Respond(w, 409, entrancePage("Somebody has this name already."))
		return
	}
	unavailable(w)
}

func (s *server) serveLogout(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	// If there is no session, there is none to end.
	if s.accounts.Logout(account.Token(r)) == account.Unavailable {
		unavailable(w)
		return
	}
	browser.SeeOther(w, "/")
}

func (s *server) servePost(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	text := formValue(r, "text")
	if text == "" || uint64(len(text)) > maxText {
		html.Respond(w, 400, messagePage("A post has from 1 to 1000 characters."))
		return
	}
	s.write(w, account.Token(r), text)
}

func (s *server) serveDelete(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	segment, _ := wandler.Lookup(values, "number")
	number, isNumber := wandler.ParseUint(segment, numbers)
	if !isNumber {
		noPost(w)
		return
	}
	s.remove(w, account.Token(r), number)
}

func (s *server) serveHealth(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	json.RespondHealth(w, s.health)
}

// formValue returns the value of a field of the form that r has sent, or "" if there is none.
func formValue(r *wandler.Request, name string) string {
	params, isForm := r.Form()
	if !isForm {
		return ""
	}
	value, _ := wandler.Lookup(params, name)
	return value
}

func noPage(w *wandler.ResponseWriter) {
	html.Respond(w, 400, messagePage("This address has no posts."))
}

func noPost(w *wandler.ResponseWriter) {
	html.Respond(w, 404, messagePage("There is no such post."))
}

func noSession(w *wandler.ResponseWriter) {
	html.Respond(w, 403, entrancePage("Log in first."))
}

func unavailable(w *wandler.ResponseWriter) {
	html.Respond(w, 503, messagePage("This did not work. Please try again."))
}

// postKey is the key of the post with this number, which is at most numbers.
func postKey(number uint64) string {
	return wandler.FormatUint(numbers + (numbers - number))
}

// postRow is a post as it is in the database, without its number.
func postRow(author string, time uint64, text string) string {
	return wandler.FormatUint(time) + " " + wandler.FormatUint(uint64(len(author))) + " " + author + text
}

// postIn reads what postKey and postRow have written. A transaction that will not commit may see any row, so postIn must not
// panic for one that they have not written.
func postIn(row kv.Row) post {
	key, _ := wandler.ParseUint(row.Key, 2*numbers)
	first, afterTime, _ := wandler.Cut(row.Value, ' ')
	second, rest, _ := wandler.Cut(afterTime, ' ')
	time, _ := wandler.ParseUint(first, 1<<64-1)
	length, isLength := wandler.ParseUint(second, uint64(len(rest)))
	if !isLength {
		return post{}
	}
	return post{number: 2*numbers - key, author: rest[:length], time: time, text: rest[length:]}
}

// list answers with the newest posts that have a number less than before, as they are at one moment.
func (s *server) list(w *wandler.ResponseWriter, token string, before uint64) {
	now := clock.Unix()
	v := kv.BeginView()
	viewer, isUser := account.UserIn(v, token, now)
	rows := v.List("posts", postKey(before), pageSize)
	if !v.End() {
		unavailable(w)
		return
	}
	var posts []post
	for i := uint64(0); i < uint64(len(rows)); i++ {
		posts = append(posts, postIn(rows[i]))
	}
	html.Respond(w, 200, listPage(viewer, isUser, posts))
}

// write writes a post of the user who has the session of token.
func (s *server) write(w *wandler.ResponseWriter, token string, text string) {
	now := clock.Unix()
	isUser := false
	committed := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		author, found := account.UserOf(t, token, now)
		isUser = found
		if !found {
			return true
		}
		last := uint64(0)
		value, isCounted := kv.GetForUpdate(t, "counters", "posts")
		if isCounted {
			last, _ = wandler.ParseUint(value, numbers)
		}
		if last >= numbers-1 {
			return false
		}
		kv.Put(t, "counters", "posts", wandler.FormatUint(last+1))
		kv.Put(t, "posts", postKey(last+1), postRow(author, now, text))
		return true
	})
	if !committed {
		unavailable(w)
		return
	}
	if !isUser {
		noSession(w)
		return
	}
	browser.SeeOther(w, "/")
}

// What remove finds out in its transaction.
const (
	isDeleted  uint64 = 1
	isMissing  uint64 = 2
	isAnothers uint64 = 3
	hasNoUser  uint64 = 4
)

// remove deletes a post of the user who has the session of token.
func (s *server) remove(w *wandler.ResponseWriter, token string, number uint64) {
	now := clock.Unix()
	result := uint64(0)
	committed := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		result = erase(t, token, now, number)
		return true
	})
	if !committed {
		unavailable(w)
		return
	}
	if result == isDeleted {
		browser.SeeOther(w, "/")
		return
	}
	if result == isMissing {
		noPost(w)
		return
	}
	if result == isAnothers {
		html.Respond(w, 403, messagePage("Somebody else has written this post."))
		return
	}
	noSession(w)
}

// erase deletes the post in the transaction t. What it returns is so if t commits.
func erase(t uint64, token string, now uint64, number uint64) uint64 {
	user, isUser := account.UserOf(t, token, now)
	if !isUser {
		return hasNoUser
	}
	key := postKey(number)
	value, found := kv.Get(t, "posts", key)
	if !found {
		return isMissing
	}
	if postIn(kv.Row{Key: key, Value: value}).author != user {
		return isAnothers
	}
	kv.Delete(t, "posts", key)
	return isDeleted
}
