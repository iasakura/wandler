// Package account lets the users of an application register, log in with a password and have sessions. It keeps them in
// the database of package kv, so any number of servers can share them, and a restart changes nothing.
//
//	accounts := account.New(43200, true, stop)
//	m.Handle("POST", "/users/{user}", accounts.ServeRegister)
//	m.Handle("POST", "/login/{user}", accounts.ServeLogin)
//	m.Handle("POST", "/logout", accounts.ServeLogout)
//	m.Handle("POST", "/logout-all", accounts.ServeLogoutAll)
//	m.Handle("POST", "/password/{user}", accounts.ServeChangePassword)
//
// In each transaction of its own, the application asks who has sent the request:
//
//	token, now := account.Token(r), clock.Unix()
//	committed := retry.DoOrStop(3, stop, func(t uint64) bool {
//		user, isUser := account.UserOf(t, token, now)
//		...
//
// An application with pages (package html) answers itself. It calls Register, Login, Logout and ChangePassword, which
// say with a status what has come of it, and SetCookie. Only one of these may be called for a request, and the request
// may not do another transaction.
//
// The client shows the token that the login has given it, in the cookie "token" as a browser does, or in the field
// "Authorization: Bearer TOKEN". A session ends with a logout, or with time.
//
// The database has neither passwords nor tokens (package secret). Its tables are:
//
//	passwords      NAME     a text that the password of the user NAME fits
//	generations    NAME     how many times NAME has ended all sessions, or changed the password. No row is 0
//	sessions       DIGEST   "ENDS GENERATION NAME": when the session is over, in seconds since the start of 1970, and
//	                        what generations had for NAME at the login. "" if the session has ended
//	failures       NAME     "COUNT START": how many wrong passwords came for NAME since START, in seconds since the start
//	                        of 1970
//
// The application must not write to them, nor use these names for its own. It may make users without ServeRegister:
// with a row in passwords whose value is from secret.Hash.
//
// After MaxFailures wrong passwords for one user, all servers together answer 429 to logins and changes of the password
// of this user, also with the right password, until Window seconds have passed since the first of them. So whoever
// guesses passwords learns about MaxFailures of them in each Window, also if many are checked at the same time. A name
// that nobody has is not counted, so the table does not grow with the names that somebody makes up.
//
// This means that anybody who knows a name can keep its user from logging in, for as long as they go on sending wrong
// passwords. That is why Window is short, and why sessions are not touched: who has one goes on. What one address sends
// is for the proxy to limit (docs/operations.md).
//
// At most half of the CPUs work on passwords at a time.
//
// It is verified: Wandler/Account/Model.lean says what it does, and Wandler/Proof/Account.lean has the proofs.
package account

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/clock"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
	"github.com/iasakura/wandler/secret"
)

// MinPassword is how many bytes a password must have at least, for ServeRegister and ServeChangePassword.
const MinPassword = 8

// After MaxFailures wrong passwords for a user in Window seconds, no password is accepted for this user until the
// Window is over.
const (
	MaxFailures uint64 = 10
	Window      uint64 = 60
)

// tries is how many times a request does its transaction, if it fails because another one has changed what it has read.
const tries uint64 = 4

// Accounts has the handlers. It keeps nothing of the users in memory.
type Accounts struct {
	lifetime   uint64
	attributes string
	stop       func()
}

// New makes the handlers. A session lasts for lifetime seconds after the login, which must be less than 1 << 63. All
// servers of one database should have the same lifetime.
//
// If isSecure is true, a browser sends the cookie only over TLS (and to localhost). It should be true if clients come
// over TLS, also if it ends at a proxy.
//
// stop is called when the database cannot say whether a transaction was committed. It must not return: it should end
// the process.
func New(lifetime uint64, isSecure bool, stop func()) *Accounts {
	attributes := "; Path=/; HttpOnly; SameSite=Strict"
	if isSecure {
		attributes = attributes + "; Secure"
	}
	return &Accounts{lifetime: lifetime, attributes: attributes, stop: stop}
}

// Token returns the token that came with r, in the field "Authorization: Bearer TOKEN" or else in the cookie "token".
// Without one it returns "", which is the token of no session.
func Token(r *wandler.Request) string {
	value, _ := r.Header("authorization")
	scheme, token, isCut := wandler.Cut(value, ' ')
	if isCut && scheme == "Bearer" {
		return token
	}
	return r.Cookie("token")
}

// ServeRegister makes an account with the name {user} of the path and the password in the body. It answers 201, 409 if
// somebody has the name, and 400 if it is no name (input.IsName) or the password is shorter than MinPassword.
func (a *Accounts) ServeRegister(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	user, _ := wandler.Lookup(values, "user")
	if !IsAccount(user, r.Body) {
		respond(w, 400, "Bad name or password\n")
		return
	}
	answer(w, a.Register(user, r.Body))
}

// ServeLogin makes a session for the user {user} of the path, if the body is the password. It answers 200 with the
// token in a cookie, and in the field "Session-Ends" when the session will be over, in seconds since the start of 1970.
// If the password is not right, or nobody has the name, it answers 403, and 429 after too many wrong passwords for this
// user.
func (a *Accounts) ServeLogin(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	user, _ := wandler.Lookup(values, "user")
	token, ends, status := a.Login(user, r.Body)
	if status != LoggedIn {
		answer(w, status)
		return
	}
	a.SetCookie(w, token)
	w.AddHeader("Session-Ends", wandler.FormatUint(ends))
	w.Write("Logged in\n")
}

// ServeLogout ends the session of the request. It answers 200, and 403 if there is none.
func (a *Accounts) ServeLogout(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	answer(w, a.Logout(Token(r)))
}

// ServeLogoutAll ends all sessions of the user who has sent the request. It answers 200, and 403 if it comes without a
// session.
func (a *Accounts) ServeLogoutAll(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	answer(w, a.LogoutAll(Token(r)))
}

// ServeChangePassword changes the password of the user {user} of the path. The body is a form
// (application/x-www-form-urlencoded) with the fields "current", the password until now, and "new". It needs no
// session. It answers 200, and then all sessions of the user have ended, also that of whoever has sent the request, if
// they have one. So they have to log in again. It answers 400 if the body is no form or the new password is shorter
// than MinPassword, and 403 and 429 as ServeLogin does.
func (a *Accounts) ServeChangePassword(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	user, _ := wandler.Lookup(values, "user")
	form, isForm := r.Form()
	if !isForm {
		respond(w, 400, "Bad new password\n")
		return
	}
	current, _ := wandler.Lookup(form, "current")
	password, _ := wandler.Lookup(form, "new")
	if uint64(len(password)) < MinPassword {
		respond(w, 400, "Bad new password\n")
		return
	}
	status := a.ChangePassword(user, current, password)
	if status == Changed {
		respond(w, status, "Password changed\n")
		return
	}
	answer(w, status)
}

// IsAccount says whether somebody may register with this name and this password: the name must be one (input.IsName),
// and the password have at least MinPassword bytes.
func IsAccount(user string, password string) bool {
	return input.IsName(user) && MinPassword <= uint64(len(password))
}

// What Register, Login, Logout and ChangePassword return. Each is the HTTP status that says so.
const (
	LoggedIn   uint64 = 200
	LoggedOut  uint64 = 200
	Changed    uint64 = 200
	Registered uint64 = 201
	// Refused: the password is not right or nobody has the name, or the request has no session.
	Refused uint64 = 403
	// Taken: somebody has the name.
	Taken uint64 = 409
	// Limited: too many passwords for this user were wrong, so nobody says whether this one is right.
	Limited uint64 = 429
	// Unavailable: the database has failed, or others have changed the same rows again and again. Nothing has changed.
	Unavailable uint64 = 503
)

// Register makes an account. IsAccount must be true of the name and the password. It returns Registered, Taken or
// Unavailable.
func (a *Accounts) Register(user string, password string) uint64 {
	// Before the transaction, as it takes long.
	text := secret.Hash(password)
	isTaken := false
	committed := retry.DoOrStop(tries, a.stop, func(t uint64) bool {
		_, isTaken = kv.Get(t, "passwords", user)
		if !isTaken {
			kv.Put(t, "passwords", user, text)
		}
		return true
	})
	if !committed {
		return Unavailable
	}
	if isTaken {
		return Taken
	}
	return Registered
}

// Login makes a session for the user, if the password is right. It returns the token of the session, when the session
// will be over, and LoggedIn, or else Refused, Limited or Unavailable.
func (a *Accounts) Login(user string, password string) (string, uint64, uint64) {
	text, failed := textOf(user)
	if failed != 0 {
		return "", 0, failed
	}
	// No transaction is open meanwhile, as it takes long. It is done also for a name that nobody has, so that the time
	// does not tell who is a user.
	isRight := secret.Fits(text, password)
	token := secret.NewToken()
	digest := secret.Digest(token)
	now := clock.Unix()
	ends := now + a.lifetime
	status := LoggedIn
	committed := retry.DoOrStop(tries, a.stop, func(t uint64) bool {
		refused, isCurrent := admit(t, user, text, isRight, now)
		if !isCurrent {
			return false
		}
		if refused != 0 {
			status = refused
			return true
		}
		_, isUsed := kv.Get(t, "sessions", digest)
		if isUsed {
			return false
		}
		kv.Put(t, "sessions", digest, sessionRow(ends, generationOf(t, user), user))
		status = LoggedIn
		return true
	})
	if !committed {
		return "", 0, Unavailable
	}
	if status != LoggedIn {
		return "", 0, status
	}
	return token, ends, LoggedIn
}

// ChangePassword gives the user the password next, if current is the one until now, and ends all sessions of the user.
// It returns Changed, Refused, Limited or Unavailable. That next is long enough is for the caller to check.
func (a *Accounts) ChangePassword(user string, current string, next string) uint64 {
	text, failed := textOf(user)
	if failed != 0 {
		return failed
	}
	// Before the transaction, as in Login.
	isRight := secret.Fits(text, current)
	// Also if current is not right: otherwise the time that the answer takes would tell that it is, when the answer is
	// Limited.
	nextText := secret.Hash(next)
	now := clock.Unix()
	status := Changed
	committed := retry.DoOrStop(tries, a.stop, func(t uint64) bool {
		refused, isCurrent := admit(t, user, text, isRight, now)
		if !isCurrent {
			return false
		}
		if refused != 0 {
			status = refused
			return true
		}
		generation := generationOf(t, user)
		if generation == 1<<64-1 {
			return false
		}
		kv.Put(t, "passwords", user, nextText)
		kv.Put(t, "generations", user, wandler.FormatUint(generation+1))
		status = Changed
		return true
	})
	if !committed {
		return Unavailable
	}
	return status
}

// textOf returns the text that the password of the user has to fit, or "" if nobody has the name, and 0. If the
// database has failed or too many passwords were wrong, it returns Unavailable or Limited instead of 0.
func textOf(user string) (string, uint64) {
	now := clock.Unix()
	v := kv.BeginView()
	text, _ := v.Get("passwords", user)
	failures, _ := v.Get("failures", user)
	if !v.End() {
		return "", Unavailable
	}
	if isLimited(failures, now) {
		return "", Limited
	}
	return text, 0
}

// admit says, in the transaction t, what becomes of a password for the user. isRight is whether it fits text. admit
// returns 0 if it is right, or else Refused or Limited. It returns false if text is no longer what the database has for
// the user.
//
// It counts a wrong password. It looks at the count again, as others may have sent passwords while this one was
// checked. If there are too many it returns Limited also for the right password: otherwise the answer would tell that
// it is right.
func admit(t uint64, user string, text string, isRight bool, now uint64) (uint64, bool) {
	stored, isUser := kv.Get(t, "passwords", user)
	if stored != text {
		return 0, false
	}
	if !isUser {
		return Refused, true
	}
	failures, _ := kv.Get(t, "failures", user)
	if isLimited(failures, now) {
		return Limited, true
	}
	if !isRight {
		kv.Put(t, "failures", user, withFailure(failures, now))
		return Refused, true
	}
	return 0, true
}

// SetCookie gives the client the token of a session, which Login has returned.
func (a *Accounts) SetCookie(w *wandler.ResponseWriter, token string) {
	w.AddHeader("Set-Cookie", "token="+token+a.attributes)
}

// Logout ends the session with this token. It returns LoggedOut, Refused or Unavailable.
func (a *Accounts) Logout(token string) uint64 {
	return a.logout(token, false)
}

// LogoutAll ends all sessions of the user who has the session with this token. It returns LoggedOut, Refused or
// Unavailable.
func (a *Accounts) LogoutAll(token string) uint64 {
	return a.logout(token, true)
}

func (a *Accounts) logout(token string, isAll bool) uint64 {
	now := clock.Unix()
	found := false
	committed := retry.DoOrStop(tries, a.stop, func(t uint64) bool {
		user, isUser := UserOf(t, token, now)
		found = isUser
		if !isUser {
			return true
		}
		if !isAll {
			kv.Put(t, "sessions", secret.Digest(token), "")
			return true
		}
		generation := generationOf(t, user)
		if generation == 1<<64-1 {
			return false
		}
		kv.Put(t, "generations", user, wandler.FormatUint(generation+1))
		return true
	})
	if !committed {
		return Unavailable
	}
	if !found {
		return Refused
	}
	return LoggedOut
}

// UserOf returns, in the transaction t, the user who has the session token at the time now, which should be from
// clock.Unix. It returns false if there is none.
//
// If the session is over, UserOf ends it: from the commit of t on it is over for every server, whatever their clocks
// show. So a transaction that finds no user should be committed too.
func UserOf(t uint64, token string, now uint64) (string, bool) {
	digest := secret.Digest(token)
	row, _ := kv.Get(t, "sessions", digest)
	user, ends, generation, isOpen := readSession(row)
	if !isOpen {
		return "", false
	}
	if ends <= now {
		kv.Put(t, "sessions", digest, "")
		return "", false
	}
	if generationOf(t, user) != generation {
		return "", false
	}
	return user, true
}

// UserIn is UserOf in a View. So it cannot end a session that is over.
func UserIn(v kv.View, token string, now uint64) (string, bool) {
	row, _ := v.Get("sessions", secret.Digest(token))
	user, ends, generation, isOpen := readSession(row)
	if !isOpen || ends <= now {
		return "", false
	}
	text, _ := v.Get("generations", user)
	if numberOf(text) != generation {
		return "", false
	}
	return user, true
}

// generationOf returns, in the transaction t, how many times the user has ended all sessions.
func generationOf(t uint64, user string) uint64 {
	text, _ := kv.Get(t, "generations", user)
	return numberOf(text)
}

// numberOf returns the number that text is, or 0 if it is none.
func numberOf(text string) uint64 {
	n, isNumber := wandler.ParseUint(text, 1<<64-1)
	if !isNumber {
		return 0
	}
	return n
}

// sessionRow returns "ENDS GENERATION NAME".
func sessionRow(ends uint64, generation uint64, user string) string {
	return wandler.FormatUint(ends) + " " + wandler.FormatUint(generation) + " " + user
}

// readSession reads what sessionRow has written. For another text, such as "", it returns false.
func readSession(row string) (user string, ends uint64, generation uint64, isOpen bool) {
	first, rest, hasFirst := wandler.Cut(row, ' ')
	if !hasFirst {
		return "", 0, 0, false
	}
	second, name, hasSecond := wandler.Cut(rest, ' ')
	if !hasSecond {
		return "", 0, 0, false
	}
	return name, numberOf(first), numberOf(second), true
}

// isLimited says whether a user with this row in the table failures has too many at the time now.
func isLimited(row string, now uint64) bool {
	count, start := readFailures(row)
	return MaxFailures <= count && isNear(start, now)
}

// withFailure returns the row after one more wrong password at the time now.
func withFailure(row string, now uint64) string {
	count, start := readFailures(row)
	if !isNear(start, now) {
		return "1 " + wandler.FormatUint(now)
	}
	return wandler.FormatUint(count+1) + " " + wandler.FormatUint(start)
}

// readFailures reads what withFailure has written. Without a row it returns 0.
func readFailures(row string) (count uint64, start uint64) {
	first, second, _ := wandler.Cut(row, ' ')
	return numberOf(first), numberOf(second)
}

// isNear says whether the time now is in the Window that began at start. A start after now is from a server whose clock
// is ahead. It counts if it is less than a Window ahead, so a wrong clock keeps nobody out for longer than two Windows.
func isNear(start uint64, now uint64) bool {
	return now < start+Window && start < now+Window
}

func respond(w *wandler.ResponseWriter, status uint64, body string) {
	w.WriteHeader(status)
	w.Write(body)
}

// answer says what a status of Register, Login, Logout or ChangePassword means. The one of a login and of a change is
// not among them.
func answer(w *wandler.ResponseWriter, status uint64) {
	if status == LoggedOut {
		respond(w, status, "Logged out\n")
		return
	}
	if status == Registered {
		respond(w, status, "Registered\n")
		return
	}
	if status == Refused {
		respond(w, status, "Forbidden\n")
		return
	}
	if status == Taken {
		respond(w, status, "Taken\n")
		return
	}
	if status == Limited {
		// Window. It may be over earlier.
		w.AddHeader("Retry-After", "60")
		respond(w, status, "Too Many Requests\n")
		return
	}
	respond(w, status, "Service Unavailable\n")
}
