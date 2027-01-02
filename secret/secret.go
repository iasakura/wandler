// Package secret lets a program know whether a password is right without keeping the password, and find a session by its
// token without keeping the token.
//
// What is kept is a text that Hash makes from the password. Whoever reads the text can only find the password
// by trying, and each try takes as long as a login: the text has the result of PBKDF2 (RFC 8018)
// with HMAC-SHA-256, 600000 rounds and a random salt,
//
//	pbkdf2-sha256$600000$SALT$SUM     SALT and SUM in hexadecimal
//
// A try costs CPU time on purpose, some tens of milliseconds to a few hundred. So many logins at once would
// keep a server from doing anything else. At most half of the CPUs that the program may use (GOMAXPROCS), and one
// at least, work in Fits and Hash at a time. Other calls wait.
//
// It is trusted. Proofs use the model in Wandler/Secret/Impl.lean instead of this code, so this code must do nothing
// the model does not allow:
//
//   - Fits is a function of its two arguments, and Digest one of its argument.
//   - Hash returns a text that its argument fits. It may be another one each time.
//   - NewToken returns 26 letters and digits. They may be the same as another time.
//
// Nothing more is known of them. So no theorem says that Fits is false for the wrong passwords, that two tokens have two
// digests, or that nobody guesses a token.
package secret

import (
	"crypto/pbkdf2"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/hex"
	"runtime"
	"strconv"
	"strings"
)

const (
	name   = "pbkdf2-sha256"
	rounds = 600000
	// A stored text with more rounds is not valid: a login would take minutes.
	maxRounds = 100 * rounds
	saltSize  = 16
	sumSize   = 32
)

// slots has one element for each call of Fits or Hash that is at work.
var slots = make(chan struct{}, max(1, runtime.GOMAXPROCS(0)/2))

// Digest returns the SHA-256 of token in hexadecimal. A program keeps it instead of a token that it has made at random.
// Whoever reads it cannot find the token, as there are too many to try: that holds for 128 random bits, and not for a
// password.
func Digest(token string) string {
	sum := sha256.Sum256([]byte(token))
	return hex.EncodeToString(sum[:])
}

// NewToken returns a text that nobody can guess, for a session or something else that whoever has the text may use. It
// has 26 characters, A to Z and 2 to 7, and 130 random bits.
func NewToken() string {
	return rand.Text()
}

// Hash returns a text for password, which Fits accepts with password. It is another one each time.
func Hash(password string) string {
	salt := make([]byte, saltSize)
	rand.Read(salt)
	slots <- struct{}{}
	defer func() { <-slots }()
	return hashWith(password, salt, rounds)
}

func hashWith(password string, salt []byte, rounds int) string {
	return name + "$" + strconv.Itoa(rounds) + "$" + hex.EncodeToString(salt) + "$" +
		hex.EncodeToString(sum(password, salt, rounds))
}

// Fits says whether stored is a text that Hash has made for password. A text that is not valid, such as "", fits no
// password.
//
// HMAC makes two exceptions, which are of no use to somebody who does not know the password: zero bytes at the end of a
// password do not count, up to 64 bytes in all, and instead of a password of more than 64 bytes its SHA-256 is right too.
//
// How long it takes depends on the number of rounds in stored and not on whether password is right, nor on how much of
// it is. A text that is not valid takes as long as one of Hash. So a program should call Fits also for a user who does not
// exist: then its time does not tell who exists.
func Fits(stored string, password string) bool {
	salt, want, n, isValid := parse(stored)
	if !isValid {
		salt, want, n = make([]byte, saltSize), make([]byte, sumSize), rounds
	}
	slots <- struct{}{}
	defer func() { <-slots }()
	return subtle.ConstantTimeCompare(sum(password, salt, n), want) == 1 && isValid
}

// sum returns the bytes that PBKDF2 makes.
func sum(password string, salt []byte, rounds int) []byte {
	key, err := pbkdf2.Key(sha256.New, password, salt, rounds, sumSize)
	if err != nil {
		panic(err) // only for a length that is too large, or a salt that FIPS 140 does not allow
	}
	return key
}

// parse returns the parts of a stored text.
func parse(stored string) (salt []byte, sum []byte, n int, isValid bool) {
	parts := strings.Split(stored, "$")
	if len(parts) != 4 || parts[0] != name {
		return nil, nil, 0, false
	}
	n, err := strconv.Atoi(parts[1])
	if err != nil || n < 1 || n > maxRounds {
		return nil, nil, 0, false
	}
	salt, err = hex.DecodeString(parts[2])
	if err != nil || len(salt) != saltSize {
		return nil, nil, 0, false
	}
	sum, err = hex.DecodeString(parts[3])
	if err != nil || len(sum) != sumSize {
		return nil, nil, 0, false
	}
	return salt, sum, n, true
}
