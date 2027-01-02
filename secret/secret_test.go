package secret

import (
	"crypto/sha256"
	"encoding/hex"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"
)

// A text fits the password that it was made for, and no other, but for the two exceptions of HMAC.
func TestFits(t *testing.T) {
	for _, password := range []string{"alice-secret", "", "ü\x00\xff$", strings.Repeat("a", 1000)} {
		// Few rounds, so that the test does not take long.
		stored := hashWith(password, []byte("0123456789abcdef"), 1000)
		if !Fits(stored, password) {
			t.Errorf("%q does not fit its text", password)
		}
		for _, other := range []string{password + "x", "x" + password, password + "\x00x", stored} {
			if Fits(stored, other) {
				t.Errorf("%q fits the text of %q", other, password)
			}
		}
		if password != "" && strings.Contains(stored, password) {
			t.Errorf("the text has the password: %s", stored)
		}
	}
	stored := Hash("alice-secret")
	if !Fits(stored, "alice-secret") {
		t.Errorf("the password does not fit %s", stored)
	}
	if again := Hash("alice-secret"); again == stored {
		t.Errorf("the same text twice: %s", stored)
	}
}

// Fits says that these are right too.
func TestExceptions(t *testing.T) {
	long := strings.Repeat("a", 65)
	digest := sha256.Sum256([]byte(long))
	for password, other := range map[string]string{"alice-secret": "alice-secret\x00", long: string(digest[:])} {
		if !Fits(hashWith(password, make([]byte, 16), 1000), other) {
			t.Errorf("%q does not fit the text of %q", other, password)
		}
	}
}

// A test vector of PBKDF2 with HMAC-SHA-256, made with "openssl kdf". It would also show a change of the form, which
// would lock all users out.
func TestVector(t *testing.T) {
	salt, _ := hex.DecodeString("000102030405060708090a0b0c0d0e0f")
	const want = "pbkdf2-sha256$600000$000102030405060708090a0b0c0d0e0f$ea262ea57a0a9cd22a7b913d07e1786f4960437f8c67792bc8e41b29d746712b"
	if got := hashWith("alice-secret", salt, 600000); got != want {
		t.Errorf("got %s, want %s", got, want)
	}
	if !Fits(want, "alice-secret") || Fits(want, "alice-secreT") {
		t.Error("the text of openssl does not fit")
	}
}

// A text that is not valid fits nothing, not even itself: a row with the password as it is is no way in.
func TestInvalid(t *testing.T) {
	salt, good := strings.Repeat("00", 16), strings.Repeat("00", 32)
	for _, stored := range []string{"", "alice-secret", "pbkdf2-sha256", "pbkdf2-sha256$1$" + salt,
		"pbkdf2-sha256$0$" + salt + "$" + good, "pbkdf2-sha256$-1$" + salt + "$" + good,
		"pbkdf2-sha256$60000001$" + salt + "$" + good, "pbkdf2-sha256$x$" + salt + "$" + good,
		"pbkdf2-sha256$1$" + salt + "$" + good + "$", "pbkdf2-sha256$1$" + salt + "$" + good[2:],
		"pbkdf2-sha256$1$" + salt + "$zz" + good[2:], "pbkdf2-sha1$1$" + salt + "$" + good,
		"pbkdf2-sha256$1$$" + good, "pbkdf2-sha256$1$" + salt + "$"} {
		if _, _, _, isValid := parse(stored); isValid {
			t.Errorf("%q is valid", stored)
		}
	}
	for _, stored := range []string{"", "alice-secret"} {
		if Fits(stored, stored) {
			t.Errorf("%q fits itself", stored)
		}
	}
}

// At most half of the CPUs work at a time.
func TestSlots(t *testing.T) {
	if got, want := cap(slots), max(1, runtime.GOMAXPROCS(0)/2); got != want {
		t.Errorf("%d slots, want %d", got, want)
	}
	for range cap(slots) {
		slots <- struct{}{}
	}
	done := make(chan string, 2)
	go func() { Fits("", ""); done <- "Fits" }()
	go func() { Hash(""); done <- "Hash" }()
	select {
	case name := <-done:
		t.Errorf("%s does not wait", name)
	case <-time.After(time.Second):
	}
	for range cap(slots) {
		<-slots
	}
	<-done
	<-done
}

// The model says that a token has this form.
func TestNewToken(t *testing.T) {
	seen := make(map[string]bool)
	for range 1000 {
		token := NewToken()
		if len(token) != 26 || strings.Trim(token, "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567") != "" {
			t.Errorf("the token %q", token)
		}
		if seen[token] {
			t.Errorf("the same token twice: %s", token)
		}
		seen[token] = true
	}
}

// BenchmarkFits is the time of one call.
func BenchmarkFits(b *testing.B) {
	stored := Hash("alice-secret")
	for b.Loop() {
		Fits(stored, "alice-secret")
	}
}

// BenchmarkFitsInvalid is the time for a user who does not exist.
func BenchmarkFitsInvalid(b *testing.B) {
	for b.Loop() {
		Fits("", "alice-secret")
	}
}

// BenchmarkFitsMany is the time for each call if 64 come at the same time.
func BenchmarkFitsMany(b *testing.B) {
	stored := Hash("alice-secret")
	for b.Loop() {
		var wg sync.WaitGroup
		for range 64 {
			wg.Go(func() { Fits(stored, "alice-secret") })
		}
		wg.Wait()
	}
	b.ReportMetric(float64(b.Elapsed().Milliseconds())/float64(64*b.N), "ms/call")
}

// What sha256sum computes.
func TestDigest(t *testing.T) {
	for token, want := range map[string]string{
		"":    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
		"abc": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
	} {
		if got := Digest(token); got != want {
			t.Errorf("the digest of %q is %s, and not %s", token, got, want)
		}
	}
}
