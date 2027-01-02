package shop_test

import (
	"bufio"
	"crypto/rand"
	"crypto/tls"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/shop"
	"github.com/iasakura/wandler/internal/testcert"
	"github.com/iasakura/wandler/tcp"
)

// serveShop starts a server with this provider on a new database, and logs alice in.
func serveShop(t *testing.T, provider shop.Provider) (check func(method, path, token, body string, status int, answer string) string, alice string) {
	t.Helper()
	start(t, rand.Text, unexpected(t))
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number := tcp.AddListener(l)
	t.Cleanup(func() { tcp.CloseListener(number) })
	s := shop.New(provider, lifetime, rand.Text, unexpected(t), wandler.NewHealth())
	go wandler.Serve(number, s, wandler.Config{})
	check = checker(t, func(method, path, token, body string) (int, string, string) {
		r, err := http.NewRequest(method, "http://"+l.Addr().String()+path, strings.NewReader(body))
		if err != nil {
			t.Fatal(err)
		}
		r.Header.Set("Cookie", "token="+token)
		resp, err := http.DefaultClient.Do(r)
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		got, err := io.ReadAll(resp.Body)
		if err != nil {
			t.Fatal(err)
		}
		cookie := ""
		for _, c := range resp.Cookies() {
			cookie = c.Value
		}
		return resp.StatusCode, string(got), cookie
	})
	return check, check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
}

// What the provider gets, byte for byte.
func TestCharge(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	got := make(chan string, 1)
	go func() {
		c, err := l.Accept()
		if err != nil {
			return
		}
		defer c.Close()
		r := bufio.NewReader(c)
		message := ""
		for !strings.HasSuffix(message, "}") {
			b, err := r.ReadByte()
			if err != nil {
				break
			}
			message += string(b)
		}
		got <- message
		io.WriteString(c, "HTTP/1.1 201 Created\r\ncontent-length: 20\r\n\r\n{\"state\":\"declined\"}")
	}()
	address := l.Addr().String()
	check, alice := serveShop(t, shop.Provider{Address: address, Key: "s3cret"})
	check("PUT", "/orders/k-1_a", alice, "250", 402, "declined\n")
	want := "PUT /charges/north/k-1_a HTTP/1.1\r\nhost: " + address + "\r\nauthorization: Bearer s3cret\r\n" +
		"content-type: application/json\r\ncontent-length: 16\r\n\r\n{\"amount\":\"250\"}"
	if message := <-got; message != want {
		t.Errorf("the provider got\n%q, not\n%q", message, want)
	}
}

// Only the status 200 or 201 and a whole response settle an order. Without that it waits, and the next PUT settles it.
func TestNoAnswer(t *testing.T) {
	var answer atomic.Pointer[func(w http.ResponseWriter)]
	var asked atomic.Int64
	address := serveCharges(t, func(w http.ResponseWriter, line string) {
		asked.Add(1)
		(*answer.Load())(w)
	})
	check, alice := serveShop(t, shop.Provider{Address: address, Key: providerKey})
	status := func(status int) func(http.ResponseWriter) {
		return func(w http.ResponseWriter) {
			w.WriteHeader(status)
			io.WriteString(w, `{"state":"paid"}`)
		}
	}
	paid := status(200)
	for name, first := range map[string]func(http.ResponseWriter){
		"202": status(202), "302": status(302), "402": status(402), "404": status(404), "500": status(500), "503": status(503),
		"cut off": func(w http.ResponseWriter) {
			w.Header().Set("Content-Length", "17") // one byte more than there is
			paid(w)
			http.NewResponseController(w).Flush()
			panic(http.ErrAbortHandler)
		},
		"cut-off-chunks": func(w http.ResponseWriter) {
			paid(w)
			http.NewResponseController(w).Flush()
			panic(http.ErrAbortHandler)
		},
	} {
		key := strings.ReplaceAll(name, " ", "-")
		answer.Store(&first)
		asked.Store(0)
		check("PUT", "/orders/"+key, alice, "5", 202, "pending\n")
		check("GET", "/orders/"+key, alice, "", 200, "placed 5\n")
		if n := asked.Load(); n != 1 {
			t.Errorf("%s: the provider was asked %d times", name, n)
		}
		answer.Store(&paid)
		check("PUT", "/orders/"+key, alice, "5", 200, "paid\n")
	}

	// The connection was used before, and the provider closes it instead of an answer. Then the shop does not know
	// whether the provider has got the request, and asks a second time.
	drops := func(w http.ResponseWriter) {
		answer.Store(&paid)
		panic(http.ErrAbortHandler)
	}
	answer.Store(&drops)
	asked.Store(0)
	check("PUT", "/orders/dropped", alice, "5", 200, "paid\n")
	if n := asked.Load(); n != 2 {
		t.Errorf("the provider was asked %d times after it had closed the connection", n)
	}
}

// The orders of a tenant are charged, whatever it is called, and those of two tenants apart.
func TestTenantNames(t *testing.T) {
	db, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	for i, tenant := range []string{"north shop", "north%20shop", "a/b", "a", "100%", "?x=1#y", "Zürich", "\x00\xff\r\n", "..%2f"} {
		db.Set("tenants", "alice", tenant)
		p.answer("charge "+tenant+" b 5\n", `{"state":"declined"}`)
		check("PUT", "/orders/b", alice, "5", 402, "declined\n")
		check("PUT", fmt.Sprint("/orders/b", i), alice, "5", 200, "paid\n")
		want := []string{"charge " + tenant + " b 5\n", fmt.Sprint("charge ", tenant, " b", i, " 5\n")}
		if got := p.calls(); !slices.Equal(got, want) {
			t.Errorf("the provider was asked %q, not %q", got, want)
		}
	}
}

// Over HTTPS the shop asks only a provider whose certificate the computer trusts.
func TestProviderTLS(t *testing.T) {
	dir := t.TempDir()
	trusted := testcert.NewAuthority(t)
	if err := os.WriteFile(filepath.Join(dir, "roots.pem"), trusted.PEM(), 0o600); err != nil {
		t.Fatal(err)
	}
	t.Setenv("SSL_CERT_FILE", filepath.Join(dir, "roots.pem")) // the process reads it at most once
	t.Setenv("SSL_CERT_DIR", dir)
	for _, c := range []struct {
		name      string
		authority *testcert.Authority
		status    int
		answer    string
		asked     int64
	}{
		{"trusted", trusted, 200, "paid\n", 1},
		{"not-trusted", testcert.NewAuthority(t), 202, "pending\n", 0},
	} {
		var asked atomic.Int64
		certificate, key := filepath.Join(dir, c.name+".pem"), filepath.Join(dir, c.name+"-key.pem")
		c.authority.Write(certificate, key, "127.0.0.1")
		pair, err := tls.LoadX509KeyPair(certificate, key)
		if err != nil {
			t.Fatal(err)
		}
		s := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			if _, ok := lineOf(t, r); ok {
				asked.Add(1)
				io.WriteString(w, `{"state":"paid"}`)
			}
		}))
		s.TLS = &tls.Config{Certificates: []tls.Certificate{pair}}
		s.Config.ErrorLog = nil
		s.StartTLS()
		t.Cleanup(s.Close)
		check, alice := serveShop(t, shop.Provider{Address: s.Listener.Addr().String(), TLS: true, Key: providerKey})
		check("PUT", "/orders/k", alice, "5", c.status, c.answer)
		if n := asked.Load(); n != c.asked {
			t.Errorf("%s: the provider was asked %d times", c.name, n)
		}
	}
}
