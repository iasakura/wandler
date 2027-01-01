//go:build unix

package wandler

import (
	"crypto/tls"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
)

// BenchmarkAsk sends requests to a server of net/http, one after the other: with Ask, and with the client
// of net/http. The server ends each connection after one response, or not. cpu-ns/op is the CPU time of
// the client and of the server together.
func BenchmarkAsk(b *testing.B) {
	body := strings.Repeat("x", 100)
	certificate := tlsFor(b, trustForAsk(b), "127.0.0.1")
	for _, scheme := range []string{"http", "https"} {
		for _, connections := range []string{"new", "kept"} {
			s := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if connections == "new" {
					w.Header().Set("Connection", "close")
				}
				io.WriteString(w, body)
			}))
			if scheme == "https" {
				s.TLS = certificate
				s.StartTLS()
			} else {
				s.Start()
			}
			name := scheme + "/connections=" + connections
			run := func(client string, ask func() (status int, answer string)) {
				b.Run(name+"/client="+client, func(b *testing.B) {
					start := cpuTime(b)
					for b.Loop() {
						if status, answer := ask(); status != 200 || answer != body {
							b.Fatalf("status %d, %d bytes", status, len(answer))
						}
					}
					b.ReportMetric(float64(cpuTime(b)-start)/float64(b.N), "cpu-ns/op")
				})
			}
			r := &Request{Method: "GET", Target: "/", Fields: []Field{{"Authorization", "Bearer x"}}}
			run("wandler", func() (int, string) {
				answer, ok := Ask(address(s), r, AskConfig{TLS: scheme == "https"})
				if !ok {
					return 0, ""
				}
				return int(answer.Status), answer.Body
			})
			client := &http.Client{Transport: &http.Transport{TLSClientConfig: &tls.Config{}}}
			run("nethttp", func() (int, string) {
				r, err := http.NewRequest("GET", s.URL, nil)
				if err != nil {
					return 0, err.Error()
				}
				r.Header.Set("Authorization", "Bearer x")
				answer, err := client.Do(r)
				if err != nil {
					return 0, err.Error()
				}
				defer answer.Body.Close()
				data, _ := io.ReadAll(answer.Body)
				return answer.StatusCode, string(data)
			})
			client.CloseIdleConnections()
			s.Close()
		}
	}
}
