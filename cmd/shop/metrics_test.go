package main

import (
	"bytes"
	"io"
	"net/http"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// Both versions show the counters at the address metrics. This one writes a line for each response if the setting
// requests says so.
func TestMetrics(t *testing.T) {
	dir := t.TempDir()
	build := exec.Command("go", "build", "-o", dir, ".", "../shopv1")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	for _, c := range []struct {
		name      string
		arguments []string
		want      string // the end of the lines that the program writes, without the last column
	}{
		{"shop", nil, ""},
		{"shop", []string{"-requests=true"}, `method="POST" path="/login/alice" proto="HTTP/1.1" status=200 bytes=10`},
		{"shopv1", nil, ""},
	} {
		address, metrics := freeAddress(t), freeAddress(t)
		program := exec.Command(filepath.Join(dir, c.name),
			append([]string{"-listen=" + address, "-metrics=" + metrics}, c.arguments...)...)
		var written bytes.Buffer
		program.Stderr = &written
		if err := program.Start(); err != nil {
			t.Fatal(err)
		}
		get := func(url string) string {
			t.Helper()
			deadline := time.Now().Add(10 * time.Second)
			for {
				resp, err := http.Get(url)
				if err == nil {
					defer resp.Body.Close()
					text, _ := io.ReadAll(resp.Body)
					return string(text)
				}
				if time.Now().After(deadline) {
					t.Fatal(err)
				}
				time.Sleep(10 * time.Millisecond)
			}
		}
		get("http://" + metrics + "/metrics")
		resp, err := http.Post("http://"+address+"/login/alice?x=y", "text/plain", strings.NewReader("alice-secret"))
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		// Log is called after the response has left.
		want := "\nwandler_responses_total{code=\"200\"} 1\n"
		for deadline := time.Now().Add(10 * time.Second); !strings.Contains(get("http://"+metrics+"/metrics"), want); {
			if time.Now().After(deadline) {
				t.Fatalf("%s: no line %q in\n%s", c.name, want, get("http://"+metrics+"/metrics"))
			}
			time.Sleep(10 * time.Millisecond)
		}
		time.Sleep(100 * time.Millisecond) // the line is written after the response was counted
		program.Process.Kill()
		program.Wait()
		_, line, _ := strings.Cut(written.String(), " ")
		got, _, _ := strings.Cut(line, " ms=")
		if got != c.want || strings.Count(written.String(), "\n") > 1 {
			t.Errorf("%s %q wrote %q", c.name, c.arguments, written.String())
		}
	}
	out, err := exec.Command(filepath.Join(dir, "shop"), "-requests=yes").CombinedOutput()
	if err == nil || !strings.Contains(string(out), `requests: "yes" is neither true nor false`) {
		t.Errorf("%v: %s", err, out)
	}
}
