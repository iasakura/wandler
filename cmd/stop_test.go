package cmd_test

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"os/exec"
	"path/filepath"
	"syscall"
	"testing"
	"time"
)

const address = "localhost:8080" // where the programs listen

// The programs answer the requests that have begun to arrive when they get SIGTERM, and then end.
func TestStop(t *testing.T) {
	dir := t.TempDir()
	names := []string{"docs", "docsdb", "docssnap"}
	build := exec.Command("go", "build", "-o", dir, "./docs", "./docsdb", "./docssnap")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	for _, name := range names {
		t.Run(name, func(t *testing.T) { testStop(t, filepath.Join(dir, name)) })
	}
}

func testStop(t *testing.T, program string) {
	if c, err := net.Dial("tcp", address); err == nil {
		c.Close()
		t.Skipf("%s is in use", address)
	}
	server := exec.Command(program)
	server.Stderr = t.Output()
	if err := server.Start(); err != nil {
		t.Fatal(err)
	}
	ended := make(chan error, 1)
	go func() { ended <- server.Wait() }()
	t.Cleanup(func() { server.Process.Kill() })

	// Each client gets a response, and then sends a request up to the middle of its head. The first
	// response shows that the server has taken the connection from the operating system.
	const clients = 100
	conns := make([]net.Conn, clients)
	readers := make([]*bufio.Reader, clients)
	for i := range conns {
		conns[i] = dial(t, ended)
		defer conns[i].Close()
		readers[i] = bufio.NewReader(conns[i])
		fmt.Fprint(conns[i], "GET /docs/plan HTTP/1.1\r\nHost: x\r\n\r\nGET /docs/plan HTTP/1.1\r\nHo")
		if status, err := readResponse(readers[i]); err != nil || status != 403 {
			t.Fatalf("status %d, %v", status, err)
		}
	}
	time.Sleep(100 * time.Millisecond) // the second requests arrive

	if err := server.Process.Signal(syscall.SIGTERM); err != nil {
		t.Fatal(err)
	}
	for end := time.Now().Add(10 * time.Second); dials(); time.Sleep(10 * time.Millisecond) {
		if time.Now().After(end) {
			t.Fatal("the program still listens")
		}
	}
	unanswered := 0
	for i, c := range conns {
		fmt.Fprint(c, "st: x\r\n\r\n")
		if status, err := readResponse(readers[i]); err != nil || status != 403 {
			unanswered++
		}
	}
	if unanswered != 0 {
		t.Errorf("%d of %d requests have no response", unanswered, clients)
	}
	select {
	case err := <-ended:
		if err != nil {
			t.Error(err)
		}
	case <-time.After(10 * time.Second):
		t.Error("the program does not end")
	}
}

// dial connects to the program, which may not listen yet.
func dial(t *testing.T, ended chan error) net.Conn {
	t.Helper()
	for end := time.Now().Add(10 * time.Second); time.Now().Before(end); time.Sleep(10 * time.Millisecond) {
		select {
		case err := <-ended:
			t.Fatalf("the program has ended: %v", err)
		default:
		}
		if c, err := net.Dial("tcp", address); err == nil {
			c.SetDeadline(time.Now().Add(30 * time.Second))
			return c
		}
	}
	t.Fatal("the program does not listen")
	return nil
}

func dials() bool {
	c, err := net.Dial("tcp", address)
	if err != nil {
		return false
	}
	c.Close()
	return true
}

func readResponse(r *bufio.Reader) (int, error) {
	response, err := http.ReadResponse(r, nil)
	if err != nil {
		return 0, err
	}
	defer response.Body.Close()
	_, err = io.ReadAll(response.Body)
	return response.StatusCode, err
}
