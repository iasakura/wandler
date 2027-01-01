package wandler

import (
	"bufio"
	"io"
	"net"
	"strings"
	"testing"
)

// answerer is a server that reads a line on each connection and then calls answer.
func answerer(t *testing.T, answer func(c net.Conn, line string)) (address string) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				defer c.Close()
				if line, err := bufio.NewReader(c).ReadString('\n'); err == nil {
					answer(c, line)
				}
			}()
		}
	}()
	return l.Addr().String()
}

func TestAskLine(t *testing.T) {
	long := strings.Repeat("a", 99)
	address := answerer(t, func(c net.Conn, line string) {
		switch line {
		case "pieces\n":
			for _, piece := range []string{"o", "ne", "\n"} {
				io.WriteString(c, piece)
			}
		case "99\n":
			io.WriteString(c, long+"\n")
		case "100\n":
			io.WriteString(c, long+"a")
			io.Copy(io.Discard, c) // the client does not wait for more
		case "cut off\n":
			io.WriteString(c, "half a li")
		case "nothing\n":
		default:
			io.WriteString(c, "you said "+line)
		}
	})
	for _, c := range []struct {
		message, answer string
		ok              bool
	}{
		{"hello\n", "you said hello\n", true},
		{"pieces\n", "one\n", true},
		{"99\n", long + "\n", true},
		{"100\n", "", false},
		{"cut off\n", "", false},
		{"nothing\n", "", false},
	} {
		if answer, ok := AskLine(address, c.message); answer != c.answer || ok != c.ok {
			t.Errorf("%q: %q, %v, not %q, %v", c.message, answer, ok, c.answer, c.ok)
		}
	}

	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	l.Close()
	if answer, ok := AskLine(l.Addr().String(), "hello\n"); answer != "" || ok {
		t.Errorf("no server: %q, %v", answer, ok)
	}
}
