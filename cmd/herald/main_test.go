package main

import (
	"io"
	"net"
	"testing"
	"time"
)

// announce sends the line "up" to the server at the address, and closes.
func TestAnnounce(t *testing.T) {
	l, err := net.Listen("tcp", "localhost:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	go announce(l.Addr().String())
	c, err := l.Accept()
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetReadDeadline(time.Now().Add(10 * time.Second))
	got, err := io.ReadAll(c)
	if err != nil || string(got) != "up\n" {
		t.Fatalf("got %q, %v", got, err)
	}
}

// Without a server at the address, announce returns.
func TestAnnounceNobody(t *testing.T) {
	l, err := net.Listen("tcp", "localhost:0")
	if err != nil {
		t.Fatal(err)
	}
	address := l.Addr().String()
	l.Close()
	announce(address)
}
