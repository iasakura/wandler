// Command password makes the text that the database keeps instead of a password (package secret). It reads the
// password from standard input, all of it: a newline at the end would be part of the password. Without any input it
// writes nothing and ends with the status 1, so that a command that fails before it does not make an empty password.
//
//	printf %s alice-secret | password
//	pbkdf2-sha256$600000$...
//
// Nothing is proved about it.
package main

import (
	"fmt"
	"io"
	"log"
	"os"

	"github.com/iasakura/wandler/secret"
)

func main() {
	password, err := io.ReadAll(os.Stdin)
	if err != nil {
		log.Fatal(err)
	}
	if len(password) == 0 {
		log.Fatal("password: there is no password on the standard input")
	}
	fmt.Println(secret.Hash(string(password)))
}
