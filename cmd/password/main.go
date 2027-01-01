// Command password makes the text that the database keeps instead of a password (package secret). It reads the
// password from standard input, all of it: a newline at the end would be part of the password.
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
	fmt.Println(secret.Hash(string(password)))
}
