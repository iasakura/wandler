package settings

import "testing"

func TestLookup(t *testing.T) {
	arguments := readArguments([]string{
		"-first=not-read", "-checker=a:1", "--listen=b:2", "-checker=c:3", "-empty=", "plain=x",
		"-flag", "-with=equals=inside", "-=nameless",
	})
	environment := readEnvironment([]string{
		"CHECKER=from-environment", "MAX_BODY=10", "NOVALUE", "listen=lower-case",
	})
	for _, c := range []struct{ name, want string }{
		// the last argument with the name
		{"checker", "c:3"},
		{"listen", "b:2"},
		// an argument that sets the empty value is not the environment's
		{"empty", ""},
		// the environment, where no argument has the name
		{"max-body", "10"},
		{"MAX_BODY", "10"},
		// not set
		{"first", ""},
		{"plain", ""},
		{"flag", ""},
		{"novalue", ""},
		{"with", "equals=inside"},
		{"", "nameless"},
		{"absent", ""},
	} {
		if got := lookup(arguments, environment, c.name); got != c.want {
			t.Errorf("%q: got %q, want %q", c.name, got, c.want)
		}
	}
}

// The model has an answer for every name, and the same one every time.
func TestGet(t *testing.T) {
	for _, name := range []string{"", "checker", "-", "=", "\x00", "a\nb", "é"} {
		if first, second := Get(name), Get(name); first != second {
			t.Errorf("%q: %q and then %q", name, first, second)
		}
	}
	if got := readArguments(nil); len(got) != 0 {
		t.Errorf("no command line: %v", got)
	}
}
