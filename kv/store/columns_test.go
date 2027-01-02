package store

import (
	"fmt"
	"maps"
	"math/rand"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"
	"unicode/utf8"
)

// undeclareAfter takes all declarations of a test back at its end: OpenPostgres makes the tables of all that is
// declared.
func undeclareAfter(t *testing.T) {
	declared.mu.Lock()
	defer declared.mu.Unlock()
	tables, sqlNames := maps.Clone(declared.tables), maps.Clone(declared.sqlNames)
	t.Cleanup(func() {
		declared.mu.Lock()
		defer declared.mu.Unlock()
		declared.tables, declared.sqlNames = tables, sqlNames
	})
}

// valueOfRow returns the value in kv of a row, from the plain forms of its columns but the key.
func valueOfRow(plains ...string) string {
	value := ""
	for _, plain := range plains {
		value += strconv.Itoa(len(plain)) + ":" + plain
	}
	return value
}

// everyKind has a column of each kind after the key, and an index of each.
func everyKind(name string) Shape {
	return Shape{Name: name, Columns: []ShapeColumn{{"id", ofText}, {"user", ofText}, {"total", ofInt}, {"end", ofTime},
		{"open", ofBool}}, Indexes: []uint64{1, 2, 3, 4}}
}

// randomPlains returns the plain forms of random values for the columns of everyKind but the key.
func randomPlains(rng *rand.Rand) []string {
	number := func(most int64) string {
		switch rng.Intn(8) {
		case 0:
			return "0"
		case 1:
			return fmt.Sprint(most)
		case 2:
			return fmt.Sprint(most - int64(rng.Intn(1000)))
		default:
			return fmt.Sprint(rng.Int63n(most) >> rng.Intn(62))
		}
	}
	return []string{randomText(rng), number(1<<63 - 1), number(lastSecond), fmt.Sprint(rng.Intn(2))}
}

// randomText returns a text that a column can have, often one with characters that mean something in SQL or in a value.
func randomText(rng *rand.Rand) string {
	text := ""
	for range rng.Intn(6) {
		switch rng.Intn(3) {
		case 0:
			text += []string{"", "'", `"`, `\`, `\x41`, "$1", ":", "3:abc", "/", "NULL", "é", "e\u0301", "\u2028", "😀",
				"\ufeff", "\ufffd", "\uffff", "\U0010ffff", " ", "\n", "\x01", "\x7f", "A", "a", "ß"}[rng.Intn(25)]
		case 1:
			text += string(rune(1 + rng.Intn(0x7f)))
		case 2:
			if r := rune(1 + rng.Intn(utf8.MaxRune)); utf8.ValidRune(r) {
				text += string(r)
			}
		}
	}
	return text
}

func TestParse(t *testing.T) {
	fields := everyKind("parse").relations()[0].fields
	good := [][]string{
		{"", "0", "0", "0"},
		{"anna", "42", "1767312000", "1"},
		{"4:anna", "9223372036854775807", "253402300799", "1"},
		{"日本", "10", "1", "0"},
	}
	rng := rand.New(rand.NewSource(1))
	for range 2000 {
		good = append(good, randomPlains(rng))
	}
	for _, want := range good {
		if got, isRow := parse(fields, valueOfRow(want...)); !isRow || !slices.Equal(got, want) {
			t.Errorf("parse(%q) = %q, %t", valueOfRow(want...), got, isRow)
		}
	}
	for _, value := range []string{
		"",
		"0:",
		"0:1:01:0",                // a field too few
		"0:1:01:01:00:",           // one too many
		"0:1:01:01:0x",            // something after the last
		"0:1:01:01:",              // the last is cut off
		"0:1:01:02:0",             // it is longer than the rest
		"0:1:01:01",               // it has no ":"
		"00:1:01:01:0",            // leading zeros of a length
		"+0:1:01:01:0",            //
		" 0:1:01:01:0",            //
		"-0:1:01:01:0",            //
		":1:01:01:0",              // no length
		"0x0:1:01:01:0",           //
		"1_0:aaaaaaaaaa1:01:01:0", //
		"18446744073709551616:1:01:01:0",
		"99999999999999999999999:1:01:01:0",
		valueOfRow("a\x00", "0", "0", "0"), // a zero byte
		valueOfRow("\xff", "0", "0", "0"),  // no UTF-8
		valueOfRow("\xc0\x80", "0", "0", "0"),
		valueOfRow("\xed\xa0\x80", "0", "0", "0"), // half of a pair of UTF-16
		valueOfRow("\xf4\x90\x80\x80", "0", "0", "0"),
		valueOfRow("é"[:1], "0", "0", "0"),
		valueOfRow("", "", "0", "0"),
		valueOfRow("", "007", "0", "0"),
		valueOfRow("", "-1", "0", "0"),
		valueOfRow("", "+1", "0", "0"),
		valueOfRow("", "1.0", "0", "0"),
		valueOfRow("", "1e3", "0", "0"),
		valueOfRow("", " 1", "0", "0"),
		valueOfRow("", "１", "0", "0"), // a digit, but not of ASCII
		valueOfRow("", "9223372036854775808", "0", "0"),
		valueOfRow("", "18446744073709551615", "0", "0"),
		valueOfRow("", "0", "253402300800", "0"),
		valueOfRow("", "0", "-1", "0"),
		valueOfRow("", "0", "infinity", "0"),
		valueOfRow("", "0", "0", "2"),
		valueOfRow("", "0", "0", "t"),
		valueOfRow("", "0", "0", ""),
	} {
		if got, isRow := parse(fields, value); isRow {
			t.Errorf("parse(%q) = %q", value, got)
		}
	}
	if _, isRow := parse(nil, ""); !isRow {
		t.Error("the value of a table with only a key is no row")
	}
	if _, isRow := parse(nil, "0:"); isRow {
		t.Error("a value for a table with only a key is a row")
	}
	if _, isRow := parse(fields[:1], "0"); isRow {
		t.Error("a length without a colon is a field")
	}
	// Whatever is changed in a value, parse only lets through what it gives back.
	for range 20000 {
		value := []byte(valueOfRow(randomPlains(rng)...))
		switch at := rng.Intn(len(value)); rng.Intn(3) {
		case 0:
			value[at] = byte(rng.Intn(256))
		case 1:
			value = slices.Delete(value, at, at+1)
		case 2:
			value = slices.Insert(value, at, "0123456789:"[rng.Intn(11)])
		}
		if plains, isRow := parse(fields, string(value)); isRow && valueOfRow(plains...) != string(value) {
			t.Errorf("parse(%q) = %q", value, plains)
		}
	}
}

// Where the rows of a table of kv are, and what the columns of a row have there.
func TestLocate(t *testing.T) {
	undeclareAfter(t)
	shape := everyKind("located")
	Declare(shape)
	d := declared.tables["located"]
	value := valueOfRow("anna", "7", "9", "1")
	for _, test := range []struct {
		table, key, value string
		want              string // the name of the relation and the plain forms, or what is wrong
	}{
		{"located", "k", value, `"located" ["k" "anna" "7" "9" "1"]`},
		{"located/user/anna", "k", value, `"located_by_user" ["anna" "k" "7" "9" "1"]`},
		{"located/total/7", "k", value, `"located_by_total" ["7" "k" "anna" "9" "1"]`},
		{"located/end/9", "k", value, `"located_by_end" ["9" "k" "anna" "7" "1"]`},
		{"located/open/1", "k", value, `"located_by_open" ["1" "k" "anna" "7" "9"]`},
		{"located/user/a/b", "", valueOfRow("a/b", "7", "9", "1"), `"located_by_user" ["a/b" "" "7" "9" "1"]`},
		{"located/user/", "k", valueOfRow("", "7", "9", "1"), `"located_by_user" ["" "k" "7" "9" "1"]`},
		{"located/user/otto", "k", value, "no row"},
		{"located/total/07", "k", value, "no row"},
		{"located/total/", "k", value, "no row"},
		{"located/open/2", "k", value, "no row"},
		{"located/user/\xff", "k", valueOfRow("\xff", "7", "9", "1"), "no row"},
		{"located", "\xff", value, "no row"},
		{"located", "a\x00", value, "no row"},
		{"located", "k", "anna", "no row"},
		{"located/", "k", value, "nowhere"},
		{"located/user", "k", value, "nowhere"},
		{"located/id/k", "k", value, "nowhere"},
		{"located/users/anna", "k", value, "nowhere"},
		{"located//", "k", value, "nowhere"},
	} {
		got := "nowhere"
		if in, err := d.locate(test.table); err == nil {
			got = "no row"
			if row, isRow := in.row(test.key, test.value); isRow {
				got = fmt.Sprintf("%s %q", in.name, row)
			}
		}
		if got != test.want {
			t.Errorf("%q, key %q, value %q: %s, not %s", test.table, test.key, test.value, got, test.want)
		}
	}
}

func TestDeclareRefuses(t *testing.T) {
	undeclareAfter(t)
	text := []ShapeColumn{{"id", ofText}, {"user", ofText}}
	problem := func(shape Shape) (problem string) {
		defer func() {
			if p := recover(); p != nil {
				problem = p.(string)
			}
		}()
		Declare(shape)
		return ""
	}
	long := strings.Repeat("a", 60)
	for _, test := range []struct {
		shape Shape
		want  string // in the message of the panic, or "" for none
	}{
		{Shape{"refused", text, []uint64{1}}, ""},
		{Shape{"refused", slices.Clone(text), []uint64{1}}, ""},
		{Shape{"refused", text, nil}, "other columns"},
		{Shape{"refused", text[:1], nil}, "other columns"},
		{Shape{"refused_2", text[:1], nil}, ""},
		{Shape{"refused_by_user", text, nil}, `"refused_by_user" is an SQL table of "refused"`},
		{Shape{long, text, nil}, ""},
		{Shape{long + "b", text, []uint64{1}}, "more than 63 bytes"},
		{Shape{strings.Repeat("a", 64), text, nil}, "more than 63 bytes"},
		{Shape{"", text, nil}, "lower-case"},
		{Shape{"Orders", text, nil}, "lower-case"},
		{Shape{"1st", text, nil}, "lower-case"},
		{Shape{"_a", text, nil}, "lower-case"},
		{Shape{"a/b", text, nil}, "lower-case"},
		{Shape{"a-b", text, nil}, "lower-case"},
		{Shape{"a\"b", text, nil}, "lower-case"},
		{Shape{"é", text, nil}, "lower-case"},
		{Shape{"none", nil, nil}, "first column"},
		{Shape{"none", []ShapeColumn{{"id", ofInt}}, nil}, "first column"},
		{Shape{"none", []ShapeColumn{{"id", ofText}, {"id", ofInt}}, nil}, "two columns"},
		{Shape{"none", []ShapeColumn{{"id", ofText}, {"User", ofInt}}, nil}, "no name"},
		{Shape{"none", []ShapeColumn{{"id", ofText}, {"", ofInt}}, nil}, "no name"},
		{Shape{"none", []ShapeColumn{{"id", ofText}, {"xmin", ofInt}}, nil}, "no name"},
		{Shape{"none", []ShapeColumn{{"id", ofText}, {"a", ofBytes}}, nil}, "kind 4"},
		{Shape{"none", text, []uint64{0}}, "the column 0"},
		{Shape{"none", text, []uint64{2}}, "the column 2"},
		{Shape{"none", text, []uint64{1, 1}}, "two indexes"},
	} {
		if got := problem(test.shape); (got == "") != (test.want == "") || !strings.Contains(got, test.want) {
			t.Errorf("Declare(%+v): %q, not %q", test.shape, got, test.want)
		}
	}
	// A name that a Postgres has used as one of kv, in any of these forms, stays so.
	for name, table := range map[string]string{"used": "used", "used_2": "used_2/user/anna", "used_3": "used_3/"} {
		if in, err := (&Postgres{Table: "kv"}).locate(table); err != nil || in.isDeclared {
			t.Errorf("locate(%q) = %+v, %v", table, in, err)
		}
		if got := problem(Shape{name, text, nil}); !strings.Contains(got, "used it before") {
			t.Errorf("Declare after the use of %q: %q", table, got)
		}
	}
	// The shape of a declaration is a copy.
	columns := slices.Clone(text)
	Declare(Shape{"copied", columns, nil})
	columns[1].Name = "other"
	if got := problem(Shape{"copied", text, nil}); got != "" {
		t.Errorf("after a change of the slice: %q", got)
	}
}

// useWithout makes s use a declared table as if it were there, in a test without a database.
func (s *Postgres) useWithout(name string) {
	d := declared.tables[name]
	u := &use{done: make(chan struct{})}
	close(u.done)
	s.uses.of = map[*declaration]*use{d: u}
	s.uses.relations = d.relations
}

// Nothing of a key or a value of a declared table is in the text of a transaction as it is.
func TestTransactionQuotesDeclared(t *testing.T) {
	undeclareAfter(t)
	const evil = `'); DROP TABLE kv; --`
	Declare(everyKind("quotes"))
	s := &Postgres{Table: "kv"}
	s.useWithout("quotes")
	value := valueOfRow(evil, "1", "2", "0")
	for _, table := range []string{"quotes", "quotes/user/" + evil, "quotes/total/1", "quotes/total/" + evil,
		"quotes/" + evil} {
		text := s.transaction([]Read{{Table: table, Key: evil, Value: evil, Found: true}},
			[]Page{{Table: table, After: evil, Limit: 2, Rows: []Row{{evil, evil}}}, {Table: table, After: evil}},
			[]Write{{Table: table, Key: evil, Value: value}, {Table: table, Key: evil, Value: evil},
				{Table: table, Key: evil, Delete: true}})
		if strings.Contains(text, "DROP") {
			t.Errorf("%q: %s", table, text)
		}
		if bad := regexp.MustCompile(`decode\('[0-9a-f]*[^0-9a-f']`).FindString(text); bad != "" {
			t.Errorf("%q: %q is in %s", table, bad, text)
		}
		// It can never be committed, and says so before the first statement that writes.
		first := strings.Index(text, "EXECUTE "+declared.tables["quotes"].relations[0].statement(put))
		if at := strings.Index(text, refuse+";"); at < 0 || first >= 0 && first < at {
			t.Errorf("%q: the transaction is not refused: %s", table, text)
		}
	}
}
