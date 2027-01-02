package json

import (
	"bytes"
	stdjson "encoding/json"
	"fmt"
	"math"
	"math/rand"
	"reflect"
	"strconv"
	"strings"
	"testing"
	"unicode/utf16"
	"unicode/utf8"
)

// The texts of the two tests below follow the cases of JSONTestSuite
// (https://github.com/nst/JSONTestSuite). Those of which the suite says that a parser is free are in
// one of them, by the choices of Wandler/Json/Meaning.lean.

func TestAccepted(t *testing.T) {
	for _, text := range []string{
		"null", "true", "false", "0", "-0", "123", `""`, `" "`, "[]", "{}", " [] ", "\t\n\r [ \t\n\r ] \t\n\r ",
		"[[]   ]", `[""]`, `["a"]`, "[false]", `[null, 1, "1", {}]`, "[null]", "[1\n]", " [1]", "[1,null,null,null,2]",
		"[2] ", "-0.1", "[123e65]", "[0e+1]", "[0e1]", "[ 4]", "[-0.000000000000000000000000000000000001]",
		"[20e1]", "[-0]", "[-123]", "[-1]", "[1E22]", "[1E-2]", "[1E+2]", "[123e45]", "[123.456e78]",
		"[1e-2]", "[1e+2]", "[123.456789]", "1e999999999999", "-1e-999999999999", "1.000000000000000000000000000001",
		"100000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
		`{"asd":"sdf", "dfg":"fgh"}`, `{"asd":"sdf"}`, `{"":0}`, `{"foo\u0000bar": 42}`, `{ "min": -1.0e+28, "max": 1.0e+28 }`,
		`{"x":[{"id": "xxxx"}], "id": "yyyy"}`, `{"a":[]}`, "{\n\"a\": \"b\"\n}", `{"a": 1, "A": 2}`,
		`["\u0060\u012a\u12AB"]`, `["\uD801\udc37"]`, `["\ud83d\ude39\ud83d\udc8d"]`, `["\"\\\/\b\f\n\r\t"]`,
		`["\\u0000"]`, `["\""]`, `["a/*b*/c/*d//e"]`, `["\\a"]`, `["\\n"]`, `["\u0012"]`, `["\uFFFF"]`,
		`["\uDBFF\uDFFF"]`, `["new\u00A0line"]`, `["\u0000"]`, `["\u002c"]`, `["\uD834\uDd1e"]`, `["\u0821"]`,
		`["\u0123"]`, `["\u0061\u30af\u30EA\u30b9"]`, `["new\u000Aline"]`, `["\uA66D"]`, `["\u005C"]`, `["\u0022"]`,
		`["\u200B"]`, `["\u2064"]`, `["\uFDD0"]`, `["\uFFFE"]`, `["\uDBFF\uDFFE"]`, `["\uD83F\uDFFE"]`,
		"[\"\xe2\x82\xac\xf0\x9d\x84\x9e\"]", "[\"\xf4\x8f\xbf\xbf\"]", "[\"\x7f\"]", "[\"\xef\xbf\xbf\"]", "[\"\u2028\u2029\"]",
		"[\"\xed\x9f\xbf\xee\x80\x80\"]", "[\"\xe0\xa0\x80\xf0\x90\x80\x80\xc2\x80\xdf\xbf\"]",
		strings.Repeat("[", 128) + strings.Repeat("]", 128),
		strings.Repeat(`{"":`, 128) + "0" + strings.Repeat("}", 128),
	} {
		check(t, text, true)
	}
}

func TestRefused(t *testing.T) {
	for _, text := range []string{
		"", " ", "[1 true]", "[a\xe5]", `["": 1]`, `[""],`, "[,1]", "[1,,2]", `["x",,]`, `["x"]]`, `["",]`, `["x"`, "[x",
		"[3[4]]", "[1:2]", "[,]", "[-]", "[   , \"\"]", "[\"a\",\n4\n,1,", "[1,]", "[*]", `[""`, "[1,", "[1,\n1\n,1", "[{}",
		"[fals]", "[nul]", "[tru]", "nul", "nullx", "null null", "True", "TRUE", "[True]", "123\x00", "[-01]", "[-1.0.]", "[-2.]",
		"[-NaN]", "[.-1]", "[.2e-3]", "[0.1.2]", "[0.3e+]", "[0.3e]", "[0.e1]", "[0E+]", "[0E]", "[0e+]", "[0e]", "[1.0e+]",
		"[1.0e-]", "[1.0e]", "[1 000.0]", "[1eE2]", "[2.e+3]", "[2.e-3]", "[2.e3]", "[9.e+]", "[Inf]", "[NaN]", "[+1]", "[++1234]",
		"[+Inf]", "[1+2]", "[0x1]", "[0x42]", "[Infinity]", "[0e+-1]", "[-123.123foo]", "[-Infinity]", "[-foo]", "[- 1]",
		"[-012]", "[-.123]", "[-1x]", "[1ea]", "[1.]", "[.123]", "[1.2a-3]", "[1.8011670033376514H-308]", "[012]", "01", "1_000", "-",
		"[\"x\", truth]", `{[: "x"}`, `{"x", null}`, `{"x"::"b"}`, `{"a":"a" 123}`, `{key: 'value'}`, `{"a" b}`, `{:"b"}`,
		`{"a" "b"}`, `{"a":`, `{"a"`, `{1:1}`, `{9999E9999:1}`, `{null:null,null:null}`, `{"id":0,,,,,}`, `{'a':0}`, `{"id":0,}`,
		`{"a":"b"}/**/`, `{"a":"b"}//`, `{"a":"b",,"c":"d"}`, `{a: "b"}`, `{"a":"a`, `{ "foo" : "bar", "a" }`, `{"a":"b"}#`, "{", "[", "{}}",
		`["\uD800\"]`, `["\uD800\u"]`, `["\uD800\u1"]`, `["\uD800\u1x"]`, `[é]`, `["\x00"]`, `["\\\"]`, "[\"\\\t\"]", `["\🌀"]`,
		`["\"]`, `["\u00A"]`, `["\uD834\uDd"]`, `["\uD800\uD800\x"]`, `["\u` + "\xe5" + `"]`, `["\a"]`, `["\uqqqq"]`, `[\u0020"asd"]`,
		`[\n]`, `"`, `['single quote']`, "abc", `["\`, "[\"a\x00a\"]", "[\"new\nline\"]", "[\"\t\"]", "\"\x1f\"", `"\UA66D"`, `""x`, `"\`, `"\u`,
		"<.>", "[<null>]", "[1]x", "[1]]", `["asd]`, "aå", "{\"a\": true} \"x\"", `["a"` + "\x00]", "[][]", "]", `{"a":/*comment*/"b"}`,
		`{"a": true, "b"`, "[\f]", "[\u2060]", "[\u00a0]", "\ufeff", "&", "{,", "{]", "[}", `["a`, `{"a`, "[\"\\{[\"\\{[\"\\{",
		// The grammar allows the texts from here on.
		`{"a":"b","a":"c"}`, `{"a":"b","a":"b"}`, `{"a":1,"b":2,"\u0061":3}`, `[{"":1,"":2}]`, `{"a":{"b":1,"b":2}}`,
		`["\uDADA"]`, `["\uD888\u1234"]`, `["\uD800\n"]`, `["\uDd1ea"]`, `["\uD800\uD800\n"]`, `["\ud800"]`, `["\ud800abc"]`,
		`["\uDd1e\uD834"]`, `["\uDFAA"]`, `["\udc00\ud800"]`, `{"\ud800": 1}`,
		strings.Repeat("[", 129) + strings.Repeat("]", 129), strings.Repeat("[", 100000), strings.Repeat(`[{"":`, 50000),
		strings.Repeat(`{"":`, 129) + "0" + strings.Repeat("}", 129),
		// These are not in UTF-8 (8.1), or have a byte order mark.
		"[\"\xff\"]", "[\"\xe0\xff\"]", "[\"\xed\xa0\x80\"]", "[\"\xf4\xbf\xbf\xbf\"]", "[\"\x81\"]", "[\"\xc0\xaf\"]", "[\"\xe6\x97\xa5\xd1\x88\xfa\"]",
		"[\"\xfc\x83\xbf\xbf\xbf\xbf\"]", "[\"\xfc\x80\x80\x80\x80\x80\"]", "[\"\xe9\"]", "[\"\xf0\x80\x80\x80\"]", "[\"\xf4\x90\x80\x80\"]",
		"[\"\xe0\x9f\xbf\"]", "[\"\xc1\xbf\"]", "[\"\xf0\x8f\xbf\xbf\"]", "[\"\xe2\x82\"]", "\"\xe2\x82", "\"\xf0\x9d\x84", "\ufeff[]", "\ufeff{}", "\xef\xbb{}",
		"\xff\xfe[\x00\"\x00\xe9\x00\"\x00]\x00", "\x00[\x00\"\x00\xe9\x00\"\x00]",
	} {
		check(t, text, false)
	}
}

// check parses text, and compares the result with that of encoding/json.
func check(t *testing.T, text string, accepted bool) {
	t.Helper()
	v, ok := Parse(text)
	if ok != accepted {
		t.Errorf("Parse(%.200q): accepted is %t", text, ok)
	}
	if want := allowed(text); ok != want {
		t.Errorf("Parse(%.200q) is %t, and by encoding/json it should be %t", text, ok, want)
	}
	if !ok {
		return
	}
	if got, want := toAny(v), stdParse(t, text); !reflect.DeepEqual(got, want) {
		t.Errorf("Parse(%.200q) is %v, not %v", text, got, want)
	}
	// What is written is read as the same value.
	encoded := v.Encode()
	if again, ok := Parse(encoded); !ok || !reflect.DeepEqual(toAny(again), toAny(v)) || again.Encode() != encoded {
		t.Errorf("%.200q is written as %.200q, and read again as %v", text, encoded, toAny(again))
	}
}

// allowed says with the help of encoding/json whether Parse should accept text. encoding/json checks the
// grammar. It accepts all that Parse refuses for another reason.
func allowed(text string) bool {
	return stdjson.Valid([]byte(text)) && utf8.ValidString(text) && pairedSurrogates(text) && distinctNames(text)
}

// pairedSurrogates says whether both halves of each surrogate pair are in a text that has the grammar of
// JSON. There is no reverse solidus outside of strings in it.
func pairedSurrogates(text string) bool {
	unit := func(i int) uint16 {
		n, _ := strconv.ParseUint(text[i+2:i+6], 16, 16)
		return uint16(n)
	}
	for i := 0; i < len(text); i++ {
		if text[i] != '\\' {
			continue
		}
		if text[i+1] != 'u' {
			i++
			continue
		}
		if u := unit(i); utf16.IsSurrogate(rune(u)) {
			if !strings.HasPrefix(text[i+6:], `\u`) || utf16.DecodeRune(rune(u), rune(unit(i+6))) == utf8.RuneError {
				return false
			}
			i += 6
		}
		i += 5
	}
	return true
}

// distinctNames says whether the names in each object of a JSON text differ, and the depth is small
// enough.
func distinctNames(text string) bool {
	type object struct {
		names  map[string]bool // nil for an array
		isName bool            // whether a name or the end comes next
	}
	var open []*object
	value := func() {
		if len(open) > 0 {
			open[len(open)-1].isName = true
		}
	}
	d := stdjson.NewDecoder(strings.NewReader(text))
	d.UseNumber()
	for {
		token, err := d.Token()
		if err != nil {
			return true
		}
		if token == stdjson.Delim('{') {
			open = append(open, &object{names: map[string]bool{}, isName: true})
		} else if token == stdjson.Delim('[') {
			open = append(open, &object{})
		} else if token == stdjson.Delim('}') || token == stdjson.Delim(']') {
			open = open[:len(open)-1]
			value()
		} else if len(open) > 0 && open[len(open)-1].names != nil && open[len(open)-1].isName {
			last := open[len(open)-1]
			if last.names[token.(string)] {
				return false
			}
			last.names[token.(string)] = true
			last.isName = false
		} else {
			value()
		}
		if uint64(len(open)) > MaxDepth {
			return false
		}
	}
}

func stdParse(t *testing.T, text string) any {
	t.Helper()
	d := stdjson.NewDecoder(strings.NewReader(text))
	d.UseNumber()
	var v any
	if err := d.Decode(&v); err != nil {
		t.Fatalf("encoding/json refuses %q: %v", text, err)
	}
	return v
}

// toAny returns v in the form in which encoding/json has values.
func toAny(v Value) any {
	if v.IsNull() {
		return nil
	}
	if b, ok := v.AsBool(); ok {
		return b
	}
	if s, ok := v.AsString(); ok {
		return s
	}
	if n, ok := v.AsNumber(); ok {
		return stdjson.Number(n)
	}
	if elements, ok := v.AsArray(); ok {
		array := make([]any, 0)
		for _, e := range elements {
			array = append(array, toAny(e))
		}
		return array
	}
	members, _ := v.AsObject()
	object := make(map[string]any)
	for _, m := range members {
		object[m.Name] = toAny(m.Value)
	}
	return object
}

// randomText returns a text that is mostly JSON.
func randomText(r *rand.Rand, depth int) string {
	space := func() string {
		if r.Intn(4) != 0 {
			return ""
		}
		return strings.Repeat(string(" \t\r\n"[r.Intn(4)]), 1+r.Intn(3))
	}
	kind := r.Intn(10)
	if depth == 0 {
		kind = r.Intn(6)
	}
	var b strings.Builder
	b.WriteString(space())
	switch kind {
	case 0:
		b.WriteString([]string{"null", "true", "false"}[r.Intn(3)])
	case 1, 2:
		b.WriteString([]string{"", "-"}[r.Intn(2)])
		b.WriteString([]string{"0", strconv.Itoa(r.Intn(1000)), strconv.FormatUint(r.Uint64(), 10)}[r.Intn(3)])
		if r.Intn(3) == 0 {
			b.WriteString("." + strconv.Itoa(r.Intn(1000)))
		}
		if r.Intn(3) == 0 {
			b.WriteString([]string{"e", "E", "e+", "E-"}[r.Intn(4)] + strconv.Itoa(r.Intn(400)))
		}
	case 3, 4, 5:
		b.WriteString(randomString(r))
	case 6, 7:
		b.WriteString("[" + space())
		for i := r.Intn(5); i > 0; i-- {
			b.WriteString(randomText(r, depth-1))
			if i > 1 {
				b.WriteString(",")
			}
		}
		b.WriteString("]")
	default:
		b.WriteString("{" + space())
		n := r.Intn(5)
		if r.Intn(10) == 0 {
			n = r.Intn(30)
		}
		for i := n; i > 0; i-- {
			name := randomString(r)
			if r.Intn(2) == 0 {
				name = strconv.Quote(strconv.Itoa(r.Intn(1 << r.Intn(20))))
			}
			b.WriteString(space() + name + space() + ":" + randomText(r, depth-1))
			if i > 1 {
				b.WriteString(",")
			}
		}
		b.WriteString("}")
	}
	b.WriteString(space())
	return b.String()
}

func randomString(r *rand.Rand) string {
	var b strings.Builder
	b.WriteString(`"`)
	for i := r.Intn(8); i > 0; i-- {
		switch r.Intn(12) {
		case 0:
			b.WriteString(`\` + string(`"\/bfnrt`[r.Intn(8)]))
		case 1:
			fmt.Fprintf(&b, `\u%04x`, r.Intn(0x10000))
		case 2:
			high, low := utf16.EncodeRune(rune(0x10000 + r.Intn(0x100000)))
			fmt.Fprintf(&b, `\u%04x\u%04X`, high, low)
		case 3:
			b.WriteRune(rune(r.Intn(0x110000)))
		case 4:
			b.WriteRune(rune(0x80 + r.Intn(0x1000)))
		default:
			b.WriteByte("abcdefghijklmnopqrstuvwxyz0123456789 /:,[]{}"[r.Intn(44)])
		}
	}
	return b.String() + `"`
}

// Texts at random, and the same with a few bytes changed.
func TestRandomTexts(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	accepted := 0
	for range 40000 {
		text := randomText(r, 4)
		if r.Intn(2) == 0 {
			b := []byte(text)
			for range 1 + r.Intn(2) {
				i := r.Intn(len(b) + 1)
				c := "\"\\{}[],:0-.eEu \n\x00\x1f\x7f\x80\xc3\xe0\xed\xf0\xf4"[r.Intn(25)]
				if i == len(b) || r.Intn(3) == 0 {
					b = append(b[:i:i], append([]byte{c}, b[i:]...)...)
				} else if r.Intn(2) == 0 {
					b[i] = c
				} else {
					b = append(b[:i:i], b[i+1:]...)
				}
			}
			text = string(b)
		}
		want := allowed(text)
		if want {
			accepted++
		}
		check(t, text, want)
		if t.Failed() {
			return
		}
	}
	if accepted < 12000 || accepted > 36000 {
		t.Errorf("%d texts are accepted", accepted)
	}
}

func FuzzParse(f *testing.F) {
	r := rand.New(rand.NewSource(2))
	for range 20 {
		f.Add(randomText(r, 3))
	}
	f.Fuzz(func(t *testing.T, text string) {
		check(t, text, allowed(text))
	})
}

// randomValue returns a value with any strings, also such that are not in UTF-8.
func randomValue(r *rand.Rand, depth int) Value {
	text := func() string {
		b := make([]byte, r.Intn(8))
		for i := range b {
			b[i] = byte(r.Intn(256) >> r.Intn(3))
		}
		return string(b) + []string{"", "お茶", "\u2028", "\U0001f375", "\x7f\x1f\""}[r.Intn(5)]
	}
	kind := r.Intn(8)
	if depth == 0 {
		kind = r.Intn(5)
	}
	switch kind {
	case 0:
		return Null()
	case 1:
		return Bool(r.Intn(2) == 0)
	case 2:
		return Int(int64(r.Uint64()) >> r.Intn(64))
	case 3, 4:
		return String(text())
	case 5, 6:
		var elements []Value
		for range r.Intn(5) {
			elements = append(elements, randomValue(r, depth-1))
		}
		return Array(elements)
	}
	var members []Member
	for i := range r.Intn(5) {
		members = append(members, Member{Name: strconv.Itoa(i) + text(), Value: randomValue(r, depth-1)})
	}
	return Object(members)
}

// replaced returns v with U+FFFD in place of each byte that is not UTF-8.
func replaced(v any) any {
	switch v := v.(type) {
	case string:
		return string([]rune(v))
	case []any:
		for i := range v {
			v[i] = replaced(v[i])
		}
	case map[string]any:
		object := make(map[string]any)
		for name, value := range v {
			object[string([]rune(name))] = replaced(value)
		}
		return object
	}
	return v
}

func TestEncodeRandomValues(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	for range 20000 {
		v := randomValue(r, 4)
		text := v.Encode()
		want := replaced(toAny(v))
		if got := stdParse(t, text); !reflect.DeepEqual(got, want) {
			t.Fatalf("encoding/json reads %q as %v, not %v", text, got, want)
		}
		if got, ok := Parse(text); !ok || !reflect.DeepEqual(toAny(got), want) {
			t.Fatalf("Parse(%q) is %v, %t", text, toAny(got), ok)
		}
		var compact bytes.Buffer
		if err := stdjson.Compact(&compact, []byte(text)); err != nil || compact.String() != text {
			t.Fatalf("%q has white space", text)
		}
	}
}

func TestEncode(t *testing.T) {
	for _, c := range []struct {
		v    Value
		want string
	}{
		{Value{}, `null`},
		{Array(nil), `[]`},
		{Object(nil), `{}`},
		{Array([]Value{Bool(true), Bool(false), Null()}), `[true,false,null]`},
		{Object([]Member{{"id", Int(7)}, {"name", String("milk")}}), `{"id":7,"name":"milk"}`},
		{String("a\"b\\c/d\n\r\t\b\x1f\x7f"), `"a\"b\\c/d\n\r\t\u0008\u001f` + "\x7f\""},
		{String("お茶 \U0001f375"), `"お茶 🍵"`},
		{String("\xffa\xe3\x81"), `"\ufffda\ufffd\ufffd"`},
		{Int(math.MinInt64), `-9223372036854775808`},
		{Int(math.MaxInt64), `9223372036854775807`},
		{Int(0), `0`},
		{Int(-10), `-10`},
	} {
		if got := c.v.Encode(); got != c.want {
			t.Errorf("%s, not %s", got, c.want)
		}
	}
}

func TestArrayOf(t *testing.T) {
	names := []string{"a", "b", "c"}
	array := ArrayOf(uint64(len(names)), func(i uint64) Value { return String(names[i]) })
	if text := array.Encode(); text != `["a","b","c"]` {
		t.Errorf("ArrayOf of three names is %s", text)
	}
	if text := ArrayOf(0, func(uint64) Value { panic("no element") }).Encode(); text != `[]` {
		t.Errorf("ArrayOf of no elements is %s", text)
	}
}

func TestAsInt(t *testing.T) {
	for _, n := range []int64{0, 1, -1, 9, 10, -10, 1 << 53, math.MaxInt64, math.MinInt64} {
		if got, ok := Int(n).AsInt(); !ok || got != n {
			t.Errorf("%d is read as %d, %t", n, got, ok)
		}
	}
	for _, c := range []struct {
		text string
		n    int64
		ok   bool
	}{
		{"-0", 0, true}, {"9223372036854775807", math.MaxInt64, true}, {"-9223372036854775808", math.MinInt64, true},
		{"9223372036854775808", 0, false}, {"-9223372036854775809", 0, false}, {"18446744073709551615", 0, false},
		{"18446744073709551616", 0, false}, {"18446744073709551626", 0, false}, {"100000000000000000000", 0, false},
		{"1.0", 0, false}, {"1e3", 0, false}, {`"1"`, 0, false}, {"null", 0, false}, {"true", 0, false}, {"[1]", 0, false},
	} {
		v, ok := Parse(c.text)
		if !ok {
			t.Fatal(c.text)
		}
		if n, ok := v.AsInt(); ok != c.ok || ok && n != c.n {
			t.Errorf("%s is read as %d, %t", c.text, n, ok)
		}
	}
}

func TestAccess(t *testing.T) {
	v, ok := Parse(`{"name": "milk", "tags": ["a", "b"], "gift": false, "price": {"yen": 250}, "note": null}`)
	if !ok {
		t.Fatal()
	}
	if name, ok := v.Get("name").AsString(); !ok || name != "milk" {
		t.Error(name, ok)
	}
	if yen, ok := v.Get("price").Get("yen").AsInt(); !ok || yen != 250 {
		t.Error(yen, ok)
	}
	if tags, ok := v.Get("tags").AsArray(); !ok || len(tags) != 2 {
		t.Error(tags, ok)
	}
	if gift, ok := v.Get("gift").AsBool(); !ok || gift {
		t.Error(gift, ok)
	}
	if _, ok := v.Get("none").Get("yen").AsInt(); ok {
		t.Error("a member that is not there")
	}
	if note, ok := v.Lookup("note"); !ok || !note.IsNull() {
		t.Error(note, ok)
	}
	if _, ok := v.Lookup("none"); ok {
		t.Error("a member that is not there")
	}
	if _, ok := v.Get("name").AsNumber(); ok {
		t.Error("a string is not a number")
	}
	if _, ok := v.AsArray(); ok {
		t.Error("an object is not an array")
	}
	if _, ok := v.Get("tags").AsObject(); ok {
		t.Error("an array is not an object")
	}
}
