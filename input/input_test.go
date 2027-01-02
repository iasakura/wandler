package input_test

import (
	"strings"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
)

func TestIsName(t *testing.T) {
	for _, name := range []string{"a", "Z", "0", "-", "_", "room-4_B", strings.Repeat("x", 64)} {
		if !input.IsName(name) {
			t.Errorf("IsName(%q) = false", name)
		}
	}
	for _, name := range []string{"", " ", "a b", "a/b", "a.b", "é", "@", "[", "`", "{", ":", "a\x00", strings.Repeat("x", 65)} {
		if input.IsName(name) {
			t.Errorf("IsName(%q) = true", name)
		}
	}
}

func TestTextAndNumber(t *testing.T) {
	params := []wandler.Param{
		{Name: "once", Value: "7"}, {Name: "twice", Value: "1"}, {Name: "twice", Value: "1"},
		{Name: "empty", Value: ""}, {Name: "word", Value: "x1"}, {Name: "most", Value: "10"}, {Name: "more", Value: "11"},
	}
	texts := map[string]string{"once": "7", "empty": "", "word": "x1", "none": "otherwise"}
	for _, name := range []string{"once", "twice", "empty", "word", "none"} {
		value, ok := input.Text(params, name, "otherwise")
		if want, has := texts[name]; ok != has || ok && value != want {
			t.Errorf("Text(%q) = %q, %v", name, value, ok)
		}
	}
	numbers := map[string]uint64{"once": 7, "most": 10, "none": 3}
	for _, name := range []string{"once", "twice", "empty", "word", "most", "more", "none"} {
		value, ok := input.Number(params, name, 3, 10)
		if want, has := numbers[name]; ok != has || ok && value != want {
			t.Errorf("Number(%q) = %d, %v", name, value, ok)
		}
	}
}

func TestPage(t *testing.T) {
	for _, test := range []struct {
		target string
		after  uint64
		limit  uint64
		ok     bool
	}{
		{"/list", 0, 100, true},
		{"/list?after=5", 5, 100, true},
		{"/list?limit=1&after=50", 50, 1, true},
		{"/list?limit=1000&other=x&other=y", 0, 1000, true},
		{"/list?limit=0", 0, 0, false},
		{"/list?limit=1001", 0, 0, false},
		{"/list?after=51", 0, 0, false},
		{"/list?after=", 0, 0, false},
		{"/list?after=-1", 0, 0, false},
		{"/list?after=1&after=1", 0, 0, false},
		{"/list?limit=1&limit=1", 0, 0, false},
		{"/list?after=%zz", 0, 0, false},
	} {
		after, limit, ok := input.Page(&wandler.Request{Target: test.target}, 50)
		if ok != test.ok || ok && (after != test.after || limit != test.limit) {
			t.Errorf("Page(%q) = %d, %d, %v", test.target, after, limit, ok)
		}
	}
}

func TestTextPage(t *testing.T) {
	for _, test := range []struct {
		target string
		after  string
		limit  uint64
		ok     bool
	}{
		{"/list", "", 100, true},
		{"/list?after=k%2F1&limit=2", "k/1", 2, true},
		{"/list?after=", "", 100, true},
		{"/list?after=a&after=b", "", 0, false},
		{"/list?after=a&limit=0", "", 0, false},
		{"/list?after=a&limit=1001", "", 0, false},
		{"/list?after=%zz", "", 0, false},
	} {
		after, limit, ok := input.TextPage(&wandler.Request{Target: test.target})
		if ok != test.ok || ok && (after != test.after || limit != test.limit) {
			t.Errorf("TextPage(%q) = %q, %d, %v", test.target, after, limit, ok)
		}
	}
}
