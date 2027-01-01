package json

import (
	stdjson "encoding/json"
	"fmt"
	"strings"
	"testing"
)

// smallText is like the body of a request to an API.
const smallText = `{"name": "A box of green tea", "amount": 12, "price": 1480, "gift": false,
  "tags": ["tea", "green", "お茶"], "address": {"city": "Kyoto", "note": "Ring the \"upper\" bell"}}`

// largeText is a list of many such objects.
var largeText = "[" + strings.Repeat(smallText+", ", 2000) + smallText + "]"

func BenchmarkParse(b *testing.B) {
	for _, c := range []struct{ name, text string }{{"small", smallText}, {"large", largeText}} {
		b.Run(c.name+"/wandler", func(b *testing.B) {
			b.SetBytes(int64(len(c.text)))
			b.ReportAllocs()
			for b.Loop() {
				if _, ok := Parse(c.text); !ok {
					b.Fatal("refused")
				}
			}
		})
		b.Run(c.name+"/encoding-json", func(b *testing.B) {
			b.SetBytes(int64(len(c.text)))
			b.ReportAllocs()
			for b.Loop() {
				var v any
				if err := stdjson.Unmarshal([]byte(c.text), &v); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(c.name+"/encoding-json-struct", func(b *testing.B) {
			b.SetBytes(int64(len(c.text)))
			b.ReportAllocs()
			type item struct {
				Name   string   `json:"name"`
				Amount int      `json:"amount"`
				Price  int      `json:"price"`
				Gift   bool     `json:"gift"`
				Tags   []string `json:"tags"`
				Address struct {
					City string `json:"city"`
					Note string `json:"note"`
				} `json:"address"`
			}
			for b.Loop() {
				var err error
				if c.name == "small" {
					var v item
					err = stdjson.Unmarshal([]byte(c.text), &v)
				} else {
					var v []item
					err = stdjson.Unmarshal([]byte(c.text), &v)
				}
				if err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkEncode(b *testing.B) {
	for _, c := range []struct{ name, text string }{{"small", smallText}, {"large", largeText}} {
		v, _ := Parse(c.text)
		b.Run(c.name+"/wandler", func(b *testing.B) {
			b.SetBytes(int64(len(v.Encode())))
			b.ReportAllocs()
			for b.Loop() {
				v.Encode()
			}
		})
		var w any
		if err := stdjson.Unmarshal([]byte(c.text), &w); err != nil {
			b.Fatal(err)
		}
		b.Run(c.name+"/encoding-json", func(b *testing.B) {
			b.SetBytes(int64(len(v.Encode())))
			b.ReportAllocs()
			for b.Loop() {
				if _, err := stdjson.Marshal(w); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func TestQuick(t *testing.T) {
	v, ok := Parse(smallText)
	fmt.Println(ok, v.Encode())
	z := "[" + strings.Repeat("0,", 500000) + "0]"
	r := testing.Benchmark(func(b *testing.B) { b.ReportAllocs(); for b.Loop() { Parse(z) } })
	fmt.Println(r, r.AllocedBytesPerOp(), len(z))
}
