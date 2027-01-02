// Package json reads and writes JSON (RFC 8259), and has helpers for handlers that speak it.
//
// What a text means is defined in Wandler/Json/Rfc8259.lean and Wandler/Json/Meaning.lean. Parse and
// Encode are proved to follow it (wp_Parse in Wandler/Proof/Json/Parse.lean, and wp_Value_Encode in
// Wandler/Proof/Json/Encode.lean).
//
//	v, ok := json.Parse(`{"name": "milk", "amount": 2}`)
//	name, ok := v.Get("name").AsString()
//	amount, ok := v.Get("amount").AsInt()
//	text := json.Object([]json.Member{{Name: "name", Value: json.String(name)}}).Encode()
package json

// A Value is a JSON value: null, a boolean, a number, a string, an array or an object. The zero Value
// is null. Values do not change, so they can be copied, shared and used in several goroutines.
type Value struct {
	kind uint64
	// text has the characters of a string, in UTF-8, or a number as it is written in JSON.
	text string
	// parts is nil unless this is an array or an object.
	parts *parts
}

// parts is what an array or an object consists of.
type parts struct {
	elements []Value
	members  []Member
}

// A Member of an object is a name with its value.
type Member struct {
	Name  string
	Value Value
}

// The kinds of values.
const (
	kindNull   uint64 = 0
	kindFalse  uint64 = 1
	kindTrue   uint64 = 2
	kindNumber uint64 = 3
	kindString uint64 = 4
	kindArray  uint64 = 5
	kindObject uint64 = 6
)

// Null returns null.
func Null() Value {
	return Value{}
}

// Bool returns true or false.
func Bool(b bool) Value {
	if b {
		return Value{kind: kindTrue}
	}
	return Value{kind: kindFalse}
}

// String returns a string. s should be in UTF-8: Encode writes U+FFFD in place of each byte that is not.
func String(s string) Value {
	return Value{kind: kindString, text: s}
}

// Int returns a number. Many programs that read JSON, such as those in JavaScript, keep numbers as
// float64, and change integers from 2^53 on (RFC 8259, section 6): send a larger one as a string.
func Int(n int64) Value {
	return Value{kind: kindNumber, text: formatInt(n)}
}

// Array returns an array. The caller must not change elements after this.
func Array(elements []Value) Value {
	return Value{kind: kindArray, parts: &parts{elements: elements}}
}

// ArrayOf returns the array of element(0), element(1), and so on, with length elements.
//
//	json.ArrayOf(uint64(len(names)), func(i uint64) json.Value { return json.String(names[i]) })
func ArrayOf(length uint64, element func(i uint64) Value) Value {
	var elements []Value
	for i := uint64(0); i < length; i++ {
		elements = append(elements, element(i))
	}
	return Array(elements)
}

// Object returns an object. The names should differ: Parse refuses an object that has a name twice. The
// caller must not change members after this.
func Object(members []Member) Value {
	return Value{kind: kindObject, parts: &parts{members: members}}
}

// IsNull says whether v is null.
func (v Value) IsNull() bool {
	return v.kind == kindNull
}

// AsBool returns the boolean v. It returns false as the second result if v is not a boolean.
func (v Value) AsBool() (bool, bool) {
	return v.kind == kindTrue, v.kind == kindTrue || v.kind == kindFalse
}

// AsString returns the characters of the string v, in UTF-8. It returns false if v is not a string.
//
// The result is a copy. A Value that Parse returns keeps the whole text in memory, and the result does
// not.
func (v Value) AsString() (string, bool) {
	if v.kind != kindString {
		return "", false
	}
	return clone(v.text), true
}

// AsInt returns the integer v. It returns false if v is not a number, if the number is written with a
// fraction or an exponent, such as 1.0 or 1e3, and if it does not fit into an int64.
func (v Value) AsInt() (int64, bool) {
	if v.kind != kindNumber {
		return 0, false
	}
	return parseInt(v.text)
}

// AsNumber returns the number v as it is written in JSON, such as "-1.50e3". It returns false if v is
// not a number.
func (v Value) AsNumber() (string, bool) {
	if v.kind != kindNumber {
		return "", false
	}
	return clone(v.text), true
}

// AsArray returns the elements of the array v. It returns false if v is not an array. The caller must
// not change them.
func (v Value) AsArray() ([]Value, bool) {
	if v.kind != kindArray {
		return nil, false
	}
	return v.parts.elements, true
}

// AsObject returns the members of the object v, in the order of the text. It returns false if v is not
// an object. The caller must not change them.
func (v Value) AsObject() ([]Member, bool) {
	if v.kind != kindObject {
		return nil, false
	}
	return v.parts.members, true
}

// Lookup returns the value of the member of v with this name. It returns false if v is not an object, or
// has no such member.
func (v Value) Lookup(name string) (Value, bool) {
	if v.kind != kindObject {
		return Value{}, false
	}
	for _, m := range v.parts.members {
		if m.Name == name {
			return m.Value, true
		}
	}
	return Value{}, false
}

// Get is Lookup, with null for a value that is not there. So v.Get("a").Get("b").AsString() is a string
// only if all of it is there.
func (v Value) Get(name string) Value {
	member, _ := v.Lookup(name)
	return member
}

func clone(s string) string {
	return string([]byte(s))
}
