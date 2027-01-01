// Package hpack reads and writes header fields in the compressed form of HTTP/2 (HPACK, RFC 7541).
//
// What a block of octets means is defined in Wandler/Http/Hpack/Spec.lean, and Decode and Encode are
// proved to follow it (Wandler/Proof/Hpack.lean).
package hpack

// MaxTable is the largest size of the dynamic table. A server that does not send
// SETTINGS_HEADER_TABLE_SIZE has announced it. It is maxTable in Wandler/Http/Hpack/Spec.lean.
const MaxTable uint64 = 4096

// A Field is a header field.
type Field struct {
	Name  string
	Value string
}

// A Decoder reads the blocks that one client sends on one connection. It has to get all of them, in
// their order.
type Decoder struct {
	entries []Field // the dynamic table, the oldest entry first
	size    uint64  // the size of the entries, together
	maxSize uint64  // the size that the client has chosen for the table
}

// NewDecoder makes the decoder of a new connection.
func NewDecoder() *Decoder {
	return &Decoder{maxSize: MaxTable}
}

// Decode reads a block, and returns its fields if their size together is at most maxList. The size of
// a field is the length of its name and its value, and 32, as for SETTINGS_MAX_HEADER_LIST_SIZE (RFC
// 9113, 6.5.2).
//
// If the fields are larger, Decode returns no fields, and true as the second result. It has read the
// whole block then too, because the next blocks need the dynamic table that it leaves. So the server
// can refuse the request, and go on with the connection (RFC 9113, 10.5.1).
//
// The last result is false if the block is not an encoding of fields. Then the state of the connection
// is lost: the server must close it with a COMPRESSION_ERROR (RFC 9113, 4.3), and must not use the
// decoder again.
//
// Time and memory are proportional to the length of the block, which the caller has to limit. One octet
// can stand for a field of 4096 octets, but the strings of the table are not copied.
func (d *Decoder) Decode(block string, maxList uint64) ([]Field, bool, bool) {
	rest, ok := d.readResizes(block)
	if !ok {
		return nil, false, false
	}
	var fields []Field
	left := maxList // for the next fields
	long := false
	for rest != "" {
		field, after, ok := d.readField(rest)
		if !ok {
			return nil, false, false
		}
		rest = after
		if !long {
			if fits(field, left) {
				left -= entrySize(field)
				fields = append(fields, field)
			} else {
				long = true
				fields = nil
			}
		}
	}
	return fields, long, true
}

// fits says whether the size of a field is at most limit.
func fits(field Field, limit uint64) bool {
	name, value := uint64(len(field.Name)), uint64(len(field.Value))
	return name <= limit && value <= limit-name && 32 <= limit-name-value
}

// readResizes follows the changes of the table's maximum size at the start of a block (6.3), and
// returns what is after them.
func (d *Decoder) readResizes(block string) (string, bool) {
	for block != "" && 0b001_00000 <= block[0] && block[0] < 0b01_000000 {
		size, rest, ok := readInteger(block, 31)
		if !ok || size > MaxTable {
			return "", false
		}
		d.maxSize = size
		d.evict(size)
		block = rest
	}
	return block, true
}

// readField reads the field at the start of s, which is not empty. It returns the field and what is
// after it.
func (d *Decoder) readField(s string) (Field, string, bool) {
	if s[0] >= 0b1_0000000 { // 6.1
		index, rest, ok := readInteger(s, 127)
		if !ok {
			return Field{}, "", false
		}
		field, ok := d.lookup(index)
		return field, rest, ok
	}
	if s[0] >= 0b01_000000 { // 6.2.1
		field, rest, ok := d.readLiteral(s, 63)
		if ok {
			d.insert(field)
		}
		return field, rest, ok
	}
	if s[0] >= 0b001_00000 { // 4.2: the maximum size changes only at the start of a block
		return Field{}, "", false
	}
	return d.readLiteral(s, 15) // 6.2.2, 6.2.3
}

// readLiteral reads a field whose value is a string (6.2).
func (d *Decoder) readLiteral(s string, mask uint64) (Field, string, bool) {
	index, rest, ok := readInteger(s, mask)
	if !ok {
		return Field{}, "", false
	}
	name := ""
	if index == 0 {
		name, rest, ok = readString(rest)
	} else {
		var entry Field
		entry, ok = d.lookup(index)
		name = entry.Name
	}
	if !ok {
		return Field{}, "", false
	}
	value, rest, ok := readString(rest)
	if !ok {
		return Field{}, "", false
	}
	return Field{Name: name, Value: value}, rest, true
}

// lookup returns the entry with an index of both tables (2.3.3).
func (d *Decoder) lookup(index uint64) (Field, bool) {
	if index <= staticLength {
		return staticField(index)
	}
	newer := index - staticLength - 1 // how many entries are newer
	length := uint64(len(d.entries))
	if newer >= length {
		return Field{}, false
	}
	return d.entries[length-1-newer], true
}

// insert adds a new entry to the dynamic table (4.4).
func (d *Decoder) insert(field Field) {
	if !fits(field, d.maxSize) {
		d.evict(0)
		return
	}
	size := entrySize(field)
	d.evict(d.maxSize - size)
	d.entries = append(d.entries, field)
	d.size += size
}

// evict drops the oldest entries until the size of the others is at most size (4.3).
func (d *Decoder) evict(size uint64) {
	dropped := uint64(0)
	for d.size > size {
		d.size -= entrySize(d.entries[dropped])
		d.entries[dropped] = Field{} // frees the strings
		dropped++
	}
	d.entries = d.entries[dropped:]
}

// entrySize is the size of a field in a table (4.1).
func entrySize(field Field) uint64 {
	return uint64(len(field.Name)) + uint64(len(field.Value)) + 32
}

func clone(s string) string {
	return string([]byte(s))
}

// readString reads the string at the start of s (5.2). It returns the string and what is after it. The
// string is a copy: as a part of the block, a small entry of the table would keep all of the block in
// memory. Copying it here and not in insert costs no more than the length of the block: an entry may
// have the name of another one, which takes one octet in the block.
func readString(s string) (string, string, bool) {
	length, rest, ok := readInteger(s, 127)
	if !ok || uint64(len(rest)) < length {
		return "", "", false
	}
	if s[0] < 0b1_0000000 {
		return clone(rest[:length]), rest[length:], true
	}
	decoded, ok := readHuffman(rest[:length])
	return decoded, rest[length:], ok
}

// readHuffman decodes a string in Huffman code (5.2), bit by bit.
func readHuffman(encoded string) (string, bool) {
	var decoded []byte
	node := uint64(0)  // of huffmanTree: where the bits since the last whole code lead to
	count := uint64(0) // how many bits these are
	ones := true       // whether all of them are 1
	for i := uint64(0); i < uint64(len(encoded)); i++ {
		octet := encoded[i]
		for range 8 {
			child := 4 * node
			if octet >= 128 {
				child += 2
			} else {
				ones = false
			}
			octet = octet * 2 // drops the first bit
			value := huffmanTree[child+1]
			if huffmanTree[child] == huffmanNode {
				node = uint64(value)
				count++
			} else if huffmanTree[child] == huffmanOctet {
				decoded = append(decoded, value)
				node = 0
				count = 0
				ones = true
			} else {
				return "", false
			}
		}
	}
	return string(decoded), count <= 7 && ones
}

// readInteger reads the integer at the start of s (5.1). mask is the largest value of the prefix. It
// returns the integer and what is after it. It also returns false for integers from 2^63 + mask,
// which are too large wherever an integer can stand.
func readInteger(s string, mask uint64) (uint64, string, bool) {
	if s == "" {
		return 0, "", false
	}
	n := uint64(s[0]) % (mask + 1)
	if n < mask {
		return n, s[1:], true
	}
	weight := uint64(1) // of the next octet: 1, 2^7, ..., 2^56, and then always 2^63
	for i := uint64(1); i < uint64(len(s)); i++ {
		digit := uint64(s[i]) % 128
		if weight == 1<<63 && digit != 0 {
			return 0, "", false
		}
		n += digit * weight
		if weight < 1<<63 {
			weight *= 128
		}
		if s[i] < 128 {
			return n, s[i+1:], true
		}
	}
	return 0, "", false
}

// Encode writes a block that says fields. It does not use the tables, and sets the maximum size of the
// client's table to 0, so the block is right for every client, whatever was sent before it and whatever
// SETTINGS_HEADER_TABLE_SIZE the client has sent.
func Encode(fields []Field) string {
	block := []byte{0b001_00000} // 6.3
	for _, field := range fields {
		block = append(block, 0b0000_0000) // 6.2.2
		block = appendString(block, field.Name)
		block = appendString(block, field.Value)
	}
	return string(block)
}

// appendString writes a string as it is, after its length (5.2).
func appendString(block []byte, s string) []byte {
	length := uint64(len(s))
	if length < 127 {
		block = append(block, byte(length))
	} else {
		block = append(block, 127)
		length -= 127
		for length >= 128 {
			block = append(block, byte(length%128+128))
			length /= 128
		}
		block = append(block, byte(length))
	}
	return append(block, s...)
}
