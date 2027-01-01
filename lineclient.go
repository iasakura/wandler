package wandler

import "github.com/iasakura/wandler/tcp"

// AskLine sends message to the server at the TCP address ("host:port"), on a connection of its own,
// and returns its answer: what the server sends until the last byte that came is a newline. It
// returns "" and false if there is none: there is no connection, or the server takes too long, or
// closes the connection first, or has sent 100 bytes or more that do not end with a newline. Then
// the server may have got the message and acted on it, or not.
//
// It is for servers whose answer is a short line. It waits for the answer, so it is called in a
// handler, or in a goroutine that works without a request.
func AskLine(address string, message string) (string, bool) {
	c, ok := tcp.Dial(address)
	if !ok {
		return "", false
	}
	if !tcp.WriteDialed(c, message) {
		tcp.CloseDialed(c)
		return "", false
	}
	answer, ok := readAnswerLine(c)
	tcp.CloseDialed(c)
	return answer, ok
}

// readAnswerLine receives from c until a newline is the last byte, and returns all that it
// received. It gives up after 100 bytes.
func readAnswerLine(c uint64) (string, bool) {
	line := ""
	for uint64(len(line)) < 100 {
		data, ok := tcp.ReadDialed(c, 100)
		if !ok {
			return "", false
		}
		line += data
		if data[uint64(len(data))-1] == '\n' {
			return line, true
		}
	}
	return "", false
}
