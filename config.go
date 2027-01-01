package wandler

// A Config holds what a program chooses for a server. A field that is 0 stands for its default, so
// Config{} is a server with all defaults.
type Config struct {
	// MaxHead is the length of the longest head that a request may have, in bytes: its start line, its
	// header fields and the empty line after them. The default is 65536 (64 KiB).
	MaxHead uint64
	// MaxBody is the length of the longest body that a request may have, in bytes, without its
	// transfer coding. The default is 1048576 (1 MiB). A handler is called when the whole body has
	// arrived, and until then the server keeps it in memory, for each connection.
	MaxBody uint64
}

// The defaults are those of Limits in Wandler/Http/Message.lean.
const (
	defaultMaxHead uint64 = 65536
	defaultMaxBody uint64 = 1048576
)

// withDefaults returns config with each 0 replaced by the default that it stands for.
func (config Config) withDefaults() Config {
	return Config{
		MaxHead: orDefault(config.MaxHead, defaultMaxHead),
		MaxBody: orDefault(config.MaxBody, defaultMaxBody),
	}
}

// orDefault returns value, or byDefault if value is 0.
func orDefault(value uint64, byDefault uint64) uint64 {
	if value == 0 {
		return byDefault
	}
	return value
}
