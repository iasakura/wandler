package wandler

// A Mux is a Handler that gives each request to the function of its route. A route is a method and a
// pattern for the path.
//
// A pattern is a slash and segments with slashes between them, such as "/docs/{doc}/users". A segment
// in braces is a name: it stands for any segment that is not empty, and the function gets that
// segment, also when a name occurs twice. Any other segment stands for itself. The segments of a request are compared after they are
// decoded, as PathSegments returns them.
//
// A request may match two routes, such as "/docs/new" and "/docs/{doc}". It goes to the more specific
// one, whichever was added first. Handle refuses a route if this would not decide.
//
// A Mux answers the other requests itself: 400 if the target cannot be read, 405 if only routes of
// other methods match, with these methods in the field Allow, and otherwise 404.
//
// Add all routes before the Mux is served.
type Mux struct {
	routes []route
}

type route struct {
	method  string
	pattern []patternSegment
	handler func(w *ResponseWriter, r *Request, values []Param)
}

// A patternSegment is a constant, or a name in braces.
type patternSegment struct {
	isName bool
	text   string
}

// NewMux returns a Mux without routes.
func NewMux() *Mux {
	return &Mux{}
}

// Handle adds a route. handler gets the segments of the path that stand for the names of pattern, in
// their order: Lookup finds one of them.
//
// Handle panics if method is not a token, if pattern is not a pattern, or if there is a route with
// the same method such that some paths match both and neither is more specific.
func (m *Mux) Handle(method string, pattern string, handler func(w *ResponseWriter, r *Request, values []Param)) {
	segments, ok := parsePattern(pattern)
	if !ok || !isToken(method) {
		panic("wandler: invalid route")
	}
	for _, other := range m.routes {
		if other.method == method && conflict(other.pattern, segments) {
			panic("wandler: conflicting routes")
		}
	}
	m.routes = append(m.routes, route{method: method, pattern: segments, handler: handler})
}

// ServeHTTP answers r with the function of its route, or without one.
func (m *Mux) ServeHTTP(w *ResponseWriter, r *Request) {
	segments, readable := r.PathSegments()
	if !readable {
		w.WriteHeader(400)
		w.Write("Bad Request\n")
		return
	}
	chosen, found := choose(m.routes, r.Method, segments)
	if found {
		chosen.handler(w, r, namedSegments(chosen.pattern, segments))
		return
	}
	allow := allowedMethods(m.routes, segments)
	if allow == "" {
		w.WriteHeader(404)
		w.Write("Not Found\n")
		return
	}
	w.WriteHeader(405)
	w.AddHeader("Allow", allow)
	w.Write("Method Not Allowed\n")
}

// parsePattern returns the segments of a pattern. It returns false if text does not start with a
// slash, or has a brace that is not at an end of a name.
func parsePattern(text string) ([]patternSegment, bool) {
	if text == "" || text[0] != '/' {
		return nil, false
	}
	var pattern []patternSegment
	rest := text[1:]
	for {
		part, after, more := cutByte(rest, '/')
		if !more {
			part = rest
		}
		segment, ok := parseSegment(part)
		if !ok {
			return nil, false
		}
		pattern = append(pattern, segment)
		if !more {
			return pattern, true
		}
		rest = after
	}
}

func parseSegment(text string) (patternSegment, bool) {
	before, inside, opened := cutByte(text, '{')
	if !opened {
		_, _, closed := cutByte(text, '}')
		return patternSegment{isName: false, text: text}, !closed
	}
	name, after, closed := cutByte(inside, '}')
	_, _, nested := cutByte(name, '{')
	if before != "" || !closed || after != "" || name == "" || nested {
		return patternSegment{}, false
	}
	return patternSegment{isName: true, text: name}, true
}

// matchesPath says whether a path with these segments matches pattern.
func matchesPath(pattern []patternSegment, segments []string) bool {
	if len(pattern) != len(segments) {
		return false
	}
	for i := uint64(0); i < uint64(len(pattern)); i++ {
		if !segmentMatches(pattern[i], segments[i]) {
			return false
		}
	}
	return true
}

func segmentMatches(p patternSegment, segment string) bool {
	if p.isName {
		return segment != ""
	}
	return segment == p.text
}

// within says whether every path that matches p matches q too.
func within(p []patternSegment, q []patternSegment) bool {
	if len(p) != len(q) {
		return false
	}
	for i := uint64(0); i < uint64(len(p)); i++ {
		if !segmentWithin(p[i], q[i]) {
			return false
		}
	}
	return true
}

func segmentWithin(p patternSegment, q patternSegment) bool {
	if q.isName {
		return p.isName || p.text != ""
	}
	return !p.isName && p.text == q.text
}

// overlap says whether some path matches both p and q.
func overlap(p []patternSegment, q []patternSegment) bool {
	if len(p) != len(q) {
		return false
	}
	for i := uint64(0); i < uint64(len(p)); i++ {
		if !segmentsOverlap(p[i], q[i]) {
			return false
		}
	}
	return true
}

func segmentsOverlap(p patternSegment, q patternSegment) bool {
	if p.isName {
		return q.isName || q.text != ""
	}
	if q.isName {
		return p.text != ""
	}
	return p.text == q.text
}

// conflict says whether some path matches both p and q, and neither is more specific.
func conflict(p []patternSegment, q []patternSegment) bool {
	return overlap(p, q) && within(p, q) == within(q, p)
}

// choose returns the most specific of the routes with this method that match.
func choose(routes []route, method string, segments []string) (route, bool) {
	var best route
	found := false
	for _, candidate := range routes {
		if candidate.method == method && matchesPath(candidate.pattern, segments) &&
			(!found || within(candidate.pattern, best.pattern)) {
			best = candidate
			found = true
		}
	}
	return best, found
}

// namedSegments returns the segments that stand for the names of pattern.
func namedSegments(pattern []patternSegment, segments []string) []Param {
	var values []Param
	for i := uint64(0); i < uint64(len(pattern)); i++ {
		p := pattern[i]
		if p.isName {
			values = append(values, Param{Name: p.text, Value: segments[i]})
		}
	}
	return values
}

// allowedMethods returns the methods of the routes that match, each once and in the order of strings,
// with ", " between them.
func allowedMethods(routes []route, segments []string) string {
	list := ""
	last := ""
	for {
		next := nextMethod(routes, segments, last)
		if next == "" {
			return list
		}
		if list != "" {
			list = list + ", "
		}
		list = list + next
		last = next
	}
}

// nextMethod returns the first method after last, in the order of strings, that a matching route has. It
// returns "" if there is none.
func nextMethod(routes []route, segments []string, last string) string {
	next := ""
	for _, r := range routes {
		if last < r.method && (next == "" || r.method < next) && matchesPath(r.pattern, segments) {
			next = r.method
		}
	}
	return next
}
