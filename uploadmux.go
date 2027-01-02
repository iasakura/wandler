package wandler

// An UploadMux is a Mux for ServeUploads. Each route says whether its function reads the body of a
// request while it arrives (HandleUpload), or gets the request when all of it has arrived, as from a
// Mux (Handle). So one server can have both.
//
// The routes, and which one gets a request, are those of a Mux. A request that matches no route is
// answered when its head has arrived.
//
// Add all routes before the UploadMux is served.
type UploadMux struct {
	// mux has all routes. It is asked which one gets a request, and answers those that none gets. The
	// functions in it of the routes in uploads are nil.
	mux     *Mux
	uploads []uploadRoute
	maxBody uint64
}

type uploadRoute struct {
	method  string
	pattern []patternSegment
	handler func(w *ResponseWriter, r *Request, values []Param, body *Upload)
}

// NewUploadMux returns an UploadMux without routes. maxBody is the length of the longest body that the
// functions added with Handle take: a request with a longer one is answered with 413. The functions
// added with HandleUpload may read all that Config.MaxBody allows.
func NewUploadMux(maxBody uint64) *UploadMux {
	return &UploadMux{mux: NewMux(), maxBody: maxBody}
}

// Handle adds a route whose function is called when the whole body has arrived, and finds it in r.Body.
// Otherwise it is Mux.Handle.
func (m *UploadMux) Handle(method string, pattern string, handler func(w *ResponseWriter, r *Request, values []Param)) {
	m.mux.Handle(method, pattern, handler)
}

// HandleUpload adds a route whose function is called when the head of the request has arrived. It gets
// the body from body.Read, and r.Body is empty. The rules for it are those of an UploadHandler, and those for
// method and pattern are those of Mux.Handle.
func (m *UploadMux) HandleUpload(method string, pattern string, handler func(w *ResponseWriter, r *Request, values []Param, body *Upload)) {
	m.mux.Handle(method, pattern, nil)
	segments, _ := parsePattern(pattern)
	m.uploads = append(m.uploads, uploadRoute{method: method, pattern: segments, handler: handler})
}

// ServeUpload answers r with the function of its route, or without one.
func (m *UploadMux) ServeUpload(w *ResponseWriter, r *Request, body *Upload) {
	segments, readable := r.PathSegments()
	if !readable {
		m.mux.ServeHTTP(w, r)
		return
	}
	chosen, found := choose(m.mux.routes, r.Method, segments)
	if !found {
		m.mux.ServeHTTP(w, r)
		return
	}
	values := namedSegments(chosen.pattern, segments)
	upload, isUpload := uploadOf(m.uploads, chosen)
	if isUpload {
		upload.handler(w, r, values, body)
		return
	}
	content, fits, ok := body.readAll(m.maxBody)
	if !ok {
		return
	}
	if !fits {
		w.WriteHeader(413)
		w.Write("Content Too Large\n")
		return
	}
	r.Body = content
	chosen.handler(w, r, values)
}

// uploadOf returns the upload route that was added as r. It returns false if r was added with Handle.
func uploadOf(uploads []uploadRoute, r route) (uploadRoute, bool) {
	for _, u := range uploads {
		if u.method == r.method && within(u.pattern, r.pattern) && within(r.pattern, u.pattern) {
			return u, true
		}
	}
	return uploadRoute{}, false
}

// readAll reads the body to its end. fits is false if it is longer than max: then readAll has not read the
// rest. ok is false if Read returns false.
func (u *Upload) readAll(max uint64) (content string, fits bool, ok bool) {
	var all []byte
	for {
		part, more := u.Read()
		if !more {
			return "", false, false
		}
		if part == "" {
			return string(all), true, true
		}
		if uint64(len(part)) > max-uint64(len(all)) {
			return "", false, true
		}
		all = append(all, part...)
	}
}
