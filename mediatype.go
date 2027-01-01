package wandler

// HasType says whether r has exactly one Content-Type header, and its media type is mediaType, whatever
// parameters follow it. mediaType must be in lower case: upper and lower case are the same in a request.
func (r *Request) HasType(mediaType string) bool {
	contentType, count := lookup(r.Fields, "content-type")
	if count != 1 {
		return false
	}
	essence, _, hasParams := cutByte(contentType, ';')
	if !hasParams {
		essence = contentType
	}
	return equalLower(trim(essence), mediaType)
}
