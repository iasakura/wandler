package clock

import "time"

// Unix returns the computer's date, as the seconds from the start of 1970 to now, or 0 if the date is
// before 1970.
//
// Unlike the time of a Clock, it means something to other computers and after a restart, so it can be
// stored. But the date may be wrong, and it may go back, when somebody sets it. So two computers, or
// one computer at two moments, may disagree about whether a stored time has passed. In the model it is
// any number: what a program does must be right whatever Unix returns.
func Unix() uint64 {
	seconds := time.Now().Unix()
	if seconds < 0 {
		return 0
	}
	return uint64(seconds)
}
