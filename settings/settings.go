// Package settings is what the verified code knows of how its process was started: a table from
// names to strings.
//
//	checker := settings.Get("checker")
//
// The value of a name is that of the argument -name=value of the command line, or --name=value,
// and the last one if there are several. Without such an argument it is the value of the
// environment variable whose name is the name in upper case, with _ for each -: CHECKER for
// "checker", and MAX_BODY for "max-body". Without both it is "". Other arguments are not read.
//
// The arguments and the environment are read once, when the process starts. So the table does
// not change while the process runs, also not if the process changes its environment.
//
// It is trusted. Proofs use the model in Wandler/Settings/Impl.lean instead of this code, so this
// code must do nothing the model does not allow: Get returns, for each name, the same string
// every time.
package settings

import (
	"os"
	"strings"
)

var arguments = readArguments(os.Args)

var environment = readEnvironment(os.Environ())

// Get returns the value of the setting name, or "" if it is not set.
func Get(name string) string {
	return lookup(arguments, environment, name)
}

// readArguments makes the table of the arguments of a command line. The first element is the
// name of the program.
func readArguments(line []string) map[string]string {
	table := map[string]string{}
	for i, argument := range line {
		if i == 0 {
			continue
		}
		rest, dashed := strings.CutPrefix(argument, "--")
		if !dashed {
			rest, dashed = strings.CutPrefix(argument, "-")
		}
		if !dashed {
			continue
		}
		name, value, found := strings.Cut(rest, "=")
		if found {
			table[name] = value
		}
	}
	return table
}

// readEnvironment makes the table of an environment, a list of entries NAME=value.
func readEnvironment(entries []string) map[string]string {
	table := map[string]string{}
	for _, entry := range entries {
		name, value, found := strings.Cut(entry, "=")
		if found {
			table[name] = value
		}
	}
	return table
}

// lookup returns the value of name: that of the arguments, or else that of the environment.
func lookup(arguments map[string]string, environment map[string]string, name string) string {
	value, found := arguments[name]
	if found {
		return value
	}
	return environment[strings.ToUpper(strings.ReplaceAll(name, "-", "_"))]
}
