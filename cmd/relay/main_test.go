package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The program does not run with a setting that is not as it has to be.
func TestSettings(t *testing.T) {
	program := filepath.Join(t.TempDir(), "relay")
	if out, err := exec.Command("go", "build", "-o", program, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	for _, setting := range []string{"INTERVAL=0", "INTERVAL=10s", "INTERVAL=86401", "DELIVERIES=0", "DELIVERIES=1001"} {
		name, _, _ := strings.Cut(setting, "=")
		c := exec.Command(program, "-listen", "localhost:0")
		c.Env = append(os.Environ(), setting)
		if out, err := c.CombinedOutput(); err == nil || !strings.Contains(string(out), name+" is not a number of") {
			t.Errorf("with %s: %v, %s", setting, err, out)
		}
	}
}
