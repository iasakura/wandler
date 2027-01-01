#!/usr/bin/env bash
# Test the server for HTTP/2 with h2spec 2.6.0 (https://github.com/summerwind/h2spec), a program that sends 147
# short exchanges, many of them wrong, and looks at what comes back. The cases that do not pass must be those of
# scripts/h2spec.txt, which says why each of them is no violation of RFC 9113. Any difference is a failure, also if
# a case of the list passes. It takes about 40 seconds, as h2spec waits 2 seconds in most cases that do not pass.
#
# It needs go and python3. On Linux on amd64 it downloads h2spec into bin/, once. Elsewhere, H2SPEC names
# the program.
set -euo pipefail
cd "$(dirname "$0")/.."

dir=$(mktemp -d)
server=
stop() {
  if [ -n "$server" ]; then kill "$server" 2> /dev/null || true; fi
  rm -rf "$dir"
}
trap stop EXIT

if [ -z "${H2SPEC:-}" ]; then
  H2SPEC=$PWD/bin/h2spec-2.6.0
  if [ ! -x "$H2SPEC" ]; then
    [ "$(uname -sm)" = "Linux x86_64" ] || { echo "set H2SPEC to h2spec 2.6.0 for this computer"; exit 1; }
    curl -sSfL --retry 3 -o "$dir/h2spec.tar.gz" \
      https://github.com/summerwind/h2spec/releases/download/v2.6.0/h2spec_linux_amd64.tar.gz
    echo "157ee0de702e01ad40e752dbf074b366027e550c8e7504f9450da2809e279318  $dir/h2spec.tar.gz" |
      sha256sum --check --quiet
    tar -xzf "$dir/h2spec.tar.gz" -C "$dir" h2spec
    mkdir -p bin
    mv "$dir/h2spec" "$H2SPEC"
  fi
fi

go build -o "$dir/server" ./internal/h2spec
"$dir/server" > "$dir/address" &
server=$!
for _ in $(seq 100); do
  if [ -s "$dir/address" ]; then break; fi
  sleep 0.05
done
port=$(sed 's/.*://' "$dir/address")

# The status of h2spec says only whether all cases have passed.
"$H2SPEC" --strict --host 127.0.0.1 --port "$port" --junit-report "$dir/report.xml" > "$dir/output" 2>&1 || true
tail -1 "$dir/output"
[ -s "$dir/report.xml" ] || { cat "$dir/output"; exit 1; }

python3 - "$dir/report.xml" > "$dir/failed" << 'PYTHON'
import sys
import xml.etree.ElementTree as xml

cases = list(xml.parse(sys.argv[1]).iter("testcase"))
if len(cases) != 147:
    sys.exit(f"h2spec has run {len(cases)} cases, not 147")
for case in cases:
    if len(case) > 0:  # it has an element <error>
        print(f'{case.get("package")}: {case.get("classname")}')
PYTHON
if ! diff <(grep -v -e '^#' -e '^$' scripts/h2spec.txt | LC_ALL=C sort) <(LC_ALL=C sort "$dir/failed") > "$dir/difference"; then
  echo "FAILED: the cases that do not pass are not those of scripts/h2spec.txt."
  echo "A line with < is a case of the list that passes, and one with > does not pass and is not in the list:"
  cat "$dir/difference"
  echo
  sed -n '/^Failures:/,$p' "$dir/output"
  exit 1
fi
echo "The cases that did not pass are those of scripts/h2spec.txt."
