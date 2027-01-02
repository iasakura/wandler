#!/usr/bin/env bash
# Make a new application with its data in a database: the handlers, the program, their tests, the model and the proofs.
#
#   scripts/new-app.sh orders
#   scripts/new-app.sh --service orders
#
# It is a copy of examples/starter with another name, and has one theorem about what clients can rely on, with an
# example. With --service it is a copy of examples/relay, for an application that also asks another server, works
# without a request, or reads settings. The script translates its Go code to Lean (scripts/translate.sh), and says how
# to run and how to prove it. docs/writing-an-app.md says how to go on.
set -euo pipefail
cd "$(dirname "$0")/.."

fail() { echo "$0: $*" >&2; exit 1; }

from=starter
if [ "${1:-}" = --service ]; then
  from=relay
  shift
fi
From=$(printf %s "${from:0:1}" | tr '[:lower:]' '[:upper:]')${from:1}
[ $# -eq 1 ] || fail "give the name of the application, such as orders"
name=$1
[[ $name =~ ^[a-z][a-z0-9]*$ ]] || fail "the name must be small letters and digits, and begin with a letter"
Name=$(printf %s "${name:0:1}" | tr '[:lower:]' '[:upper:]')${name:1}
package=github_com/iasakura/wandler

# The Go code and the Lean files must not have another meaning for the name.
for path in "$name" "kv/$name" "internal/$name" "examples/$name" "cmd/$name" "Wandler/Examples/$Name.lean"; do
  [ ! -e "$path" ] || fail "there is $path already"
done
if grep -rqE --include='*.lean' "^[^ ]*( [a-z]+)*( |\.)($Name|$name)( |\$)" Wandler/App Wandler/Framework Wandler/Http \
  Wandler/Json Wandler/Kv; then
  fail "the library has something with the name $Name or $name: take another one"
fi
if grep -rqw -- "$name" "examples/$from" "cmd/$from"; then
  fail "the code that is copied has the word $name: take another name"
fi

copy() { # copy FROM TO
  mkdir -p "$(dirname "$2")"
  # The lines about this script are about examples/starter only.
  sed -e '/new-app\.sh/{N;d;}' -e "s/$from/$name/g; s/$From/$Name/g" "$1" >"$2"
  echo "$2"
}
for file in "examples/$from/$from.go" "examples/$from/${from}_test.go" "cmd/$from/"*.go \
  "Wandler/Examples/$From"*.lean; do
  to=${file//$from/$name}
  copy "$file" "${to//$From/$Name}"
done

# The places that name all packages.
add() { # add FILE EXPRESSION: the sed expression must change the file
  sed "$2" "$1" >"$1.new"
  ! cmp -s "$1" "$1.new" || { rm "$1.new"; fail "$1 does not name examples/starter: add $name by hand"; }
  cat "$1.new" >"$1"
  rm "$1.new"
  echo "$1"
}
add scripts/translate.sh "s| \./examples/starter | ./examples/$name&|; s| \./cmd/starter | ./cmd/$name&|"
add .github/workflows/ci.yml "/ -tags pgx /s| \./cmd/starter| ./cmd/$name&|"
imports="import Wandler.Examples.${Name}Guarantees"
[ ! -e "Wandler/Examples/${Name}Example.lean" ] || imports="$imports\nimport Wandler.Examples.${Name}Example"
add Wandler.lean "s/^import Wandler\.Examples\.StarterGuarantees\$/$imports\n&/"

scripts/translate.sh
echo "Wandler/Code/$package/{examples,cmd}/$name.lean"
echo "Wandler/GeneratedProof/$package/{examples,cmd}/$name.lean"

cat <<END

$name is there. To run it, with a database in memory:

    go test ./examples/$name
    go run ./cmd/$name &
    curl -X PUT -H 'Content-Type: application/json' -d '{"value": "red"}' localhost:8080/items/a
    curl localhost:8080/items/a
END
[ "$from" != relay ] || cat <<END

It delivers to the server at localhost:8081, or at the address in TARGET. What that server does not take is tried again
after 10 seconds, or the number in INTERVAL.
END
cat <<END

To prove it:

    lake build Wandler.Examples.${Name}Example

docs/writing-an-app.md says how to change it, step by step.
END
