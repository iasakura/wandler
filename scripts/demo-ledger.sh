#!/usr/bin/env bash
# Run the example application cmd/ledger as two servers on one PostgreSQL, kill them again and again with
# kill -9 while clients move money, and check that no money appears or disappears: the sum of all balances
# is the same before, in between and after, in the answers of the servers and in the database. Each transfer
# that a client was told is done is in the list of its account, once.
#
# It needs go, curl, and the programs of PostgreSQL (initdb, pg_ctl, psql), which it looks for in
# $PG_BIN, on the PATH and in /usr/lib/postgresql. It starts a database of its own in a new directory,
# and uses the ports $PORT_A (8090), $PORT_B (8091) and $PG_PORT (5434) of localhost. At the end it stops all
# that it has started and removes the directory. $KILLS (20) says how often it kills a server.
set -euo pipefail
cd "$(dirname "$0")/.."

PG_PORT=${PG_PORT:-5434}
ports=("${PORT_A:-8090}" "${PORT_B:-8091}")
KILLS=${KILLS:-20}
if [ -z "${PG_BIN:-}" ]; then
  if command -v initdb > /dev/null; then
    PG_BIN=$(dirname "$(command -v initdb)")
  else
    PG_BIN=$(ls -d /usr/lib/postgresql/*/bin 2> /dev/null | sort -V | tail -1)
  fi
fi
[ -x "$PG_BIN/initdb" ] || { echo "no initdb: set PG_BIN to the directory with PostgreSQL's programs"; exit 1; }
for port in "${ports[@]}" "$PG_PORT"; do
  if (exec 3<> "/dev/tcp/127.0.0.1/$port") 2> /dev/null; then
    echo "port $port is in use"
    exit 1
  fi
done

dir=$(mktemp -d)
servers=(0 0) # the processes that serve at the two ports
clients=()
stop() {
  for pid in "${clients[@]}" "${servers[@]}"; do [ "$pid" = 0 ] || kill -9 "$pid" 2> /dev/null || true; done
  "$PG_BIN/pg_ctl" -D "$dir/data" -m immediate stop > /dev/null 2>&1 || true
  rm -rf "$dir"
}
trap stop EXIT

say() { echo; echo "== $*"; }

# check WANT COMMAND...: the command prints WANT.
check() {
  local want=$1 got
  shift
  got=$("$@")
  if [ "$got" != "$want" ]; then
    echo "FAILED: got \"$got\", not \"$want\""
    exit 1
  fi
  echo "   $got"
}

say "PostgreSQL: $("$PG_BIN/postgres" --version)"
"$PG_BIN/initdb" -D "$dir/data" -U postgres -A trust -E UTF8 --locale=C > "$dir/initdb.log" 2>&1 ||
  { cat "$dir/initdb.log"; exit 1; }
"$PG_BIN/pg_ctl" -D "$dir/data" -w -l "$dir/postgres.log" \
  -o "-p $PG_PORT -c listen_addresses=127.0.0.1 -c unix_socket_directories=''" start > /dev/null
sql() { "$PG_BIN/psql" -h 127.0.0.1 -p "$PG_PORT" -U postgres -v ON_ERROR_STOP=1 -qAt "$@"; }
sql << SQL
CREATE TABLE kv (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k));
INSERT INTO kv VALUES ('accounts', 'alice', '100 0'), ('accounts', 'bob', '50 0'), ('accounts', 'carol', '0 0');
SQL

say "two servers, on :${ports[0]} and :${ports[1]}"
go build -tags pgx -o "$dir/ledger" ./cmd/ledger
start() { # start I: starts the server at the port I, and waits until it answers
  "$dir/ledger" -listen "localhost:${ports[$1]}" -driver pgx -postgres \
    -dsn "postgres://postgres@127.0.0.1:$PG_PORT/postgres" 2>> "$dir/ledger.log" &
  servers[$1]=$!
  disown
  for _ in $(seq 200); do
    if curl -s -o /dev/null "localhost:${ports[$1]}/health"; then return; fi
    # It may have stopped by itself since, because the database did not say whether it committed.
    sleep 0.05
  done
  echo "FAILED: the server at ${ports[$1]} does not answer"
  exit 1
}
start 0
start 1

# ask METHOD PATH [BODY]: sends the request to the servers in turn until one answers other than 503, and prints the
# status and the body.
ask() {
  local i status body
  for i in $(seq 400); do
    body=$(curl -s -m 10 -w ' %{http_code}' -X "$1" -H 'Content-Type: application/json' ${3:+-d "$3"} \
      "localhost:${ports[$((i % 2))]}$2") || body="- 000"
    status=${body##* }
    if [ "$status" != 000 ] && [ "$status" != 503 ]; then
      echo "$status ${body% *}"
      return
    fi
    sleep 0.05
  done
  echo "no answer to $1 $2"
}

say "a transfer, the same one again at the other server, and one with its ID and another amount"
done='{"id":"t1","from":"alice","to":"bob","amount":5}'
check "200 $done" ask PUT /transfers/t1 '{"from":"alice","to":"bob","amount":5}'
check "200 $done" ask PUT /transfers/t1 '{"from":"alice","to":"bob","amount":5}'
check '409 {"error":"another transfer has this ID"}' ask PUT /transfers/t1 '{"from":"alice","to":"bob","amount":6}'

say "all the money"
total='200 {"total":150}'
check "$total" ask GET /total

say "three clients move money, and the servers are killed $KILLS times"
names=(alice bob carol)
move() { # move CLIENT: sends transfers until the file "stop" is there, and writes down those that are done
  local i=0 from to
  until [ -e "$dir/stop" ]; do
    from=${names[$((($1 + i) % 3))]}
    to=${names[$((($1 + i + 1 + i / 3 % 2) % 3))]}
    case $(ask PUT "/transfers/c$1-$i" "{\"from\":\"$from\",\"to\":\"$to\",\"amount\":$((i * 7 % 40 + 1))}") in
      200*) echo "$from $to c$1-$i" >> "$dir/done" ;;
      402*) ;;
      *) echo "c$1-$i" >> "$dir/wrong" ;;
    esac
    i=$((i + 1))
  done
}
for client in 0 1 2; do
  move "$client" &
  clients+=($!)
done
for kill in $(seq "$KILLS"); do
  sleep 0.1
  i=$((kill % 2))
  kill -9 "${servers[$i]}" 2> /dev/null || true
  if [ "$((kill % 5))" = 0 ]; then
    got=$(ask GET /total)
    [ "$got" = "$total" ] || { echo "FAILED: after $kill times the total is $got"; exit 1; }
    echo "   after $kill times: $got"
  fi
  start "$i"
done
touch "$dir/stop"
wait "${clients[@]}"
clients=()
[ ! -e "$dir/wrong" ] || { echo "FAILED: no right answer to $(wc -l < "$dir/wrong") transfers"; exit 1; }

say "all the money, by the servers and by the database"
check "$total" ask GET /total
check 150 sql -c "SELECT sum(split_part(convert_from(v, 'UTF8'), ' ', 1)::bigint) FROM kv WHERE tab = 'accounts'"
check 0 sql -c "SELECT count(*) FROM kv WHERE tab = 'accounts' AND convert_from(v, 'UTF8') LIKE '-%'"

say "every transfer that a client was told is done is in the lists of both accounts, once"
for name in "${names[@]}"; do
  after=0
  while true; do
    ask GET "/accounts/$name/entries?after=$after&limit=1000" | grep -o '"id":"[^"]*"' > "$dir/page" || true
    sed 's/"id":"\(.*\)"/\1/' "$dir/page" >> "$dir/listed-$name"
    after=$((after + $(wc -l < "$dir/page")))
    [ "$(wc -l < "$dir/page")" = 1000 ] || break
  done
  [ -z "$(sort "$dir/listed-$name" | uniq -d)" ] || { echo "FAILED: $name has a transfer twice"; exit 1; }
  awk -v name="$name" '$1 == name || $2 == name { print $3 }' "$dir/done" | sort > "$dir/told"
  lost=$(comm -23 "$dir/told" <(sort "$dir/listed-$name"))
  [ -z "$lost" ] || { echo "FAILED: $name has lost $lost"; exit 1; }
  echo "   $name: $(wc -l < "$dir/told") were told to be done, and all are among $after entries"
done

say "done: no money was made or lost"
