#!/usr/bin/env bash
# Replace two servers of cmd/shop that share one PostgreSQL by new ones, one after the other, while
# clients send orders, and count the requests that get no response. There should be none.
#
# For each server:
#
#   1. Send it SIGTERM. It answers 503 to GET /healthz and goes on. The load balancer (cmd/balance)
#      sends it no more requests.
#   2. After the time drain it closes its listener, answers the requests that have begun to arrive,
#      and ends. Wait for that.
#   3. Start the new server, and wait until GET /healthz says 200. Only then go on with the next one.
#
# It needs go, curl, and the programs of PostgreSQL (initdb, pg_ctl, psql), which it looks for in
# $PG_BIN, on the PATH and in /usr/lib/postgresql. It starts a database of its own in a new directory,
# and uses the ports 8080, 8081, 8082 and $PG_PORT (5433) of localhost. At the end it stops all that it
# has started and removes the directory. Settings: ROUNDS (3), how often each server is replaced;
# DRAIN (500ms), the setting drain of the servers; EVERY (50ms), how often the load balancer asks.
set -euo pipefail
cd "$(dirname "$0")/.."

ROUNDS=${ROUNDS:-3}
DRAIN=${DRAIN:-500ms}
EVERY=${EVERY:-50ms}
PG_PORT=${PG_PORT:-5433}
if [ -z "${PG_BIN:-}" ]; then
  if command -v initdb > /dev/null; then
    PG_BIN=$(dirname "$(command -v initdb)")
  else
    PG_BIN=$(ls -d /usr/lib/postgresql/*/bin 2> /dev/null | sort -V | tail -1)
  fi
fi
[ -x "$PG_BIN/initdb" ] || { echo "no initdb: set PG_BIN to the directory with PostgreSQL's programs"; exit 1; }
for port in 8080 8081 8082 "$PG_PORT"; do
  if (exec 3<> "/dev/tcp/127.0.0.1/$port") 2> /dev/null; then
    echo "port $port is in use"
    exit 1
  fi
done

dir=$(mktemp -d)
pids=()
stop() {
  disown -a
  for pid in "${pids[@]}"; do kill -9 "$pid" 2> /dev/null || true; done
  "$PG_BIN/pg_ctl" -D "$dir/data" -m immediate stop > /dev/null 2>&1 || true
  rm -rf "$dir"
}
trap stop EXIT

say() { echo; echo "== $*"; }

# await COMMAND...: waits until the command succeeds.
await() {
  for _ in $(seq 400); do
    if "$@" > /dev/null 2>&1; then return; fi
    sleep 0.05
  done
  echo "FAILED: waited too long for: $*"
  exit 1
}

say "PostgreSQL: $("$PG_BIN/postgres" --version)"
"$PG_BIN/initdb" -D "$dir/data" -U postgres -A trust -E UTF8 --locale=C > "$dir/initdb.log" 2>&1 ||
  { cat "$dir/initdb.log"; exit 1; }
"$PG_BIN/pg_ctl" -D "$dir/data" -w -l "$dir/postgres.log" \
  -o "-p $PG_PORT -c listen_addresses=127.0.0.1 -c unix_socket_directories=''" start > /dev/null
go build -o "$dir/" ./cmd/provider ./cmd/balance ./cmd/password
"$PG_BIN/psql" -h 127.0.0.1 -p "$PG_PORT" -U postgres -v ON_ERROR_STOP=1 -qAt << SQL
CREATE TABLE kv (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k));
INSERT INTO kv VALUES ('passwords', 'alice', '$(printf %s alice-secret | "$dir/password")'), ('tenants', 'alice', 'north');
SQL

go build -tags pgx -o "$dir/shop" ./cmd/shop
"$dir/provider" &
pids+=($!)
disown
await bash -c 'exec 3<> /dev/tcp/127.0.0.1/8081'

declare -A server # the process of the server on a port
start() {         # start PORT
  "$dir/shop" -listen="localhost:$1" -drain="$DRAIN" -driver=pgx -postgres=true \
    -dsn="postgres://postgres@127.0.0.1:$PG_PORT/postgres" &
  server[$1]=$!
  pids+=("${server[$1]}")
  await curl -sf "localhost:$1/healthz"
}
start 8080
start 8082

say "clients send orders to both servers"
"$dir/balance" -every "$EVERY" localhost:8080 localhost:8082 &
balance=$!
pids+=("$balance")
sleep 1

for round in $(seq "$ROUNDS"); do
  for port in 8080 8082; do
    say "round $round: replace the server on :$port"
    kill -TERM "${server[$port]}"
    wait "${server[$port]}" || { echo "FAILED: the server ended with the status $?"; exit 1; }
    start "$port"
    sleep 0.5 # both servers work
  done
done

say "what the clients got"
kill -TERM "$balance"
wait "$balance" || { echo "FAILED"; exit 1; }
