#!/usr/bin/env bash
# Run the example application cmd/shop as two servers on one PostgreSQL, with cmd/provider as the
# payment provider, and check what clients see: orders are charged once at most, also when the provider
# does not answer and when a server is killed in the middle and started again. An order that waits is paid
# in the end, although its client does not ask again. The first server runs cmd/shopv1, the first version
# of cmd/shop, until it is updated.
#
# It needs go, curl, and the programs of PostgreSQL (initdb, pg_ctl, psql), which it looks for in
# $PG_BIN, on the PATH and in /usr/lib/postgresql. It starts a database of its own in a new directory,
# and uses the ports 8080, 8081, 8082, 9464, 9465 and $PG_PORT (5433) of localhost. At the end it stops all
# that it has started and removes the directory.
set -euo pipefail
cd "$(dirname "$0")/.."

PG_PORT=${PG_PORT:-5433}
if [ -z "${PG_BIN:-}" ]; then
  if command -v initdb > /dev/null; then
    PG_BIN=$(dirname "$(command -v initdb)")
  else
    PG_BIN=$(ls -d /usr/lib/postgresql/*/bin 2> /dev/null | sort -V | tail -1)
  fi
fi
[ -x "$PG_BIN/initdb" ] || { echo "no initdb: set PG_BIN to the directory with PostgreSQL's programs"; exit 1; }
for port in 8080 8081 8082 9464 9465 "$PG_PORT"; do
  if (exec 3<> "/dev/tcp/127.0.0.1/$port") 2> /dev/null; then
    echo "port $port is in use"
    exit 1
  fi
done

dir=$(mktemp -d)
pids=()
stop() {
  for pid in "${pids[@]}"; do kill -9 "$pid" 2> /dev/null || true; done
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

# await COMMAND...: waits until the command succeeds.
await() {
  for _ in $(seq 200); do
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
go build -o "$dir/password" ./cmd/password
stored() { printf %s "$1" | "$dir/password"; } # stored PASSWORD: what the database keeps for it
sql() { "$PG_BIN/psql" -h 127.0.0.1 -p "$PG_PORT" -U postgres -v ON_ERROR_STOP=1 -qAt "$@"; }
sql << SQL
CREATE TABLE kv (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k));
INSERT INTO kv VALUES
  ('passwords', 'alice', '$(stored alice-secret)'), ('tenants', 'alice', 'north'),
  ('passwords', 'bob', '$(stored bob-secret)'), ('tenants', 'bob', 'north'),
  ('passwords', 'carol', '$(stored carol-secret)'), ('tenants', 'carol', 'south');
SQL

say "the provider on :8081, and two servers: the first version on :8080, and this version on :8082"
go build -o "$dir/provider" ./cmd/provider
go build -tags pgx -o "$dir/shop" ./cmd/shop
go build -tags pgx -o "$dir/shopv1" ./cmd/shopv1
record=$dir/record
start_provider() { # sets $provider to the process
  "$dir/provider" -record "$record" -delay 2s &
  provider=$!
  pids+=("$provider")
  disown
  await bash -c 'exec 3<> /dev/tcp/127.0.0.1/8081'
}
start_provider
dsn="postgres://postgres@127.0.0.1:$PG_PORT/postgres"
start() { # start PORT PROGRAM ARGUMENTS...: sets $server to the process
  "$dir/$2" "${@:3}" &
  server=$!
  pids+=("$server")
  disown
  await curl -s "localhost:$1"
}
start_current() { # start_current PORT [ARGUMENTS...]: starts cmd/shop
  start "$1" shop "-listen=localhost:$1" -provider=localhost:8081 -driver=pgx -postgres=true "-dsn=$dsn" \
    "-metrics=localhost:${metrics[$1]}" "${@:2}"
}
declare -A metrics=([8080]=9464 [8082]=9465) # where a server shows its metrics
by_requests_only=-asking=0 # orders wait until the client sends the PUT again
start 8080 shopv1 -listen localhost:8080 -driver pgx -postgres -dsn "$dsn" -metrics "localhost:${metrics[8080]}"
first=$server
start_current 8082 $by_requests_only
second=$server

# login PORT USER: prints the token.
login() {
  curl -s -i -d "$2-secret" "localhost:$1/login/$2" | tr -d '\r' | sed -n 's/^set-cookie: token=\([^;]*\).*/\1/pI'
}
# request METHOD PORT KEY TOKEN [AMOUNT]: prints the status and the body, or "000 " if there is no answer.
request() {
  : > "$dir/body"
  curl -s -w '%{http_code}' -X "$1" -b "token=$4" -d "${5:-}" -o "$dir/body" "localhost:$2/orders/$3" || true
  echo " $(cat "$dir/body")"
}

# list PORT QUERY TOKEN: prints the status and a page of the orders, all in one line.
list() {
  curl -s -w '%{http_code}' -b "token=$3" -o "$dir/body" "localhost:$1/orders$2" || true
  echo " $(tr '\n' ' ' < "$dir/body" | sed 's/ $//')"
}

# counted PORT SAMPLE: prints the number that the server has counted for it since it started.
counted() {
  curl -s "localhost:${metrics[$1]}/metrics" > "$dir/metrics"
  grep -F "$2 " "$dir/metrics" | cut -d ' ' -f 2 || echo 0
}
# event PORT NAME: the same for an event of the shop.
event() { counted "$1" "wandler_events_total{event=\"$2\"}"; }
# has_counted PORT NAME: the server has counted the event.
has_counted() { [ "$(event "$1" "$2")" -gt 0 ]; }

say "alice logs in at the first server and orders at the second"
alice=$(login 8080 alice)
carol=$(login 8080 carol)
check "200 paid" request PUT 8082 k1 "$alice" 100
check "200 paid 100" request GET 8080 k1 "$alice"

say "the same order again, at the other server: the provider is not asked again"
check "200 paid" request PUT 8080 k1 "$alice" 100
check "1" grep -c "^asked north k1 " "$record"

say "the same key with another amount; and carol, of another tenant, does not see the order"
check "409 Conflict" request PUT 8080 k1 "$alice" 200
check "404 Not Found" request GET 8082 k1 "$carol"
check "200 paid" request PUT 8082 k1 "$carol" 7

say "an order that the provider declines"
check "402 declined" request PUT 8080 k2 "$alice" 101
check "200 declined 101" request GET 8082 k2 "$alice"

say "the provider charges, and its answer is lost: pending, and the next PUT settles the order"
check "202 pending" request PUT 8080 k3 "$alice" 102
check "200 placed 102" request GET 8082 k3 "$alice"
check "200 paid" request PUT 8082 k3 "$alice" 102
check "1" grep -c "^charged north k3 " "$record"

say "the metrics of the first server: it has asked the provider about k2 and k3, and once got no answer"
check "2" event 8080 provider_asked
check "1" event 8080 provider_failed
check "1" counted 8080 'wandler_responses_total{code="202"}'
check "1" counted 8080 'wandler_responses_total{code="409"}'
check "0" counted 8080 'wandler_responses_total{code="503"}'

say "kill -9 of the second server, after the provider has charged and before it has answered"
request PUT 8082 k4 "$alice" 104 > "$dir/lost" &
client=$!
await grep -q "^charged north k4 " "$record"
kill -9 "$second"
wait "$client"
check "000 " cat "$dir/lost"
check "200 placed 104" request GET 8080 k4 "$alice"
start_current 8082 $by_requests_only
second=$server
echo "   the second server runs again"
check "200 paid" request PUT 8082 k4 "$alice" 104
check "200 paid 104" request GET 8080 k4 "$alice"
check "1" grep -c "^charged north k4 " "$record"

say "alice lists the orders of her tenant, three at a time; carol sees those of hers"
check "200 /orders/k1 paid 100 /orders/k2 declined 101 /orders/k3 paid 102" list 8080 "?limit=3" "$alice"
check "200 /orders/k4 paid 104" list 8082 "?after=k3&limit=3" "$alice"
check "200 /orders/k1 paid 7" list 8082 "" "$carol"
check "400 Bad Request" list 8082 "?limit=1001" "$alice"

say "update the first server to this version, while the second goes on"
kill -9 "$first"
check "200 paid" request PUT 8082 k6 "$alice" 100
start_current 8080 $by_requests_only
first=$server
echo "   the first server runs the new version"
check "200 paid 100" request GET 8080 k6 "$alice"
check "200 paid" request PUT 8080 k1 "$alice" 100
check "1" grep -c "^charged north k1 " "$record"

say "without the provider, orders wait"
kill -9 "$provider"
check "202 pending" request PUT 8080 k5 "$alice" 100
check "200 placed 100" request GET 8082 k5 "$alice"

say "kill -9 of both servers; then the provider and a server start again, and nobody sends the order again"
kill -9 "$first" "$second"
start_provider
start_current 8082 -interval=1s
is_paid() { [ "$(request GET 8082 k5 "$alice")" = "200 paid 100" ]; }
await is_paid
check "200 paid 100" request GET 8082 k5 "$alice"
check "1" grep -c "^charged north k5 " "$record"
start_current 8080 -interval=1s
check "200 paid" request PUT 8080 k5 "$alice" 100

say "the same while the servers run: they ask again after each interval"
kill -9 "$provider"
check "202 pending" request PUT 8080 k7 "$alice" 100
start_provider
is_paid() { [ "$(request GET 8080 k7 "$alice")" = "200 paid 100" ]; }
await is_paid
check "200 paid 100" request GET 8082 k7 "$alice"
check "1" grep -c "^charged north k7 " "$record"

say "the metrics say that the servers search for orders, and that an order has waited"
for port in 8080 8082; do
  await has_counted "$port" search_finished
  echo "   :$port: $(event "$port" search_finished) searches, $(event "$port" order_resumed) times an order that waited"
done
has_counted 8080 order_resumed || has_counted 8082 order_resumed || { echo "FAILED: no order has waited"; exit 1; }

say "after a logout at one server the token is good at neither"
curl -s -X POST -b "token=$alice" localhost:8082/logout | sed 's/^/   /'
check "403 Forbidden" request GET 8080 k1 "$alice"
check "403 Forbidden" list 8080 "" "$alice"

say "the database and the provider agree: no order is charged twice, and the paid ones are charged"
sql -F ' ' -c "
  SELECT convert_from(substr(a.tab, 9), 'UTF8'), convert_from(a.k, 'UTF8'), convert_from(a.v, 'UTF8'),
         convert_from(s.v, 'UTF8')
  FROM kv a JOIN kv s ON s.tab = 'states/' || substr(a.tab, 9) AND s.k = a.k
  WHERE substr(a.tab, 1, 8) = 'amounts/' ORDER BY 1, 2" > "$dir/orders"
orders=0
while read -r tenant key amount state; do
  charges=$(grep -c "^charged $tenant $key $amount\$" "$record" || true)
  echo "   $tenant $key $amount: $state, charged $charges times"
  if [ "$charges" -gt 1 ] || { [ "$state" = paid ] && [ "$charges" != 1 ]; }; then
    echo "FAILED"
    exit 1
  fi
  orders=$((orders + 1))
done < "$dir/orders"
if [ "$orders" != 8 ] || grep "^mismatch" "$record"; then
  echo "FAILED: $orders orders"
  exit 1
fi

say "done: all as it should be"
