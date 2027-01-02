# Running a Wandler service

The theorems about a service are about the executions that its model allows. This document says what
you have to do so that the service which you run is one of them, and what you lose if it is not.

It is for people who run a service written with Wandler as several processes on one PostgreSQL. The
example is the shop: the program `cmd/shop`, with its theorems in
`Wandler/Examples/ShopGuarantees.lean`. For a service of your own, read its name instead. The [last
but one section](#services-that-use-more-than-the-shop) is about what the shop does not use.

A **node** is one process of the service. The **provider** is the server that the shop asks to
charge an order. A **proxy** is the program that takes the connections of the clients and passes
their requests to the nodes. It is also the load balancer. A **Store** is the code by which a node uses
PostgreSQL. There are two, `store.Postgres` and `store.SQL`, and a setting chooses one. The **primary** is
the PostgreSQL server that takes changes. A **standby** is another one that gets a copy of them.

* [The setup](#the-setup)
* [A first start](#a-first-start)
* [Settings](#settings)
* [TLS](#tls)
* [PostgreSQL](#postgresql)
* [Several nodes](#several-nodes)
* [How many requests a node answers](#how-many-requests-a-node-answers)
* [What to watch](#what-to-watch)
* [Who makes the assumptions true](#who-makes-the-assumptions-true)
* [Services that use more than the shop](#services-that-use-more-than-the-shop)
* [How this was checked](#how-this-was-checked)

## The setup

```text
 clients ──TLS──> proxy ──HTTP/1.1──> node 1 ──┬──> PostgreSQL, one primary
                    │                          │
                    └────────────────> node 2 ─┤
                                               └──> provider
```

* The nodes keep nothing. All that must survive is in one table of PostgreSQL.
* A supervisor, such as systemd, starts a node again when it has ended.
* A node may be killed at any moment, and any number of nodes may be added. The theorems allow both.
* The provider has [an HTTP API](#the-provider). It must charge an order once at most, however often it is
  asked. The shop asks again after a crash and after a lost answer, and several nodes may ask about one
  order at the same time.

## A first start

This starts two nodes on one computer. It needs Go, a running PostgreSQL 12.4 or later, and `psql`
with the rights of a superuser. Run all of it in one shell, in the root of the repository. The steps
write the file `cookies` there, and later a key and certificates: remove them afterwards.

Build the program from a commit whose checks have passed (`lake build`, and no difference after
`scripts/translate.sh`): the theorems are about that code, and about no other. The tag `pgx` links
in the driver for PostgreSQL.

```sh
go build -tags pgx -o bin/ ./cmd/shop ./cmd/provider ./cmd/password
```

Make a role, a database and the table. The three settings of the role are explained
[below](#settings-of-postgresql). The users are rows of the table too. There must be no other rows:
the theorems are about a shop that starts without sessions and orders. `bin/password` reads a password
and writes what the table keeps for it: a text from which nobody can compute the password.

```sh
psql -d postgres <<'SQL'
CREATE ROLE shop LOGIN PASSWORD 'change-me';
CREATE DATABASE shop OWNER shop;
ALTER ROLE shop SET lock_timeout = '5s';
ALTER ROLE shop SET statement_timeout = 0;
ALTER ROLE shop SET log_min_error_statement = panic;
SQL
export DSN='postgres://shop:change-me@localhost:5432/shop'
psql "$DSN" <<SQL
CREATE TABLE kv (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k));
INSERT INTO kv VALUES
  ('passwords', 'alice', '$(printf %s alice-secret | bin/password)'), ('tenants', 'alice', 'north'),
  ('passwords', 'carol', '$(printf %s carol-secret | bin/password)'), ('tenants', 'carol', 'south');
SQL
```

Of a session the table has the digest of its token, and not the token. So who reads the table, or a backup of
it, finds no password and no token in it. But a password that is short or common can be found by
trying, and the orders are there as they are. So let only the nodes read the table.

Start the nodes. `cmd/provider` stands in for the provider, and charges nobody.

```sh
bin/provider &
bin/shop -driver=pgx -postgres=true -provider=localhost:8081 -listen=localhost:8080 -drain=5s -metrics=localhost:9464 &
node1=$!
bin/shop -driver=pgx -postgres=true -provider=localhost:8081 -listen=localhost:8082 -drain=5s -metrics=localhost:9465 &
node2=$!
until curl -sf localhost:8080/healthz && curl -sf localhost:8082/healthz; do sleep 1; done
```

Log in at one node, and order at the other:

```sh
curl -c cookies -d alice-secret localhost:8080/login/alice        # Logged in
curl -b cookies -X PUT -d 100 localhost:8082/orders/k1            # paid
curl -b cookies localhost:8080/orders/k1                          # paid 100
```

## Settings

A setting is an argument `-name=value`, or a variable `NAME` of the environment.

| setting | default | what it is | must it be the same at all nodes? |
| --- | --- | --- | --- |
| `listen` | `localhost:8080` | the address to listen on | no |
| `provider` | `localhost:8081` | the address of [the provider](#the-provider), `host:port` | **yes** |
| `provider-scheme` | `http` | `https` if the provider speaks TLS | no, but each has to be right |
| `provider-key` | `demo` | the secret that the nodes show to the provider | **yes** |
| `lifetime` | `43200` | how long a session lasts, in seconds | **yes** |
| `driver` | none: a database in memory | `pgx` for PostgreSQL | **yes** |
| `dsn` | none | the address of PostgreSQL, with the password | **the same database** |
| `table` | `kv` | the table | **yes** |
| `postgres` | `false` | `true`: use `store.Postgres`, which locks the keys of a transaction | **yes** |
| `numbered` | `false` | `true`: use `store.SQL`, which uses the level SERIALIZABLE. Not together with `postgres` | **yes** |
| `connections` | `20` | how many connections to PostgreSQL the node may open | no |
| `drain` | `0s` | on SIGTERM, how long to go on before the listener closes | no |
| `interval` | `10s` | how long a node waits between two searches for [orders that stay `placed`](#orders-that-stay-placed) | no |
| `asking` | `8` | how many of these orders a node asks the provider about at the same time, 1000 at most. With `0` it does not search | no |
| `metrics` | none: no such port | the address to answer `GET /metrics` on, for [Prometheus](#what-to-watch) | no |
| `requests` | `false` | `true`: write a line to the standard error for each response | no |

* Give all settings but `dsn` as arguments. The program does not start if an argument has a name
  that it does not know. It does not notice a variable with a wrong name. Without `driver` a node
  has a database of its own in memory, with known passwords, and shares nothing with the others.
* Give `dsn` and `provider-key` as the variables `DSN` and `PROVIDER_KEY`: other users of the computer can
  see arguments.
* Use `-postgres=true` on PostgreSQL. With `-numbered=true`, transactions on different keys can make
  each other fail, and clients get more answers with the status 503.

A unit for systemd. `/etc/shop.env` has the lines `DSN=...` and `PROVIDER_KEY=...`, and only root may read it.

```ini
[Unit]
Description=a node of the shop
After=network-online.target
Wants=network-online.target
StartLimitIntervalSec=0

[Service]
User=shop
EnvironmentFile=/etc/shop.env
ExecStart=/usr/local/bin/shop -driver=pgx -postgres=true -provider=pay.example.com:443 -provider-scheme=https -listen=10.0.0.1:8080 -drain=5s -metrics=10.0.0.1:9464
Restart=always
RestartSec=1
TimeoutStopSec=300

[Install]
WantedBy=multi-user.target
```

`StartLimitIntervalSec=0` is needed: a node ends at once if it cannot reach PostgreSQL when it
starts, and systemd would give up after five such starts. After `TimeoutStopSec` systemd kills the
process. That is a crash, which the theorems allow, but the clients that still wait get no response.

## TLS

**In the proxy.** `cmd/shop` speaks HTTP/1.1 without TLS, so a proxy has to speak TLS with the
clients. The theorems are about the bytes between the proxy and the nodes. So you trust the proxy to
pass on requests and responses as they are. Nobody but the proxy should reach the port of a node:
bind it to a private address, and close it for others with a firewall. If the network between the
proxy and the nodes is not yours alone, it needs protection too, such as a VPN.

Give clients no port without TLS, or only one that redirects. The cookie with the token has no
attribute `Secure`, so a browser would send it there.

**In the process.** A program that listens with `tcp.ListenTLS(address, certificateFile, keyFile)`,
as `cmd/docstls` does, speaks TLS 1.2 and 1.3 itself. Then the theorems are about the data inside
TLS of each client, and you trust Go's `crypto/tls`. Clients can speak HTTP/2, if the program calls
`ServeAll`. When the two files change, new connections get the new certificate: no restart is
needed. If the files do not fit together, the one before stays, and the log says so. You still need
something that spreads the clients over the nodes, such as a balancer that passes on TCP
connections.

To PostgreSQL, use `sslmode=verify-full` in the DSN if it is on another computer. Without it the
driver also takes a connection without TLS.

## PostgreSQL

### What the theorems ask

The model of the database (`Wandler/Kv/Impl.lean`) is one table on which transactions happen one
after the other, each at one moment between its start and its answer, and which never loses one. In
the words of databases: strict serializable and durable. It has no other program that writes.

`store.Postgres` gives that on one PostgreSQL server, under these conditions. The reasons are in
`kv/store/postgres.go`. They are argued there and tested, not proved.

1. **One primary.** All nodes read and write there, and never at a standby.
2. **It loses no commit**: see the settings below, and [failover](#failover-and-backups).
3. **Nobody else changes the table.** Not by hand, and not with triggers, rules, or logical
   replication into it. Reading it is no problem, and `VACUUM` and `pg_dump` are none.
4. **One Store for a table.** Either all nodes have `-postgres=true`, or none has. A node that is
   different does not start: `store: a server uses the table kv with store.Postgres, and this one is
   for store.SQL`. This does not notice other programs.
5. **No pooler that shares connections between statements.** With PgBouncer, use `pool_mode=session`. With `transaction`, condition 4 is not checked reliably any more. `statement` is wrong.

### Settings of PostgreSQL

| setting | value | why |
| --- | --- | --- |
| `fsync`, `full_page_writes` | `on`, the default | otherwise a crash of the computer can lose commits or damage the database |
| `synchronous_commit` | not `off`; the default is `on` | with `off`, a commit that others have seen can be lost in a crash |
| `max_connections` | more than `connections` × nodes, with room for other programs | see below |
| `lock_timeout` | for the role of the service, some seconds | a transaction that waits longer fails. If each of its four tries does, the client gets a 503. Without it, a request can wait as long as somebody holds a lock |
| `statement_timeout` | `0` for the role of the service | a transaction that takes longer fails, as with `lock_timeout`. But a node **ends** if the time is over just after its commit: it cannot know whether the commit happened |
| `transaction_timeout` | `0`, the default, for the role of the service (PostgreSQL 17 and later) | PostgreSQL ends the connection of a transaction that takes longer, and then the node **ends**: it cannot know whether the commit happened |
| `log_min_error_statement` | `panic` for the role of the service | otherwise the log of PostgreSQL has the statements that failed, and these have orders and the names of users, in hexadecimal |
| `log_lock_waits` | `on` | the log says when a transaction waits for longer than a second |
| `tcp_keepalives_idle` | some minutes | PostgreSQL then notices a computer that is gone, and frees its connections |

The isolation level that is set as the default does not matter: both Stores name their own.

### Connections

Each node opens up to `connections` connections, and keeps them. If PostgreSQL has no more, the
transactions that need one fail. In one run with 12 connections for a node that wanted 20, and a
shop that did not try a transaction again, 38% of the answers were a 503. A node that starts then
ends with `FATAL: sorry, too many clients already`. During a
[replacement](#replace-the-nodes-one-at-a-time) the old node has ended before the new one starts, so
that needs no more connections. Requests that find all connections of their node in use wait for
one. Those that only read then share a connection, so more connections do not make them faster, but
writes and lists: see [below](#how-many-requests-a-node-answers).

### Waiting and deadlocks

With `store.Postgres`, two transactions wait for each other only if one writes a key that the other
reads or writes. A transaction takes all its locks at its commit, in one order, so there is no
deadlock between the nodes of the shop. (With `kv.GetForUpdate`, there can be:
[below](#services-that-use-more-than-the-shop).)

What is done by hand can make them all wait: `ALTER TABLE`, `LOCK`, `VACUUM FULL`, `REINDEX`, or a
transaction that somebody left open after one of these. `lock_timeout` keeps clients from waiting
for ever.

A transaction that fails has changed nothing. The shop does it again, up to four times in all
(`kv/retry`), and without a pause between the tries. If each of them fails, it answers 503, and the
client may send the request again.

### When PostgreSQL stops or restarts

A node that gets no answer to a commit cannot know whether the transaction happened. The model has
no answer for its client then. So the node writes

```text
the database did not say whether it committed: stopping
```

and ends with the status 1. All its clients that wait lose their connection, also those whose
requests were fine. **So a supervisor has to start it again.** A node in which no commit was running
goes on, and answers 503 until PostgreSQL is back. After that, each of its broken connections can
still cost one answer a 503, or end the node if a commit is the first to use it.

So expect this when PostgreSQL restarts under load: nearly all nodes end, they are started again and
end again with `failed to connect to` until PostgreSQL is there, and then they work. Nothing has to
be repaired: an order that was placed and not settled stays `placed`, and the nodes go on with it by
themselves when they have started. We restarted PostgreSQL twice, with `pg_ctl stop -m fast` and `-m immediate`, under
load, with a loop that started the nodes again after a second. Both nodes answered as before within
about a second of the database.

### Failover and backups

No step of the model takes back a commit. So **if a failover loses a commit, no theorem holds from
then on.** For example, a client that was told `paid` gets a 404 for its order, which `order_stays`
rules out. A token is good again after its logout (`no_order_after_logout`). The same is true if you
restore an older backup.

* **Asynchronous replication**, the default, loses what the standby did not have when the primary
  failed. We tried it: the shop answered `paid` while the standby was cut off, the primary was
  killed, the standby was promoted, and both nodes answered 404 for the order.
* **Synchronous replication** tells nobody of a commit before the standby has it: set
  `synchronous_standby_names`, and leave `synchronous_commit` at `on`. In the same run the `PUT` got
  no answer, so nobody was told of the order that was lost. The price: all commits wait while there
  is no standby. Two standbys, of which one has to answer (`ANY 1 (a, b)`), make this less likely.

With synchronous replication, keep to these rules. PostgreSQL does not see to them.

1. Stop the old primary for good before the standby becomes the primary. If nodes can reach both,
   there are two databases, and two amounts for one order.
2. Promote a standby that was synchronous, and the one that has received most if there are several.
3. Do not promote after the old primary has restarted without its standby. After a restart it shows
   commits that the standby may not have. The same holds after somebody has cancelled a commit that
   waited for the standby (`pg_cancel_backend`, or a fast shutdown).

This is what the documentation of PostgreSQL says, and one run. It is not proved, and
`kv/store/postgres.go` does not count on it. The nodes find the new primary by themselves if the DSN
names both servers:

```text
postgres://shop:change-me@db1:5432,db2:5432/shop?target_session_attrs=read-write
```

If commits were lost in spite of this, the provider still knows what it has charged. A client that
sends its `PUT` again gets `paid`, and the order is not charged a second time.

### Changes by hand

The model has no step in which somebody else changes the database. So stop all nodes before you add
a user, change a password or a tenant, or delete rows. Then the next start is a new execution.
To give a user a new password:

```sh
psql "$DSN" -c "UPDATE kv SET v = '$(printf %s alice-secret | bin/password)'
  WHERE tab = 'passwords' AND k = 'alice'"
```

The sessions of the user go on. Empty their rows (`v = ''`) if they should end too.

`nodes_correct` (`Wandler/Examples/ShopNodes.lean`) is a theorem for every database that holds a
state of the model at the start. The theorems of `ShopGuarantees.lean` are for a database without
sessions and orders at the start.

Nothing in the program needs the stop: each request reads the rows of the user again. But what
happens then is covered by no theorem.

The table `sessions` only grows: a logout and the end of a session empty a row, and do not remove
it. To remove all sessions, stop the nodes first. Afterwards all users have to log in again:

```sql
DELETE FROM kv WHERE tab = 'sessions';
```

### Tables with columns

A service whose program uses package `kv/rows` has tables with columns, and the Store `store.Postgres` keeps each of
them in SQL tables of its own. The shop has none. `cmd/booktable` has two, and for its table `calendar`, which has an
index of the column `room`, PostgreSQL has the tables `calendar` and `calendar_by_room`. The other Store, `store.SQL`,
keeps everything in the one table `kv`, as bytes.

A node makes the SQL tables that are not there when it first uses them, so its user needs the right to make tables
for the first start. It never changes a table that is there. If the columns, their types or the primary key of a
table are not what the program declares, or the encoding of the database is not `UTF8`, the node says so in its log
once, and every request that uses the table gets 503 until the node is started again. Nothing is written then.

What the theorems ask of you, beside what they ask for the table `kv`:

* **Read as you like.** `psql` and other programs may read these tables with plain SQL. A program that reads
  several of them, or a table and its index, sees them as of one moment if it does so in one statement, or in one
  transaction at `REPEATABLE READ`.
* **Do not write.** No other program writes to these tables, as for `kv`: it would not take the locks of the nodes.
  For a change by hand, stop all nodes, and change a table and the tables of its indexes together: `calendar_by_room`
  has the same rows as `calendar`. The nodes do not check that.
* **Do not change the columns while a node runs**, and do not drop or rename a table, add a trigger, or add a
  constraint that can refuse a row. You may add indexes of PostgreSQL, which change how rows are found and not what
  they are.
* **All nodes declare a table in the same way.** To add an index to a table, or a table, the nodes can be replaced
  one at a time. To add or remove a column, stop all of them. [rows.md](rows.md#changing-a-table-while-servers-run)
  says what has to hold in each case.
* **A name that was used without columns stays so** while a node still uses it. A version that declares a table
  whose name the version before used in the table `kv` does not use it while `kv` has rows of that name, and says so
  in its log: stop all nodes and move the rows first. A node of a version that does not declare the table does not
  see the rows of the SQL tables at all, and nothing tells it. So the two versions must not run together.
* **An index that was added has to be emptied and filled** before a version reads it. While a version runs that does
  not know the index, the index gets rows that are wrong, and nothing tells it: requests then see rows that were
  changed or removed. [rows.md](rows.md#changing-a-table-while-servers-run) has the steps.
* **Stay with one Store.** `store.SQL` does not read these SQL tables, and `store.Postgres` does not read what
  `store.SQL` has put into `kv` under these names. To change it, stop all nodes, move the rows, and empty the tables
  they came from. `store.OpenSerializable` returns an error while the SQL tables of a declared table have rows.
* **All nodes find the tables under the same names**: they need the same `search_path`. Two services in one database
  share a table that both declare, also if each has another table for the rest (`-table`).

A text in such a table is UTF-8 without a zero byte, an int is at most 2^63 − 1, and a time is at most the last second
of the year 9999. A request that would store something else gets 503 each time, if the program does not refuse it
before.

## Several nodes

### The proxy

A node answers `GET /healthz` with 200 if it wants requests, and with 503 after a SIGTERM. The proxy
should send requests only to nodes that have answered 200. `/healthz` does not ask the database. If
PostgreSQL is away, it is away for all nodes, and no proxy can help. Do not use it to decide whether
to kill a node: a node that answers 503 is at work.

`haproxy.cfg` for HAProxy, for the two nodes from above:

```haproxy
global
    maxconn 4000

defaults
    mode http
    option redispatch
    timeout connect 5s
    timeout client 60s
    timeout server 200s

frontend public
    bind :8443 ssl crt shop.pem alpn h2,http/1.1
    default_backend nodes

backend nodes
    option httpchk GET /healthz
    default-server check inter 1s fall 1 rise 2 maxconn 500
    server node1 localhost:8080
    server node2 localhost:8082
```

* `timeout server` is more than the longest time that a node takes. The shop waits for the provider
  for up to a minute to connect, a minute to send and a minute for the answer.
* `maxconn` is less than the 1000 connections that a node serves at once. When they are all in use,
  a node does not answer `/healthz` either.
* `fall 1`: HAProxy sends no more requests after the first 503.

To try it, make a certificate, and go to the nodes through the proxy. `shop.pem` has the certificate
and its key.

```sh
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -subj /CN=localhost \
  -addext subjectAltName=DNS:localhost -keyout key.pem -out certificate.pem
cat certificate.pem key.pem > shop.pem
haproxy -f haproxy.cfg &
sleep 3
curl --cacert certificate.pem -b cookies https://localhost:8443/orders/k1     # paid 100
```

### Requests that are sent twice

If a proxy sends a request to a second node because the first did not answer, these are two requests
for the model, and both may happen. The theorems hold, as they are about any requests that arrive.
Whether that is good for the client depends on the service:

| request | sent twice |
| --- | --- |
| `PUT /orders/KEY` | one order, with one amount, charged once (`one_amount`, and the provider). It is meant to be sent again after no answer, 202 or 503 |
| `GET` | no harm |
| `POST /login/NAME` | two sessions. The client knows one token, and the other ends with time |
| `POST /logout` | the second gets a 403. The session is over |

HAProxy with the configuration above sends a request again only if it got no connection to the node.
Then the node has not seen it. Before you let a proxy do more (`retry-on` in HAProxy), check that
every request of your service may be sent twice.

### Logins take CPU time

To check a password, a node computes for some tens of milliseconds to a few hundred, on purpose: who has the table
and tries passwords needs as long for each. It does the same for a name that nobody has. At most half of
the CPUs that the process may use (`GOMAXPROCS`), and at least one, do this at a time. The other
logins wait, so that the node has time for all other requests.

Measured with 32 clients that logged in all the time, 4 that read an order, `GOMAXPROCS=4`, and the
database in the memory of the node:

| | logins per second | 99 of 100 `GET`s took less than |
| --- | --- | --- |
| no logins | | 0.9 ms |
| as it is | 24 | 0.6 ms |
| without the limit on CPUs | 46 | 290 ms |

With PostgreSQL on the same computer, the time of 99 of 100 `GET`s went from 5 to 12 ms.

* Nothing limits how many logins wait. With these 32 clients one waited for up to 1.6 seconds. So
  somebody who sends many logins makes those of the others slow. Let the proxy refuse them. These lines in
  the `frontend` of the configuration above answer 429 while one address sends more than 10 logins in 10 seconds:

  ```text
    stick-table type ipv6 size 100k expire 1m store http_req_rate(10s)
    http-request track-sc0 src if { path_beg /login/ }
    http-request deny deny_status 429 if { path_beg /login/ } { sc0_http_req_rate gt 10 }
  ```

* Package `account` also counts the wrong passwords for each user, in the database: after 10 in 60 seconds, all nodes
  answer 429 to logins as this user and changes of the password until the 60 seconds are over. This is against those who
  guess passwords from many addresses. But it lets anybody who knows a name keep its user from logging in, with 10
  requests in each minute. Sessions are not touched by it. So limit the addresses at the proxy too, also for the path that
  changes passwords. (The shop has logins of its own, which do not count.)
* A login that has begun goes on after its client has given up.
* A login that waits holds a connection to the node, and none to PostgreSQL.

### The provider

To charge the order `KEY` of `TENANT`, a node sends this, with the setting `provider-key` in the place of
`demo`:

```
PUT /charges/TENANT/KEY HTTP/1.1
host: localhost:8081
authorization: Bearer demo
content-type: application/json
content-length: 16

{"amount":"100"}
```

The provider answers with the status 200 or 201, and with a JSON object whose member `state` is `"paid"` or
`"declined"`, such as `{"id":"ch_1","amount":"100","state":"paid"}`. The shop does not look at the other
members, so a provider may add some. Everything else is no answer for the shop, and the order stays
`placed`: another status, a response that is cut off, a body that is not JSON, an object with the same name
twice, or another `state`, such as `"pending"`. If your provider has other paths or names, change
`examples/shop/provider.go`, and its model and proof.

* `PUT` may be sent again (RFC 9110, 9.2.2), and the nodes do so. The path names the order, and no two
  orders have the same path (`charge_paths_differ`). The provider must charge once for a path at most, and
  answer all requests for it the same.
* With `-provider-scheme=https` the computer of the node has to trust the authority that signed the
  certificate of the provider, and the certificate has to be for the host in `provider`.
* `TENANT` is the name of the tenant with `%XX` for each byte that is not a letter, a digit, `-`, `.`, `_` or
  `~`. So the tenant `north shop` has the path `/charges/north%20shop/KEY`, and a tenant may have any name
  (`chargeRequest_askable`). But do not call one `.` or `..`, or nothing: many servers take these for steps
  in the path, and then do not find the order.
* `curl` can ask, too. Do not do this with a real provider: it charges the order.

  ```sh
  curl -X PUT -H 'Authorization: Bearer demo' -d '{"amount":"100"}' localhost:8081/charges/north/k1
  # {"id":"ch_1","amount":"100","state":"paid"}
  ```

### Orders that stay `placed`

An order is `placed` from the moment when the shop has taken it until the answer of the provider is
stored. If the provider does not answer, or the node is killed in between, it stays `placed`. Each
node searches for such orders when it starts, and again after each `interval`, and asks the provider
about them, `asking` at a time. The client need not send its `PUT` again, but it may.

* Each node asks about all orders that wait, in each round. So with three nodes the provider is asked
  up to three times in an interval about the same order, always with the same bytes. If a connection is
  closed before a response has come, a node may ask a second time at once.
* A round waits for the slowest answer of each `asking` orders. While the provider takes connections
  and does not answer, that can be a minute or more. With many orders, a larger `asking` helps.
* No theorem says that an order is settled at some time. What is proved is that each order that waits
  has a row in the table `unsettled`, where the nodes search.

### Replace the nodes one at a time

On SIGTERM a node answers 503 at `/healthz`, goes on serving for the time `drain`, closes its
listener, answers the requests that have begun to arrive, and ends with the status 0. It does not
wait for the orders that it asks the provider about without a request: another node goes on with
them. Set `drain` to more than the time in which the proxy notices the 503: with the configuration
above that is a second, and `-drain=5s` is enough. Send SIGTERM only once. The second one ends the
process at once.

For each node:

```sh
kill -TERM $node1
wait $node1
bin/shop -driver=pgx -postgres=true -provider=localhost:8081 -listen=localhost:8080 -drain=5s -metrics=localhost:9464 &
node1=$!
until curl -sf localhost:8080/healthz; do sleep 1; done
sleep 4
```

The last line is for the proxy: it sends requests to the node after two good answers (`rise 2`). If
you stop the next node before that, no node is left.

With `systemctl restart`, systemd does the first four lines. `scripts/update-shop.sh` does all this
under load with a small balancer of its own.

### Nodes of different versions

While nodes are replaced, two versions run at the same time. The theorems also hold then, if

* each version is proved for the same model. For the shop, `Version` in
  `Wandler/Examples/ShopNodes.lean` lists the programs that may run together: `cmd/shop` and its
  first version `cmd/shopv1`. For your own service, `App.adequacy_service_of` asks for such a list;
* both keep their data in the same tables in the same way, and use the same Store;
* both are built with the same version of the packages of Wandler, and of `examples/shop` for the
  shop. So a program that was built before the table `unsettled` existed is not one of them: see
  [below](#from-a-version-without-the-table-unsettled);
* the settings marked with **yes** [above](#settings) are the same. `cmd/shopv1` has the provider
  `localhost:8081` with the key `demo`, without TLS, and the lifetime 43200, and no settings for them.

A node that was built before the provider had an HTTP API sends it a line of text instead. No theorem is about
a mixture of both, and a provider with one of the two protocols does not understand the other nodes. So let
the nodes settle the orders that wait, stop them all, and start the new ones, as [below](#when-all-nodes-have-to-stop)
for another provider. An order that still waits is charged a second time, unless the provider knows by its
tenant and key that it has charged it over the old protocol.

A node that was built when the shop sent the names of tenants to the provider as they are has another path for the
orders of a tenant whose name has one of ``! $ & ' ( ) * + , ; = : @ / %``. The provider may take the two paths
for two orders. So if there is such a tenant, do the same: let the nodes settle the orders that wait, stop them
all, and start the new ones.

A node that was built before the shop had the list of orders answers 404 to `GET /orders`. So let clients
use it only after all nodes have been replaced.

Going back to the old version has the same conditions. If they do not hold, as when the new version
has another model or other tables, stop all nodes, change the database, and start the new version.
Its theorems ask that the database then holds a state of its model.

### From a version without the table `unsettled`

`cmd/shop` once did not go on with orders by itself, and did not write the rows in `unsettled`. That
version also keeps passwords and tokens as they are, so none of its nodes may run together with those of this
version: see [the next section](#from-a-version-that-keeps-passwords-and-tokens-as-they-are). While all nodes
are stopped, replace both as it says, and also add the rows for the orders that wait:

```sh
psql "$DSN" <<'SQL'
INSERT INTO kv (tab, k, v)
  SELECT 'unsettled', k || ' ' || substring(tab FROM 8), '' FROM kv
  WHERE substring(tab FROM 1 FOR 7) = 'states/' AND v = 'placed'
  ON CONFLICT DO NOTHING;
SQL
```

Without the rows the new nodes do not find these orders, and each waits for a `PUT`. `nodes_correct` is for
a database in which every order that waits has its row. That version asked the provider with a line of text.
The new nodes ask about these orders over HTTP, so the provider has to know by the tenant and the key which of
them it has charged already: [see above](#nodes-of-different-versions).

### From a version that keeps passwords and tokens as they are

`cmd/shop` once had the password itself in the table `passwords`, and the token itself in `sessions`. To a node of
this version, such a row fits no password, and no session has such a token: the user gets a 403. And a
node of the older version takes the new text itself for the password, and the digest for the token. So the
two must not run together, and no older node may start again afterwards.

The older version also asks the provider with a line of text, and not over HTTP. So let its nodes settle the
orders that wait before you stop them: [see above](#nodes-of-different-versions).

Stop all nodes. Then replace the passwords and the tokens. A token has 32 bytes, and its digest 64:

```sh
psql "$DSN" -qAtF , -c "SELECT encode(k, 'hex'), encode(v, 'hex') FROM kv
    WHERE tab = 'passwords' AND v NOT LIKE 'pbkdf2-sha256\$%'" |
  while IFS=, read -r user password; do
    stored=$(printf %s "$password" | xxd -r -p | bin/password) || exit 1
    echo "UPDATE kv SET v = '$stored' WHERE tab = 'passwords' AND k = decode('$user', 'hex');"
  done > passwords.sql &&
psql "$DSN" -q1 -v ON_ERROR_STOP=1 -f passwords.sql &&
psql "$DSN" -c "UPDATE kv SET k = convert_to(encode(sha256(k), 'hex'), 'UTF8')
  WHERE tab = 'sessions' AND length(k) = 32" &&
psql "$DSN" -c 'VACUUM FULL kv'
```

Then start the new nodes. The users keep their passwords, and sessions and orders go on
(`nodes_correct`).

* A user whose password was empty cannot be converted: the first part stops there, and changes nothing. Give the
  user another password first.
* `VACUUM FULL` writes the table again without the old rows. The old passwords and tokens are still in backups, in
  the archive of the write-ahead log, and maybe in the log of PostgreSQL. If others can read these, let the users
  choose new passwords, and [remove all sessions](#changes-by-hand).
* There is no way back to the older version but to give all users new passwords.

### When all nodes have to stop

These cannot be changed one node at a time:

* **`provider`.** An order is `placed` when a provider may have charged it, and the answer was lost.
  A node with another provider would have that one charge it a second time, as soon as it starts. So
  let the nodes settle these orders with the old provider first: send them no more requests, wait
  until this finds no row, and then stop them.

  ```sh
  psql "$DSN" -c "SELECT convert_from(substr(tab, 8), 'UTF8') AS tenant, convert_from(k, 'UTF8') AS key
    FROM kv WHERE substr(tab, 1, 7) = 'states/' AND v = 'placed'"
  ```

* **`provider-key`.** The theorems are about nodes that all have the same key. If the provider takes the old
  and the new key for a time, it does no harm to replace the nodes one by one: the orders and their paths
  are the same. But no theorem says it.
* **`lifetime`.** A session keeps the end that it got at its login. With two lifetimes the theorems
  about the end of sessions say nothing.
* **A version that keeps passwords and tokens as they are**, [see
  above](#from-a-version-that-keeps-passwords-and-tokens-as-they-are).
* **The Store**, `-postgres=true` or `-numbered=true`. A node with the other one does not start.
* **The table or the database.** Nodes with different tables are different shops.

That all nodes have stopped shows in PostgreSQL: the role has no more connections.

```sh
psql -d shop -c "SELECT count(*), application_name FROM pg_stat_activity WHERE usename = 'shop' GROUP BY 2"
```

With `application_name=node1` in the DSN of each node, this also says which node has how many.

### Clocks

Let every computer set its clock from the network (NTP), and watch that it does. Nearly all theorems
hold whatever the clocks show. What depends on them:

* A node with a clock that is ahead ends sessions too early.
* A node with a clock that is behind accepts a session too long, until a node whose clock is right
  sees the token. From then on the session is over at every node (`no_order_after_refusal`).
* If no clock is more than `skew` seconds wrong, no session is used `lifetime + 2 * skew` seconds
  after its login. `no_order_after_lifetime` is the only theorem that assumes anything of the
  clocks.

Each answer at `/healthz` says what the clock of the node shows, in seconds, so you can compare
them:

```sh
for address in localhost:8080 localhost:8082; do
  echo "$address: $(curl -si $address/healthz | tr -d '\r' | sed -n 's/^shop-time: //p'), here $(date +%s)"
done
```

## How many requests a node answers

Measured with the shop on one computer, which also ran PostgreSQL, the provider and the clients, and other
programs. The table had 10000 orders. Each node had `GOMAXPROCS=4` and 20
connections, and each client sent its next request when the last one was answered. A `GET` is for one
order, a list is one of 100 orders, and a `PUT` places a new order, which the provider charges. These are requests
per second, and the time in which 99 of 100 were answered:

| | 1 client | 16 clients | 128 clients | 128 clients, 2 nodes |
| --- | --- | --- | --- | --- |
| `GET` | 480, 3 ms | 5300, 4 ms | 19000, 10 ms | 17000, 12 ms |
| list | 440, 3 ms | 4000, 6 ms | 4300, 34 ms | 5600, 29 ms |
| `PUT` | 140, 14 ms | 1800, 12 ms | 3100, 49 ms | 4400, 41 ms |
| login | 13, 81 ms | 27, 610 ms | 27, 4800 ms | |

Use the numbers to see what matters, and measure with your own computers:

* **The distance to PostgreSQL.** A node asks PostgreSQL five times for a `GET` or a list, and six times for a
  `PUT`, and waits for each answer before it asks again. When each answer took 1 ms more, as over a network, a
  `GET` took 10 ms instead of 2, and 128 clients got 8200 `GET`s, 1600 lists or 1700 `PUT`s per second from
  a node. So put the nodes near to PostgreSQL.
* **The CPU time of PostgreSQL.** With 128 clients it was 0.15 ms for a `GET`, 0.6 ms for a list, and 1 ms for a
  `PUT`, and that of the node was 0.14, 0.6 and 0.4 ms. All nodes share the one PostgreSQL, so more
  nodes help as long as it has CPU time and its disk can keep up with the commits. A `PUT` has two commits.
* **`connections`.** With 128 clients of one node:

  | `connections` | `GET` | list | `PUT` |
  | --- | --- | --- | --- |
  | 10 | 20000, 10 ms | 3400, 43 ms | 1700, 83 ms |
  | 20 | 19000, 12 ms | 4700, 34 ms | 3200, 56 ms |
  | 40 | 21000, 9 ms | 5600, 31 ms | 4500, 40 ms |
  | 80 | 20000, 10 ms | 6100, 34 ms | 5600, 35 ms |

  So give a node that has many writes at a time more than 20, if `max_connections` has room for that.
* **Logins** [take CPU time on purpose](#logins-take-cpu-time).

`internal/shopload` made the requests, and `internal/shopload/fill.sql` the table. `internal/plainshop` is the same shop with
`net/http` and pgx and without proofs, to compare with.

## What to watch

**The metrics of the nodes.** With the setting `metrics` a node answers `GET /metrics` on an address
of its own, in the text format of Prometheus. The nodes above do so on the ports 9464 and 9465:

```sh
curl -s localhost:9464/metrics
```

This port has no TLS and asks for no password: let nobody reach it but those who collect the
metrics. For Prometheus, in `prometheus.yml`:

```yaml
scrape_configs:
  - job_name: shop
    scrape_interval: 15s
    static_configs:
      - targets: ['localhost:9464', 'localhost:9465']
```

| question | query | what to expect |
| --- | --- | --- |
| Do the nodes run? | `up{job="shop"}` | 1 for each node. A node that is being replaced is away for some seconds |
| How often do they start again? | `resets(wandler_response_seconds_count[1h])` | 0 but for updates. A node that ends again and again is seen here, and not at the proxy, as the others take over |
| How many requests come, and how are they answered? | `sum by (code) (rate(wandler_responses_total[5m]))` | With `/healthz`: one or more each second for each node |
| Does the database refuse transactions? | `sum(rate(wandler_events_total{event="transaction_refused"}[5m]))` | no result, or 0. See below |
| Do transactions disturb each other? | `sum(rate(wandler_events_total{event="transaction_retried"}[5m]))` | few for each request. A client notices none of them but a little time |
| Does the provider answer? | `sum(rate(wandler_events_total{event="provider_failed"}[5m])) / sum(rate(wandler_events_total{event="provider_asked"}[5m]))` | no result, or 0. More says which share of the questions got no answer, or one that the shop does not know |
| How many orders wait for the provider? | `rate(wandler_events_total{event="order_resumed"}[5m]) / ignoring(event) rate(wandler_events_total{event="search_finished"}[5m])` | about 0. It is how many orders that wait a node finds in one search. [See above](#orders-that-stay-placed) |
| Do the nodes search for them? | `increase(wandler_events_total{event="search_finished"}[5m])` | 300 s divided by `interval`, so 30 by default, and less while the provider is slow. 0 for a long time says that a node asks about so many orders, or so slowly, that it does not get to the end. With `asking=0` there is no result |
| How long do requests take? | `histogram_quantile(0.99, sum by (le) (rate(wandler_response_seconds_bucket[5m])))` | A `PUT` has the time of the provider in it |
| How near is a node to its limit of 1000 connections? | `wandler_open_connections` | less than `maxconn` at the proxy |
| Do clients get all of each response? | `sum(rate(wandler_cut_total[5m]))` | about 0: some clients go away |
| Does something come that is no request? | `sum(rate(wandler_refused_total[5m]))` | about 0, as the proxy refuses most of it |

All counters are of one process, and begin with 0 when it starts. A counter with a `code` or an
`event` is there from the first time on that the node counts it. So "no result" says that it has not
happened since the nodes started, and the first time is not in a `rate`. The numbers are for you,
and no theorem is about them.

**The share of answers with the status 503, at the proxy.** The nodes count only what they answer.
The proxy also answers 503 itself, if it reaches no node. A 503 of a node says one of two things. At
`/healthz`, the node is about to end. At any other path, the database has refused the transaction
four times, and the request has changed nothing in it: this is `transaction_refused`, which also
counts the transactions of orders that a node goes on with by itself. Only `GET /orders` reads in a
transaction of another kind, which others cannot make fail and which is tried once: if the database
fails then, the 503 is not in `transaction_refused`. In one run with 55938 requests through the proxy, in
which both nodes were replaced, there was no 503. If there are many, the reason is one of these:
PostgreSQL is away, or has too few connections; transactions wait longer than `lock_timeout`; or many
clients change the same key. The metrics do not say which one it is.
The log of PostgreSQL does, except for a connection that did not reach it.

**Whether the database works for a node.** A login with a user that does not exist changes nothing,
and gets a 403 if the database answers, and a 503 if not:

```sh
curl -s -o /dev/null -w '%{http_code}\n' -d x localhost:8080/login/nobody     # 403
```

**The log of the nodes**, which is their standard error. In normal operation it is empty, if
`requests` is not set.

| text | what happened | what to do |
| --- | --- | --- |
| `the database did not say whether it committed: stopping` | The connection was lost during a commit, and the node has ended | Nothing, if the supervisor starts it. If it happens often, look at PostgreSQL, at `statement_timeout` and at the network |
| `failed to connect to` ... | At its start the node did not reach PostgreSQL, and has ended | The rest of the text has the reason. Passwords are not in it |
| `store: a server uses the table kv with` ... | Another node has another Store | Give all nodes the same setting. After all have stopped, PostgreSQL may need a while to notice a computer that is gone |
| `"-x=y" is not an argument of this program` ..., `lifetime is not a number of seconds`, `cannot listen on` ... | The settings are wrong, or another process has the port | Correct them |
| `wandler: a handler panicked:` ... | A handler had a panic. One client got a 500, or no answer | The theorems rule this out for a program that is proved. Report it |
| `tcp: accept` ... `; trying again in` ... | The process has too many files open, for example | Raise the limit of open files. A node may need two for each client, and those for the database |
| `tcp: cannot use the certificate:` ... | The new files for TLS do not fit together (`tcp.ListenTLS`). The old certificate is still in use | Replace both files |

**In PostgreSQL:** the lag of the standby (`pg_stat_replication`), the connections in use, the waits
that `log_lock_waits` writes, and the size of the table.

**A record of the requests.** With `-requests=true` a node writes a line to its standard error for
each response:

```text
2027-01-02T03:04:05.678Z method="PUT" path="/orders/k1" proto="HTTP/1.1" status=200 bytes=5 ms=4.153
```

The path of a login has the name of a user. Tokens, passwords, amounts and what follows a `?` are
not in the line, and the address of the client is not either: behind a proxy the node sees only that
of the proxy. The proxy can write a record too. There, do not write the cookie, as it has the token.

## Who makes the assumptions true

A theorem of `ShopGuarantees.lean` holds for the executions that its hypotheses and the model
describe. For each of these assumptions:

| assumption | who makes it true, and how | if it does not hold |
| --- | --- | --- |
| The programs are those of the theorems (`Version`) | Who builds: from a commit whose checks have passed, without changes | The theorems say nothing about the program |
| All nodes have the same provider, its address and key, and the same lifetime (`ShopExecution provider lifetime`) | Who starts the nodes: the same settings | An order can be charged by two providers. A session can last longer than you think |
| The shop has no sessions and orders when the first node starts (`OnlyUsers`) | Who creates the table: rows only in `passwords` and `tenants` | An order or a token may come from nowhere. What is left is `nodes_correct`, if the rows are a state of the model |
| Transactions happen one after the other, and every read sees all that committed before (`Wandler/Kv/Impl.lean`) | Who runs PostgreSQL: one primary, no standby for the nodes, one Store, a pooler with `pool_mode=session` | Two users can place two orders under one key. A token can be good after its logout |
| No commit is lost (the same) | Who runs PostgreSQL: `fsync`, `synchronous_commit`, a failover only to a standby that has all commits | Orders that were `paid` are gone. Sessions that were over are good again |
| Nobody else writes to the table (the same) | All who have the password: changes by hand only while all nodes are stopped | No theorem holds from then on |
| The clocks are at most `skew` seconds wrong (`ClocksWithin`) | Who runs the computers: NTP, and a look at `shop-time` | Only `no_order_after_lifetime` is lost |
| The bytes at the nodes are those of the clients | Who runs the proxy and the network: TLS for clients, and no other way to the nodes | The theorems hold for what the nodes see. Somebody in between can read tokens and change orders |
| The provider charges an order once at most, and answers the same when it is asked again | The provider. No theorem says it: they say that it is asked with the same bytes | An order is charged twice |
| What a node reads on a connection to the provider comes from the provider, and nobody else reads what it sends | Who runs the nodes: `-provider-scheme=https`, or a network of its own | Somebody in between can say that an order is `paid`, and learns the key |
| Nobody can guess a token, or find another one with the same digest | Go's `crypto/rand` and `crypto/sha256`. No theorem says it | Who does is that user |
| A password fits the text that was made from it, and another one does not | Go's `crypto/pbkdf2`, and who makes the rows, with `bin/password`. No theorem says it: they say that somebody logged in with a password that fits | Who sends another password that fits is that user |
| Go, the operating system, the driver pgx and PostgreSQL do what the models say | Who chooses their versions. The list is in the section [Limits](../README.md#limits) of the README | Nothing is sure |

These need nobody's care. The theorems allow all of them:

* A node or its computer crashes at any moment, and starts again, or never.
* Connections break, and requests and answers are lost.
* Clients and proxies send requests twice, late, in any order, and to any node.
* The provider does not answer, or is slow, or answers anything.
* The database refuses a transaction, or does not say whether it has committed it.
* The clocks jump, except for `no_order_after_lifetime`.

The theorems never say that an answer comes. Whether the service is there is up to all that this
document describes, and is tested, not proved.

## Services that use more than the shop

**`kv.GetForUpdate`** takes the lock of a key when it reads it. The order of the locks is then up to
the program, and there can be deadlocks. PostgreSQL notices one after `deadlock_timeout` (a second)
and makes one of the transactions fail, which changes nothing. PostgreSQL ends a transaction that
holds locks and does nothing for 10 seconds.

**`kv.List` in a transaction that writes.** Such a transaction, to whatever table it writes, waits at
its commit for all transactions that write to the listed table, and these wait for it. If such
transactions are frequent, the nodes work one after the other on that table. One that only reads makes
nobody wait. The shop lists a table only in such transactions.

**HTTP/2 (`ServeAll`).** A connection carries up to 100 requests at a time, and the node works on
them at the same time. So a proxy that speaks HTTP/2 to the nodes needs few connections, and
`maxconn` in the configuration above no longer limits the requests. `cmd/shop` speaks only HTTP/1.1.

**Large bodies over HTTP/2 (`Config.MaxWindow`).** Of a large request a client sends at most
`MaxWindow` bytes, 1 MiB by default, for each round trip to the node. If clients are far away and
uploads are slow, make it larger. With `ServeAllUploads`, a connection whose handlers do not read
then makes the node keep up to `MaxLarge` times `MaxWindow` bytes, and 6 MiB for its other requests.
A proxy in front of the nodes has windows of its own, which count for the clients.

**Responses in parts (`Flush`).** The client gets a part when the handler sends it, if the proxy
does not hold it back. For such a service, the limits of time of the proxy are about the pause
between two parts. Over HTTP/2, a node gives up a response of which the client, or the proxy, has
let nothing leave for more than a minute. Clients of HTTP/1.0 get the whole response at the end.

**A record of responses and metrics (`Config.Log`, `observe`).** The server calls the function `Log`
for each response. `observe.Print` writes a line to the standard error, so the log is not empty any
more. The line has the path without what follows a `?`, and no header fields, bodies or addresses of
clients. `observe.Count` counts the response. `observe.Event("provider_asked")` counts that
something has happened in the program, under a name that it chooses.
`observe.Serve("localhost:9464")` answers `GET /metrics` for Prometheus, on a port of its own and
without TLS: let nobody reach it but those who collect the metrics.

**Calls to servers with TLS (`tcp.DialTLS`, `Ask`).** The computer of the node has to trust the
authority of the other server. `SSL_CERT_FILE` names a file with others. A server that is not
trusted is in the log: `tcp: ADDRESS:` and the reason.

## How this was checked

All blocks of commands above were taken from this file and run in their order, with PostgreSQL
17.12, HAProxy 2.8.30 and Go 1.27.4 on Linux. The queries for the metrics were sent to Prometheus
3.17.0, which collected from two nodes, with and without a provider. The unit was checked with
`systemd-analyze verify`, and not run: where this document says what happens when nodes are started
again, a loop in a shell did that. The limit on logins was tried with HAProxy, and the change of
passwords and tokens on a table that a node of the older version had used. The advice about PgBouncer, and
about a standby on another computer, was not tried.

`scripts/demo-shop.sh` and `scripts/update-shop.sh` start PostgreSQL, a provider and two nodes, and
check what clients see when a node is killed and while the nodes are replaced. Run them to see most
of this at work.
