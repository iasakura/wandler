//go:build pgx

// Command plainshop is the application of examples/shop as one would write it with net/http and pgx: the same
// requests and responses, the same table and the same provider, and nothing is proved about it. It is there to
// compare the speed of cmd/shop with (internal/shopload).
//
// Each step is one transaction at the level SERIALIZABLE, and is tried again when PostgreSQL says that it conflicts
// with another. These are the steps of examples/shop, and they read and write the same rows. It leaves out what a
// server needs to run for long: the end of a session in the database, the orders that wait, and a healthy end.
package main

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"log"
	"net/http"
	"regexp"
	"strconv"
	"strings"
	"time"

	"github.com/iasakura/wandler/secret"
	"github.com/jackc/pgx/v5"
	"github.com/jackc/pgx/v5/pgconn"
	"github.com/jackc/pgx/v5/pgxpool"
)

type shop struct {
	db       *pgxpool.Pool
	table    string
	provider string
	key      string
	lifetime int64
	client   *http.Client
}

func main() {
	listen := flag.String("listen", "localhost:8080", "the address to listen on")
	dsn := flag.String("dsn", "", "the PostgreSQL")
	table := flag.String("table", "kv", "the table")
	provider := flag.String("provider", "localhost:8081", "the address of the payment provider")
	key := flag.String("provider-key", "demo", "the secret for the provider")
	connections := flag.Int("connections", 20, "how many connections to the database may be open")
	flag.Parse()
	config, err := pgxpool.ParseConfig(*dsn)
	if err != nil {
		log.Fatal(err)
	}
	config.MaxConns = int32(*connections)
	db, err := pgxpool.NewWithConfig(context.Background(), config)
	if err != nil {
		log.Fatal(err)
	}
	s := &shop{db: db, table: *table, provider: *provider, key: *key, lifetime: 43200, client: &http.Client{
		Timeout:   10 * time.Second,
		Transport: &http.Transport{MaxIdleConns: 1000, MaxIdleConnsPerHost: 1000},
	}}
	mux := http.NewServeMux()
	mux.HandleFunc("POST /login/{user}", s.login)
	mux.HandleFunc("PUT /orders/{key}", s.order)
	mux.HandleFunc("GET /orders/{key}", s.read)
	mux.HandleFunc("GET /orders", s.list)
	log.Fatal(http.ListenAndServe(*listen, mux))
}

var errForbidden = errors.New("no valid session")

// transact does f in one transaction. It tries again, as the shop does, if the transaction conflicts with another.
func (s *shop) transact(ctx context.Context, access pgx.TxAccessMode, f func(pgx.Tx) error) error {
	var err error
	for range 4 {
		err = pgx.BeginTxFunc(ctx, s.db, pgx.TxOptions{IsoLevel: pgx.Serializable, AccessMode: access}, f)
		var state *pgconn.PgError
		if !errors.As(err, &state) || !strings.HasPrefix(state.Code, "40") {
			return err
		}
	}
	return err
}

// get returns the value of a key, or "" and false.
func (s *shop) get(ctx context.Context, tx pgx.Tx, tab, key string) (string, bool, error) {
	var value []byte
	err := tx.QueryRow(ctx, "SELECT v FROM "+s.table+" WHERE tab = $1 AND k = $2", []byte(tab), []byte(key)).Scan(&value)
	if errors.Is(err, pgx.ErrNoRows) {
		return "", false, nil
	}
	return string(value), err == nil, err
}

// tenant returns the tenant of the user who has the session token.
func (s *shop) tenant(ctx context.Context, tx pgx.Tx, token string) (string, error) {
	session, _, err := s.get(ctx, tx, "sessions", secret.Digest(token))
	if err != nil {
		return "", err
	}
	digits, user, isOpen := strings.Cut(session, " ")
	ends, _ := strconv.ParseInt(digits, 10, 64)
	if !isOpen || ends <= time.Now().Unix() {
		return "", errForbidden
	}
	tenant, found, err := s.get(ctx, tx, "tenants", user)
	if err == nil && !found {
		err = errForbidden
	}
	return tenant, err
}

func answer(w http.ResponseWriter, status int, body string) {
	w.Header().Set("Shop-Time", strconv.FormatInt(time.Now().Unix(), 10))
	w.WriteHeader(status)
	io.WriteString(w, body)
}

func fail(w http.ResponseWriter, err error) {
	if errors.Is(err, errForbidden) {
		answer(w, 403, "Forbidden\n")
		return
	}
	log.Print(err)
	answer(w, 503, "Service Unavailable\n")
}

var (
	keys    = regexp.MustCompile(`^[A-Za-z0-9_-]{1,64}$`)
	amounts = regexp.MustCompile(`^[0-9]{1,18}$`)
)

func tokenOf(r *http.Request) string {
	cookie, err := r.Cookie("token")
	if err != nil {
		return ""
	}
	return cookie.Value
}

func (s *shop) login(w http.ResponseWriter, r *http.Request) {
	password, err := io.ReadAll(http.MaxBytesReader(w, r.Body, 1<<20))
	if err != nil {
		answer(w, 400, "Bad Request\n")
		return
	}
	user := r.PathValue("user")
	var stored []byte
	err = s.db.QueryRow(r.Context(), "SELECT v FROM "+s.table+" WHERE tab = $1 AND k = $2", []byte("passwords"),
		[]byte(user)).Scan(&stored)
	if err != nil && !errors.Is(err, pgx.ErrNoRows) {
		fail(w, err)
		return
	}
	if !secret.Fits(string(stored), string(password)) {
		fail(w, errForbidden)
		return
	}
	token := rand.Text()
	session := fmt.Sprintf("%d %s", time.Now().Unix()+s.lifetime, user)
	_, err = s.db.Exec(r.Context(), "INSERT INTO "+s.table+" (tab, k, v) VALUES ($1, $2, $3)", []byte("sessions"),
		[]byte(secret.Digest(token)), []byte(session))
	if err != nil {
		fail(w, err)
		return
	}
	http.SetCookie(w, &http.Cookie{Name: "token", Value: token, Path: "/", HttpOnly: true, SameSite: http.SameSiteStrictMode})
	answer(w, 200, "Logged in\n")
}

func (s *shop) read(w http.ResponseWriter, r *http.Request) {
	token, key := tokenOf(r), r.PathValue("key")
	if token == "" || !keys.MatchString(key) {
		answer(w, 400, "Bad Request\n")
		return
	}
	var amount, state string
	var found bool
	err := s.transact(r.Context(), pgx.ReadOnly, func(tx pgx.Tx) error {
		tenant, err := s.tenant(r.Context(), tx, token)
		if err != nil {
			return err
		}
		if amount, found, err = s.get(r.Context(), tx, "amounts/"+tenant, key); err != nil {
			return err
		}
		state, _, err = s.get(r.Context(), tx, "states/"+tenant, key)
		return err
	})
	switch {
	case err != nil:
		fail(w, err)
	case !found:
		answer(w, 404, "Not Found\n")
	default:
		answer(w, 200, state+" "+amount+"\n")
	}
}

// page returns the rows of a page.
func (s *shop) page(ctx context.Context, tx pgx.Tx, tab, after string, limit int) ([][2]string, error) {
	rows, err := tx.Query(ctx, "SELECT k, v FROM "+s.table+" WHERE tab = $1 AND k > $2 ORDER BY k LIMIT $3",
		[]byte(tab), []byte(after), limit)
	if err != nil {
		return nil, err
	}
	return pgx.CollectRows(rows, func(row pgx.CollectableRow) ([2]string, error) {
		var key, value []byte
		err := row.Scan(&key, &value)
		return [2]string{string(key), string(value)}, err
	})
}

func (s *shop) list(w http.ResponseWriter, r *http.Request) {
	token, after, limit := tokenOf(r), r.URL.Query().Get("after"), 100
	if digits := r.URL.Query().Get("limit"); digits != "" {
		var err error
		if limit, err = strconv.Atoi(digits); err != nil || limit < 1 || limit > 1000 {
			answer(w, 400, "Bad Request\n")
			return
		}
	}
	var amounts, states [][2]string
	err := s.transact(r.Context(), pgx.ReadOnly, func(tx pgx.Tx) error {
		tenant, err := s.tenant(r.Context(), tx, token)
		if err != nil {
			return err
		}
		if amounts, err = s.page(r.Context(), tx, "amounts/"+tenant, after, limit); err != nil {
			return err
		}
		states, err = s.page(r.Context(), tx, "states/"+tenant, after, limit)
		return err
	})
	if err != nil {
		fail(w, err)
		return
	}
	var body bytes.Buffer
	for i, row := range amounts {
		fmt.Fprintf(&body, "/orders/%s %s %s\n", row[0], states[i][1], row[1])
	}
	answer(w, 200, body.String())
}

func (s *shop) order(w http.ResponseWriter, r *http.Request) {
	token, key := tokenOf(r), r.PathValue("key")
	body, err := io.ReadAll(http.MaxBytesReader(w, r.Body, 1<<20))
	amount := string(body)
	if err != nil || token == "" || !keys.MatchString(key) || !amounts.MatchString(amount) {
		answer(w, 400, "Bad Request\n")
		return
	}
	tenant, placed, state, err := s.place(r.Context(), token, key, amount)
	if err != nil {
		fail(w, err)
		return
	}
	if placed != amount {
		answer(w, 409, "Conflict\n")
		return
	}
	if state == "placed" {
		if outcome := s.charge(r.Context(), tenant, key, amount); outcome != "" {
			if state, err = s.settle(r.Context(), tenant, key, outcome); err != nil {
				fail(w, err)
				return
			}
		}
	}
	switch state {
	case "paid":
		answer(w, 200, "paid\n")
	case "declined":
		answer(w, 402, "declined\n")
	default:
		answer(w, 202, "pending\n")
	}
}

// place places the order unless it is there. It returns its tenant, amount and state.
func (s *shop) place(ctx context.Context, token, key, amount string) (tenant, placed, state string, err error) {
	err = s.transact(ctx, pgx.ReadWrite, func(tx pgx.Tx) error {
		var err error
		if tenant, err = s.tenant(ctx, tx, token); err != nil {
			return err
		}
		var found bool
		if placed, found, err = s.get(ctx, tx, "amounts/"+tenant, key); err != nil {
			return err
		}
		if found {
			state, _, err = s.get(ctx, tx, "states/"+tenant, key)
			return err
		}
		placed, state = amount, "placed"
		_, err = tx.Exec(ctx, "INSERT INTO "+s.table+" (tab, k, v) VALUES ($1, $2, $3), ($4, $5, $6), ($7, $8, $9)",
			[]byte("unsettled"), []byte(key+" "+tenant), []byte{},
			[]byte("amounts/"+tenant), []byte(key), []byte(amount),
			[]byte("states/"+tenant), []byte(key), []byte("placed"))
		return err
	})
	return
}

// charge returns what the provider says of the order, or "" if it gives no answer.
func (s *shop) charge(ctx context.Context, tenant, key, amount string) string {
	question, err := http.NewRequestWithContext(ctx, "PUT", "http://"+s.provider+"/charges/"+tenant+"/"+key,
		strings.NewReader(`{"amount":"`+amount+`"}`))
	if err != nil {
		return ""
	}
	question.Header.Set("Authorization", "Bearer "+s.key)
	question.Header.Set("Content-Type", "application/json")
	response, err := s.client.Do(question)
	if err != nil {
		return ""
	}
	defer response.Body.Close()
	body, err := io.ReadAll(io.LimitReader(response.Body, 1<<20))
	var charge struct{ State string }
	if err != nil || response.StatusCode != 200 && response.StatusCode != 201 || json.Unmarshal(body, &charge) != nil {
		return ""
	}
	return charge.State
}

// settle notes the outcome of the order unless it has one, and returns the one that it has.
func (s *shop) settle(ctx context.Context, tenant, key, outcome string) (state string, err error) {
	err = s.transact(ctx, pgx.ReadWrite, func(tx pgx.Tx) error {
		var err error
		if state, _, err = s.get(ctx, tx, "states/"+tenant, key); err != nil || state != "placed" {
			return err
		}
		state = outcome
		if _, err = tx.Exec(ctx, "UPDATE "+s.table+" SET v = $3 WHERE tab = $1 AND k = $2", []byte("states/"+tenant),
			[]byte(key), []byte(outcome)); err != nil {
			return err
		}
		_, err = tx.Exec(ctx, "DELETE FROM "+s.table+" WHERE tab = $1 AND k = $2", []byte("unsettled"),
			[]byte(key+" "+tenant))
		return err
	})
	return
}
