-- Fills a new table for shopload. HASH is what cmd/password makes of the password "password":
--
--	psql -v table=kv -v hash="$(printf password | go run ./cmd/password)" -f internal/shopload/fill.sql
--
-- There are 100 users u0 to u99 of 10 tenants, each with a session, and each tenant has 1000 orders.
\set ON_ERROR_STOP on
CREATE TABLE :table (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k));
INSERT INTO :table SELECT 'passwords', ('u' || i)::bytea, :'hash'::bytea FROM generate_series(0, 99) AS i;
INSERT INTO :table SELECT 'tenants', ('u' || i)::bytea, ('t' || i % 10)::bytea FROM generate_series(0, 99) AS i;
INSERT INTO :table SELECT 'sessions', encode(sha256(('token' || i)::bytea), 'hex')::bytea,
	('9999999999 u' || i)::bytea FROM generate_series(0, 99) AS i;
INSERT INTO :table SELECT ('amounts/t' || t)::bytea, ('o' || i)::bytea, '12300'::bytea
	FROM generate_series(0, 9) AS t, generate_series(0, 999) AS i;
INSERT INTO :table SELECT ('states/t' || t)::bytea, ('o' || i)::bytea, 'paid'::bytea
	FROM generate_series(0, 9) AS t, generate_series(0, 999) AS i;
VACUUM ANALYZE :table;
