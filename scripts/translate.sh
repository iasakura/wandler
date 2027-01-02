#!/usr/bin/env bash
# Translate the Go packages to Lean: Wandler/Code (goose) and Wandler/GeneratedProof (proofgen).
# Run it after changing any .go file, then `lake build`.
#
# goose comes from the Perennial that lake-manifest.json pins, so run `lake build` (or
# `lake update --keep-toolchain`) once before, to fetch it. GOOSE_BIN names a directory with
# goose and proofgen already built.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ -z "${GOOSE_BIN:-}" ]; then
  GOOSE_BIN="$PWD/bin"
  (cd .lake/packages/perennial && GOWORK=off go build -o "$GOOSE_BIN/" ./goose/cmd/goose ./goose/cmd/proofgen)
fi

for tool in goose:Code proofgen:GeneratedProof; do
  "$GOOSE_BIN/${tool%%:*}" -lean-root github.com/iasakura/wandler=Wandler \
    -out "Wandler/${tool##*:}" -configdir Wandler/Code . ./tcp ./clock ./hpack ./h2 ./browser ./html ./input ./json ./kv \
    ./kv/retry ./kv/rows ./kv/serve ./snapkv ./settings ./secret ./static ./account ./observe ./examples/counts ./examples/docs ./examples/docsdb ./examples/docssnap ./examples/board ./examples/booking ./examples/booktable ./examples/ledger \
    ./examples/shop ./examples/relay ./examples/starter ./examples/stock ./examples/tickets ./cmd/counts ./cmd/docs ./cmd/docsdb ./cmd/docssnap \
    ./cmd/board ./cmd/booking ./cmd/booktable ./cmd/docstls ./cmd/expiry ./cmd/first ./cmd/gate ./cmd/guard ./cmd/herald ./cmd/ledger ./cmd/news \
    ./cmd/shop ./cmd/shopv1 ./cmd/relay ./cmd/starter ./cmd/stock ./cmd/tickets ./cmd/upload
done
