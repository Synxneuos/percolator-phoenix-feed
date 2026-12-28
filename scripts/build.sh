#!/usr/bin/env bash
# Check the proofs, compile the feed from Lean with lean-svm, and compare the result with the committed hash.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Rules, program and proofs ==="
lake build PhoenixFeed

echo "=== 2. The lean-svm compiler (long, the first time) ==="
lake build lean-svm:lean-svm

echo "=== 3. Compile and certify ==="
SVM=.lake/packages/lean-svm
mkdir -p build
LEAN_PATH="$SVM/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$SVM/.lake/build/bin/lean-svm" build PhoenixFeed.Program PhoenixFeed.entrypoint \
  -o build/phoenix_feed.so --certify

echo "=== 4. The committed hash ==="
(cd build && sha256sum -c SHA256SUMS)
