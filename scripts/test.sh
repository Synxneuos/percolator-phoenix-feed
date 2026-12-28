#!/usr/bin/env bash
# Run the feed with Percolator's mainnet Core and oracle adapter and two mainnet copies of Phoenix's map, on LiteSVM.
# Needs Rust 1.97.1 or later. Nothing is fetched but the crates.
set -euo pipefail
cd "$(dirname "$0")/.."
(cd build && sha256sum -c SHA256SUMS)
(cd svm-tests/fixtures && sha256sum -c SHA256SUMS)
(cd svm-tests && cargo test --release -- --nocapture)
