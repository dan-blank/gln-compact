#!/usr/bin/env bash
# Compiles `export` if needed and prints its path. Needs `cargo` on PATH.
set -euo pipefail
cd "$(dirname "$0")"
cargo build --release --quiet >&2
echo "$PWD/target/release/export"
