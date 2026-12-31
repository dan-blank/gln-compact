#!/usr/bin/env bash
# Compiles `checks` and its programs `opens`, `stay`, `words` if needed and prints the path of `checks`. Needs `cargo` on PATH.
set -euo pipefail
cd "$(dirname "$0")"
cargo build --release --quiet >&2
echo "$PWD/target/release/checks"
