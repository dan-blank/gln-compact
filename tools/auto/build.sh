#!/usr/bin/env bash
# Compiles `auto` if needed and prints its path. Needs `cargo` on PATH, and `lean` there or in LEAN.
set -euo pipefail
cd "$(dirname "$0")"
rows/build.sh >&2
cargo build --release --quiet >&2
echo "$PWD/target/release/auto"
