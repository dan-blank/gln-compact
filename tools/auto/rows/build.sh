#!/usr/bin/env bash
# The checker `check` from its proof: build.sh. LEAN: the compiler (default: `lean` on PATH).
set -euo pipefail; cd "$(dirname "$0")"
[ check -nt Rows.lean ] && [ check -nt Check.lean ] && exit 0
./lean.sh -o Rows.olean -c Rows.c Rows.lean; ./lean.sh -c Check.c Check.lean; ./lean.sh leanc -O3 -o check Rows.c Check.c
