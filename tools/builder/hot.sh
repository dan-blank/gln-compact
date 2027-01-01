#!/usr/bin/env bash
# hot.sh OUT [PERCENT=90]: the files of OUT with a command at PERCENT or more of its limit (or of a smaller limit set inside it), from OUT/ilean/*.beats (BEATS=1): paths, one a line, the form of HOT for official.sh.
# LONG=1: a line per command instead: share, path, line, kind, name, heartbeats, limit, smallest limit inside, ms. The patched Lean counts 0 to 2.8% fewer heartbeats than the official one. The limit for instance searches is not looked at. No .beats at all: exit 1.
set -euo pipefail; P=${2:-90}; [ -n "$(find "$1/ilean/" -maxdepth 1 -name '*.beats' -print -quit)" ] || { echo "hot.sh: no .beats in $1/ilean" >&2; exit 1; }
[ ! -s "$1/beats.none" ] || echo "hot.sh: $(wc -l < "$1/beats.none") files have no whole record and are not looked at: $1/beats.none" >&2
find "$1/ilean/" -maxdepth 1 -name '*.beats' -print0 | xargs -0 awk -F'\t' -v p="$P" -v long="${LONG:-}" '
{ l = $5 + 0; if ($6 != "-" && ($6 + 0 < l || !l)) l = $6 + 0; if (!l || $4 < l * 10 * p) next; f = FILENAME; sub(/.*\//, "", f); sub(/\.beats$/, "", f); gsub(/\./, "/", f)
  if (long) printf "%d%%\t%s.lean\t%s\n", $4 / l / 10, f, $0; else print f ".lean" }' | sort -u
