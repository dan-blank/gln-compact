#!/usr/bin/env bash
# apply.sh LEAN4 OUT: makes OUT/src, the C++ of Lean v4.34.1 with the changes of set.txt, one commit each. LEAN4: a clone of
# https://github.com/leanprover/lean4 (a partial clone, --filter=blob:none, does; git then fetches what it needs). OUT: new.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); L=$(realpath "$1"); [ ! -e "$2" ] || { echo "$2 is there already" >&2; exit 1; }
mkdir -p "$2/pr"; O=$(realpath "$2"); cd "$O"; git init -q; git -C "$L" archive v4.34.1 CMakeLists.txt src | tar x
g() { git -c user.name=x -c user.email=x@x -c commit.gpgsign=false -c core.autocrlf=false "$@"; }
printf 'pr/\n' > .git/info/exclude; git add -A -f CMakeLists.txt src; g commit -qm v4.34.1
# the objects of LEAN4 are needed for the three-way merge
echo "$(git -C "$L" rev-parse --path-format=absolute --git-common-dir)/objects" > .git/objects/info/alternates
while read -r n h; do
  git -C "$L" show --format= "$h" -- src/{kernel,library,runtime,util,include,initialize} > pr/$n.diff
  if g apply -3 --index pr/$n.diff 2> pr/$n.log; then g commit -qm "#$n"
  elif [ "$n" = 17534 ] && python3 -I "$here/fix.py" "$n"; then g add -u; g commit -qm "#$n (conflict settled by fix.py)"
  else echo "#$n does not apply, see $O/pr/$n.log" >&2; exit 1; fi
done < "$here/set.txt"
python3 -I "$here/fix.py" end; g add -u; g commit -qm "own changes (fix.py)"
echo "done: $O/src"
