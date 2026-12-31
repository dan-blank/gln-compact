#!/usr/bin/env bash
# compiles the four Lean files to the program `resolve`. LEAN: the compiler (default: `lean` on PATH)
cd "$(dirname "$0")"; T=$("${LEAN:-lean}" --print-prefix); mkdir -p tmp
HIDE=${HIDE:-$HOME/.ssh:$HOME/.gnupg:$HOME/.aws:$HOME/.claude}; hide=(); for d in ${HIDE//:/ }; do [ ! -d "$d" ] || hide+=(--tmpfs "$d"); done   # what is compiled must not read these
sbx(){ bwrap --unshare-net --unshare-pid --die-with-parent --ro-bind / / --dev /dev --proc /proc "${hide[@]}" --bind $PWD $PWD --setenv TMPDIR $PWD/tmp --setenv LEAN_PATH $PWD --chdir $PWD nice -n 19 "$@"; }
for f in World Text Resolve Main; do [ $f.olean -nt $f.lean ] && [ -z "$again" ] && continue; again=1; rm -f $f.olean; sbx $T/bin/lean -c $f.c -o $f.olean $f.lean 2>&1 | grep -v "^$" | head -c ${1:-2500} | cut -c1-260; [ -f $f.olean ] || exit 1; done
sbx $T/bin/leanc -O3 -o resolve World.c Text.c Resolve.c Main.c -rdynamic -lleanshared 2>&1 | tail -5; ls -la resolve
