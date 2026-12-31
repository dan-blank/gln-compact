#!/usr/bin/env bash
# facts.sh LIBDIR ARGS..: export/sight/Facts.lean in the sandbox without network. LEAN: the compiler; PROJECTS: Lake projects with compiled files, separated by `:`
here=$(cd "$(dirname "$0")" && pwd); T=$("${LEAN:-lean}" --print-prefix); P=$1; shift
for M in ${PROJECTS//:/ }; do for d in "$M"/.lake/build/lib/lean "$M"/.lake/packages/*/.lake/build/lib/lean; do P=$P:$d; done; done
HIDE=${HIDE:-$HOME/.ssh:$HOME/.gnupg:$HOME/.aws:$HOME/.claude}; hide=(); for d in ${HIDE//:/ }; do [ ! -d "$d" ] || hide+=(--tmpfs "$d"); done   # what is compiled must not read these
exec bwrap --unshare-net --unshare-pid --die-with-parent --ro-bind / / --dev /dev --proc /proc "${hide[@]}" --setenv LEAN_PATH "$P" --setenv LEAN_SYSROOT $T nice -n 19 $T/bin/lean --run "$here"/sight/Facts.lean "$@"
