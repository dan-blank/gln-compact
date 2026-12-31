#!/usr/bin/env bash
# lean.sh ARGS: lean (or leanc) in a sandbox that writes only here
W=$(cd "$(dirname "$0")" && pwd); T=$("${LEAN:-lean}" --print-prefix); p=lean; [ "$1" = leanc ] && { p=leanc; shift; }; a=(); [ $p = lean ] && a=(-j1 -DautoImplicit=false)
LEAN_PATH=$W exec nice -n 19 bwrap --unshare-net --unshare-pid --die-with-parent --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --bind "$W" "$W" --chdir "$W" "$T/bin/$p" "${a[@]}" "$@"
