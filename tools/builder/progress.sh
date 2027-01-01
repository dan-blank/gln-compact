#!/usr/bin/env bash
# progress.sh [OUT]: how far a run of build.py is, from outside, without disturbing it: only reads OUT/now.json (written by the builder every 20 s) and the machine's numbers. Again and again: watch -n 10 progress.sh OUT
# OUT: the folder of the run; without it the one named in the file RUNNING=FILE. Needs bash, awk, grep, df.
# Last line: OK, ENDED, LOOK (something failed), or ALARM (the builder is silent, or nothing was finished for 30 minutes). Exit 0, 0 or 1, 1, 2.
set -u; o=${1:-}; [ -n "$o" ] || o=$(cat "${RUNNING:-/dev/null}" 2> /dev/null); f=$o/now.json
[ -s "$f" ] || { echo "ALARM: no run here: ${o:-no folder named}"; exit 2; }
s=$(cat "$f"); n() { grep -oE "\"$1\": -?[0-9.]+" <<< "$s" | head -1 | grep -oE '[0-9]+' | head -1; }; hm() { printf '%d h %02d min' $(($1/3600)) $(($1%3600/60)); }
now=$(date +%s); at=$(n at); moved=$(n moved); of=$(n of); did=$(n done); left=$(n left_files); eta=$(n eta); cpu=$(n left_cpu); jobs=$(n jobs); end=$(grep -oE '"end": "[^"]*"' <<< "$s" | cut -d'"' -f4)
fails=$(grep -oE '"failing": \[.*\], "heads"' <<< "$s" | grep -oE '"file": "[^"]*"' | cut -d'"' -f4 | sort -u); c=0; [ -z "$fails" ] || c=$(wc -l <<< "$fails")
echo "$(date '+%F %T')  $o"
awk -v d="$did" -v o="$of" 'BEGIN{p=o?d/o:0; n=int(40*p); b=sprintf("%*s",n,""); gsub(/ /,"#",b); r=sprintf("%*s",40-n,""); gsub(/ /,".",r); printf "[%s%s] %.1f%%  %d of %d files\n",b,r,100*p,d,o}'
echo "running for $(hm $((now-$(n since)))), $jobs jobs; left: $left files, about $((cpu/3600)) processor hours, about $(hm "$eta") by the clock (estimate)"
echo "failed: $c"; [ "$c" = 0 ] || head -5 <<< "$fails" | sed 's/^/  /'
echo "memory: $(awk '/^MemAvailable/{printf "%d GB free",$2/1048576}' /proc/meminfo); disk: $(df -h --output=avail "$o" | tail -1 | tr -d ' ') free; last sign of life $((now-at)) s ago, last finished file $((now-moved)) s ago"
if [ -n "$end" ]; then echo "ENDED: $end, $c failed"; [ "$end" = done ] && [ "$c" = 0 ]; exit; fi
if [ $((now-at)) -gt 120 ]; then echo "ALARM: the builder is silent"; exit 2; fi
if [ $((now-moved)) -gt 1800 ]; then echo "ALARM: nothing finished for $(hm $((now-moved)))"; exit 2; fi
if [ "$c" != 0 ]; then echo "LOOK: something failed"; exit 1; fi
echo OK
