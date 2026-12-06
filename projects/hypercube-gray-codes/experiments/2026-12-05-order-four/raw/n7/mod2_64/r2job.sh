#!/bin/sh
# Runner 2: one job. Claims a job by writing a non-empty placeholder into job_X.txt so that
# runner 1 (run4.sh, which skips jobs whose output is non-empty) will not start it.
f=$1; o=$(dirname "$f")/job_${f##*/in_}
[ -s "$o" ] && exit 0          # done or claimed
[ -e "$o.tmp" ] && exit 0      # runner 1 is running it
echo "CLAIMED_BY_RUNNER2" > "$o"
sleep 2
if [ -e "$o.tmp" ]; then echo "skip $f: runner 1 started it at the same moment"; exit 0; fi
start=$(date +%s)
if output/count4 < "$f" > "$o.r2tmp"; then
    mv "$o.r2tmp" "$o"
    echo "$(cat "$o")  [$(( $(date +%s) - start )) s]  (runner 2, ${f##*/})"
else
    rc=$?; rm -f "$o"; echo "FAILED $f exit $rc after $(( $(date +%s) - start )) s" 
fi
