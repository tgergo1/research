#!/bin/sh
# every 20 s: utc time, count5 job, physical footprint and its peak (vmmap)
while pgrep -f 'sh run5.sh 7 /Users/gergelyvarhelyi-toth/Work/run5p' >/dev/null; do
  p=$(pgrep -x count5 | head -1)
  if [ -n "$p" ]; then
    job=$(ps -o command= -p "$p" | awk '{print $NF}')
    fp=$(vmmap -summary "$p" 2>/dev/null | awk -F: '/Physical footprint:/{gsub(/ /,"",$2);a=$2} /Physical footprint \(peak\):/{gsub(/ /,"",$2);b=$2} END{print a, b}')
    echo "$(date -u +%FT%TZ) pid=$p job=$job footprint/peak=$fp"
  fi
  sleep 20
done
