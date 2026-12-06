#!/bin/sh
# samples every 10 s: utc time, count5 pid, job, rss MB, cpu%, pressure level (1 normal 2 warn 4 critical), free %, swap used
while pgrep -f 'sh run5.sh 7 /Users/gergelyvarhelyi-toth/Work/run5p' >/dev/null; do
  p=$(pgrep -x count5 | head -1)
  if [ -n "$p" ]; then
    set -- $(ps -o rss=,pcpu=,command= -p "$p")
    rss=$(( $1 / 1024 )); cpu=$2; job=$7
  else p=-; rss=0; cpu=0; job=-; fi
  lvl=$(sysctl -n kern.memorystatus_vm_pressure_level)
  free=$(memory_pressure | tail -1 | awk '{print $NF}')
  swap=$(sysctl -n vm.swapusage | awk '{print $6}')
  echo "$(date -u +%FT%TZ) pid=$p job=$job rssMB=$rss cpu=$cpu level=$lvl free=$free swapused=$swap"
  sleep 10
done
