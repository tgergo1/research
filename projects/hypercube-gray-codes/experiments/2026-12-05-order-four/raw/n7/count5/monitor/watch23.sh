#!/bin/sh
end=$(( $(date +%s) + 1800 ))
while :; do
  grep -q job_023 ~/Work/run5/times.log && { echo DONE; break; }
  [ $(date +%s) -ge $end ] && { echo TIMEOUT30; break; }
  lvl=$(sysctl -n kern.memorystatus_vm_pressure_level)
  sw=$(sysctl -n vm.swapusage | awk '{print $6}' | tr -d M)
  [ "$lvl" -ge 4 ] && { echo CRITICAL level=$lvl; break; }
  [ ${sw%.*} -gt 10240 ] && { echo SWAP $sw; break; }
  pgrep -f 'sh run5.sh 7' >/dev/null || { echo RUNSTOPPED; break; }
  sleep 5
done
date -u; cat ~/Work/run5/times.log; tail -2 ~/Work/run5/monitor/mem.log; tail -2 ~/Work/run5/monitor/peak.log
