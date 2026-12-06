#!/bin/sh
# Stop the largest out7 fdp/fdpw job if free space on the data volume falls below 15 GB (protects the Mac from swap filling the disk).
while pgrep -f 'out7/fdp' >/dev/null; do
  free=$(df -k /System/Volumes/Data | awk 'NR==2{print int($4/1048576)}')
  if [ "$free" -lt 15 ]; then
    big=$(top -l 1 -stats pid,command,mem | awk '$2 ~ /^fdp/ { m=$3; sub(/[+-]$/,"",m); u=substr(m,length(m)); sub(/[KMGB+-]+$/,"",m); if(u=="G")m*=1024; else if(u=="K")m/=1024; print m, $1 }' | sort -n | tail -1 | awk '{print $2}')
    echo "$(date) free=${free}GB killing $big" >> ~/Work/fdp-run/diskguard.log
    kill "$big"; sleep 120
  fi
  sleep 30
done
