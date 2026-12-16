#!/bin/bash
# Protect the largest theory job of a parallel build from the out-of-memory killer.
# Why: armv86aTheory (needed by milestone 22) grows past 33 GB over hours, and Linux would kill the largest job first.
# Below LOW MB of available memory, pause (SIGSTOP) the youngest other job; above HIGH MB, resume one. No work is lost.
LOW=${LOW:-3500}; HIGH=${HIGH:-9000}; LOG=/root/prebuilt/logs/memguard.log
jobs_() { ps -eo rss=,etimes=,pid=,stat=,args= | grep 'HOL/bin/[h]ol '; }
resume_all() { jobs_ | awk '$4 ~ /^T/{print $3}' | xargs -r kill -CONT; }
trap resume_all EXIT
while pgrep -f '[b]uild_all.sh' >/dev/null; do
  a=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)
  big=$(jobs_ | sort -rn | awk 'NR==1{print $3}')
  [ -n "$big" ] && [[ $(ps -o stat= -p $big) == T* ]] && kill -CONT $big
  if [ "$a" -lt "$LOW" ]; then
    p=$(jobs_ | awk -v b="$big" '$3!=b && $4 !~ /^T/' | sort -k2,2n | awk 'NR==1{print $3}')
    [ -n "$p" ] && kill -STOP $p && echo "$(date -u +%FT%TZ) avail=${a}M pause $p" >> $LOG
  elif [ "$a" -gt "$HIGH" ]; then
    p=$(jobs_ | awk '$4 ~ /^T/{print $3}' | head -1)
    [ -n "$p" ] && kill -CONT $p && echo "$(date -u +%FT%TZ) avail=${a}M resume $p" >> $LOG
  fi
  sleep 5
done
