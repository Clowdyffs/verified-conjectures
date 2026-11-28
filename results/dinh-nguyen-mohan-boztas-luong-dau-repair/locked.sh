#!/usr/bin/env bash
set -euo pipefail
# Acquire all three locks together. Release and retry if a sibling has a lock.
exec 7>>/tmp/proofs-heavy-job.lock
exec 8>>/tmp/proofs-conjectures-heavy.lock
exec 9>>/tmp/proofs-heavy.lock
until flock -n 7 && flock -n 8 && flock -n 9; do
  flock -u 9
  flock -u 8
  flock -u 7
  sleep 1
done
free -g >&2
ps -eo pid,rss,comm --sort=-rss | head -8 >&2 || true
export LEAN_NUM_THREADS=1
exec "$@"
