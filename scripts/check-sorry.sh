#!/bin/sh
# Usage: scripts/check-sorry.sh <lake build log>
# Fails if the build log has a `declaration uses sorry` warning in a file not listed in scripts/sorry-allowed.txt,
# or more of them in a file than listed there. (Lake replays warnings of cached modules, so a cached build is fine.)
set -eu
cd "$(dirname "$0")/.."
log=$1
found=$(grep -E "^warning: .*: declaration uses .sorry." "$log" | sed -E 's/^warning: (\.\/\.\/)?([^:]+):.*/\2/' | sort | uniq -c | awk '{print $2, $1}')
allowed=$(grep -vE '^[[:space:]]*(#|$)' scripts/sorry-allowed.txt | awk '{print $1, $2}' | sort)
status=0
if [ -n "$found" ]; then
  echo "$found" | while read -r file n; do
    max=$(echo "$allowed" | awk -v f="$file" '$1 == f {print $2}')
    if [ -z "$max" ] || [ "$n" -gt "$max" ]; then echo "sorry: NOT ALLOWED  $file ($n, allowed ${max:-0})"; exit 1
    else echo "sorry: allowed      $file ($n of $max)"; fi
  done || status=1
fi
[ "$status" -eq 0 ] && echo "sorry: OK (none beyond scripts/sorry-allowed.txt)" || exit 1
