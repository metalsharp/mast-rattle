#!/bin/sh
# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0
#
# check.sh GROUP COUNT SEED [MORE...]: compares the model with the processor this runs on. MORE goes to
# `arm64-check`: --kinds lists what was tested, --words each first word that agreed, and --unknown what the
# processor has and the model lacks.
# A COUNT over 200000 is split among the processor's cores.
#
# With SPEC=1, Arm's specification takes the processor's place: see sail.sh. Then a COUNT over 2000 is split.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
build=$here/lean/.lake/build
group=${1:-all} count=${2:-100000} seed=${3:-1}
[ $# -lt 3 ] && shift $# || shift 3
(cd "$here/lean" && lake build arm64-check > "$build/log" 2>&1) || { grep -A9 error "$build/log" >&2; exit 2; }
run=${RUN:-$build/run}
[ -n "${RUN:-}" ] || clang -O1 -Wall -mmacosx-version-min=27.0 "$here/hardware/run.c" "$here/hardware/enter.s" -o "$run"
does=cat share=200000
if [ -n "${SPEC:-}" ]; then
  "$here/sail.sh"
  does=$build/sail/execute share=2000
fi
jobs=$(( count / share + 1 )) cores=$(( $(sysctl -n hw.logicalcpu) - 2 ))
[ "$jobs" -le "$cores" ] || jobs=$cores
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
i=0
while [ "$i" -lt "$jobs" ]; do
  { "$run" "$group" $(( count / jobs )) $(( seed * 1000 + i )) ${COMPAT:+compat} | "$does" 2> "$out/$i.log" |
      "$build/bin/arm64-check" "$@" > "$out/$i.txt" 2>&1 && echo 0 > "$out/$i.status"; } &
  i=$(( i + 1 ))
done
wait
grep -h -v 'agree, in' "$out"/*.txt | head -"${LINES_SHOWN:-60}" || true
grep -h 'agree, in' "$out"/*.txt
sort "$out"/*.log | uniq | head -"${LINES_SHOWN:-60}"
# Every test has to have come through.
done=$(grep -h 'agree, in' "$out"/*.txt | tr -cd '0-9\n ' | awk '{ n += $1 + $3 + $4 + $5 } END { print n + 0 }')
[ "$done" -eq $(( count / jobs * jobs )) ] || { echo "only $done tests came through" >&2; exit 1; }
[ "$(ls "$out" | grep -c 'status$')" -eq "$jobs" ]
