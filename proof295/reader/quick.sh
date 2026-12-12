#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH=.
if [ -n "${LEAN:-}" ]; then
  lean=$LEAN
elif [ -x ../lean-serial ]; then
  lean=../lean-serial
else
  lean=lean
fi
if [ "$#" -eq 0 ]; then
  set -- Queue295 Control295 Valid295 Ghost295 Pending295 Cross295 Read295 Tax295 Examples295
fi
for module in "$@"; do
  "$lean" -o "reader/$module.olean" "reader/$module.lean"
done
