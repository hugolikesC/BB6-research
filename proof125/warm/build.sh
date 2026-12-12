#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH=.:../proof295:../review/orbit125:../teams/G
if [ -n "${LEAN:-}" ]; then
  lean=$LEAN
elif [ -x ../lean-serial ]; then
  lean=../lean-serial
else
  lean=lean
fi
if [ "$#" -eq 0 ]; then
  set -- Scan295 Wire295 ScanBlock00 ScanBlock01 ScanBlock02 ScanBlock03 ScanBlock04 Records295 Reader295
fi
for mod in "$@"; do
  echo "Building warm/$mod"
  "$lean" -s65536 -o "warm/$mod.olean" "warm/$mod.lean"
done
