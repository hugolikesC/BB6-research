#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH=.:../review/orbit295:../teams/G/scratch/timed:../teams/G
if [ -n "${LEAN:-}" ]; then
  lean=$LEAN
elif [ -x ../lean-serial ]; then
  lean=../lean-serial
else
  lean=lean
fi
if [ "$#" -eq 0 ]; then
  set -- Ledger295 Score295 Growth295 Envelope295 Magnitude295 Ratios295 Value295
elif [ "$1" = "--all" ]; then
  set -- Ledger295 Score295 Growth295 Envelope295 Magnitude295 Ratios295 Value295 \
    Lower295 Prefix295 Enclose295 Numeric295 Decimal295 DecimalCert295 Final295 Result295 Exact295
fi
for module in "$@"; do
  echo "Checking score/$module"
  "$lean" -s65536 -o "score/$module.olean" "score/$module.lean"
done
