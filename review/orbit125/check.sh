#!/bin/sh
# Run from any location after building reader/{Queue295,Valid295,
# Ghost295,Control295} and writer/Interface. Uses the project's Lean 4.19.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.:../../proof125:../../proof295:../../teams/G
leanpath=${LEAN:-../../lean-serial}
if [ "$#" -eq 0 ]; then
  set -- Geo295 Log295 Fib295 Binom295 Pow295 Fast295 Start295 Gap295 Bounds295 Threshold295 Guard295 Compare295
fi
for name in "$@"; do
  printf 'Checking %s\n' "$name"
  "$leanpath" -j1 -s65536 -o "$name.olean" "$name.lean"
done
