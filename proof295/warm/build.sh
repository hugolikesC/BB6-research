#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH=.:../teams/G
if [ -n "${LEAN:-}" ]; then
 :
elif command -v lean >/dev/null 2>&1; then
 LEAN=lean
else
 LEAN=../.tools/lean-4.19.0-darwin_aarch64/bin/lean
fi
if [ "$#" = 0 ]; then set -- Scan295 Reader295; fi
for m in "$@"; do
 "$LEAN" -j1 -s65536 -o "warm/$m.olean" "warm/$m.lean"
done
