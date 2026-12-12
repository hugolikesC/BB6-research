#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
if [ -n "${LEAN:-}" ]; then
 :
elif command -v lean >/dev/null 2>&1; then
 LEAN=lean
else
 LEAN=../.tools/lean-4.19.0-darwin_aarch64/bin/lean
fi
"$LEAN" -j1 -o "$1.olean" "$1.lean"
