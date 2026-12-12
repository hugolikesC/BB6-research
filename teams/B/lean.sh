#!/bin/sh
# Build upstream proof sources in a private directory. Run from any directory.
set -eu
cd "$(dirname "$0")"
ROOT=$(cd ../.. && pwd)
if [ -z "${LEAN:-}" ]; then
  if [ -x "$ROOT/lean-serial" ]; then
    LEAN="$ROOT/lean-serial"
  elif [ -x "$ROOT/.tools/lean-4.19.0-darwin_aarch64/bin/lean" ]; then
    LEAN="$ROOT/.tools/lean-4.19.0-darwin_aarch64/bin/lean"
  else
    LEAN=lean
  fi
fi
tmp="$PWD/.tools/lean"
mkdir -p "$tmp"
export LEAN_PATH="$tmp"
"$LEAN" --version
for name in Machine Sweeps Pair Line446 Line468; do
  input="$ROOT/deciders/ternary/$name.lean"
  if ! cmp -s "$input" "$tmp/$name.lean"; then
    cp "$input" "$tmp/$name.lean"
    rebuild=1
  fi
  if [ "${rebuild:-0}" = 1 ] || [ ! -f "$tmp/$name.olean" ]; then
    (cd "$tmp" && "$LEAN" -j 1 -o "$name.olean" "$name.lean")
    rebuild=1
  fi
done
if [ "$#" -eq 0 ]; then set -- Orbit.lean Depth.lean Digits.lean Blocks.lean; fi
for file in "$@"; do
  "$LEAN" -j 1 -o "$tmp/${file%.lean}.olean" "$file"
done
