#!/bin/sh
# Fresh Std-only verification. Run from any directory.
set -eu
cd "$(dirname "$0")"
if [ -n "${LEAN:-}" ]; then
    kernel=$LEAN
elif [ -x ../../lean-serial ] && [ -x ../../.tools/lean-4.19.0-darwin_aarch64/bin/lean ]; then
    kernel=../../lean-serial
else
    kernel=lean
fi
work=$(mktemp -d .check400.XXXXXXXX)
clear_check400() {
    rm -f "$work/Safe400.olean" "$work/Potential400.olean"
    rmdir "$work"
}
trap clear_check400 EXIT
export LEAN_PATH="$PWD/$work"
printf '%s\n' 'Checking Safe400.lean'
"$kernel" -j1 -o "$work/Safe400.olean" Safe400.lean
printf '%s\n' 'Checking Potential400.lean'
"$kernel" -j1 -o "$work/Potential400.olean" Potential400.lean
if [ -f Audit400.lean ]; then
    printf '%s\n' 'Checking Audit400.lean'
    "$kernel" -j1 Audit400.lean
fi
