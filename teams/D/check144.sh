#!/bin/sh
# Fresh Std-only verification of the conditional line 144 theorems.
set -eu
cd "$(dirname "$0")"
if [ -n "${LEAN:-}" ]; then
    kernel=$LEAN
elif [ -x ../../lean-serial ] && [ -x ../../.tools/lean-4.19.0-darwin_aarch64/bin/lean ]; then
    kernel=../../lean-serial
else
    kernel=lean
fi
mkdir -p work
work=$(mktemp -d work/.check144.XXXXXXXX)
clear_check144() {
    rm -f "$work/Safe144.olean" "$work/Counter144.olean" "$work/Stack144.olean"
    rmdir "$work"
}
trap clear_check144 EXIT
export LEAN_PATH="$PWD/$work"
for name in Safe144 Counter144 Stack144; do
    printf 'Checking %s.lean\n' "$name"
    "$kernel" -j1 -o "$work/$name.olean" "$name.lean"
done
printf '%s\n' 'Checking Sweep144.lean'
"$kernel" -j1 Sweep144.lean
