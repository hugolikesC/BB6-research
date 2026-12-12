#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
leanbin="${LEAN:-../../lean-serial}"
if [ ! -x "$leanbin" ]; then leanbin="../../.tools/lean-4.19.0-darwin_aarch64/bin/lean"; fi
if [ ! -x "$leanbin" ]; then leanbin=lean; fi
"$leanbin" -o "$1.olean" "$1.lean"
