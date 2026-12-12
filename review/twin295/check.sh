#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN:-../../.tools/lean-4.19.0-darwin_aarch64/bin/lean}
export LEAN_PATH=.:../../proof295
"$lean" -j1 Twin.lean
