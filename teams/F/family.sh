#!/bin/sh
set -eu
cd "$(dirname "$0")"
leanbin="${LEAN:-../../lean-serial}"
if [ ! -x "$leanbin" ]; then leanbin="../../.tools/lean-4.19.0-darwin_aarch64/bin/lean"; fi
if [ ! -x "$leanbin" ]; then leanbin=lean; fi
mkdir -p .family
export LEAN_PATH=.family
for f in ChampionCore ChampionCounters ChampionMacros ChampionStages Champion; do
 if [ ! -f ".family/$f.olean" ] || [ "../../champion/$f.lean" -nt ".family/$f.olean" ] || [ "${1:-}" = --fresh ]; then
    cp "../../champion/$f.lean" ".family/$f.lean"
    "$leanbin" -o ".family/$f.olean" ".family/$f.lean"
 fi
done
"$leanbin" -o .family/Family.olean Family.lean
