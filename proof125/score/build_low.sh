#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
if [ -n "${LEAN:-}" ]; then
  lean=$LEAN
elif [ -x ../lean-serial ]; then
  lean=../lean-serial
else
  lean=lean
fi
# SumPlan and Tail depend on the writer. Compile them
# against the line 125 writer and keep those products in a separate root.
port=score/port
mkdir -p "$port/gscore"
export LEAN_PATH=.:../proof295:../review/orbit125:$port:../teams/G
for shared in Trace Aging Discount Unique Residues; do
  if [ -f "../teams/G/gscore/$shared.olean" ] && [ ! -e "$port/gscore/$shared.olean" ]; then
    ln -s "../../../../teams/G/gscore/$shared.olean" "$port/gscore/$shared.olean"
  fi
done
if [ "$#" -eq 0 ]; then
  set -- SumPlan Tail Last125 Formula125 LowMass125 LowTail125 Period125 LowCheck125 LowProof125 Both125 Exact125
fi
for mod in "$@"; do
  echo "Building $mod"
  case "$mod" in
    SumPlan|Tail|Residues|Unique)
      "$lean" -s65536 --root=../teams/G -o "$port/gscore/$mod.olean" "../teams/G/gscore/$mod.lean" ;;
    *)
      "$lean" -s65536 -o "score/$mod.olean" "score/$mod.lean" ;;
  esac
done
