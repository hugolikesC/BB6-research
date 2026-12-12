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
# Time imports a writer-dependent score file. Recompile it separately.
if [ "$#" -eq 1 ] && [ "$1" = "--clock" ]; then
  set -- Time Clock125
fi
if [ "$#" -eq 1 ] && [ "$1" = "--profile" ]; then
  set -- Scale Telescope Front125 ClockComparison TimeHead125 TimeTop125 TimeBase125 TimeData125
fi
if [ "$#" -eq 0 ]; then
  set -- SumPlan Tail Last125 Formula125 LowMass125 LowTail125 Period125 LowCheck125 LowProof125 Both125 Exact125
fi
for mod in "$@"; do
  echo "Building $mod"
  case "$mod" in
    Time|Scale|Telescope)
      mkdir -p "$port/gtime"
      if [ "$mod" = Time ]; then
        needed="Prices Rates Branches Bill Turns Exit Charges"
      else
        needed="Estimates FeeBounds Balance"
      fi
      for shared in $needed; do
        path="../teams/G/scratch/timed/gtime/$shared.olean"
        if [ ! -f "$path" ]; then path="../teams/G/gtime/$shared.olean"; fi
        if [ ! -f "$path" ]; then
          echo "Missing gtime.$shared. Run teams/G/check_lean.py --timed-only estimate." >&2
          exit 1
        fi
        ln -sfn "../../../$path" "$port/gtime/$shared.olean"
      done
      "$lean" -s65536 --root=../teams/G -o "$port/gtime/$mod.olean" "../teams/G/gtime/$mod.lean" ;;
    ClockComparison)
      "$lean" -s65536 --root=../proof295 -o "score/$mod.olean" "../proof295/score/$mod.lean" ;;
    SumPlan|Tail|Residues|Unique)
      "$lean" -s65536 --root=../teams/G -o "$port/gscore/$mod.olean" "../teams/G/gscore/$mod.lean" ;;
    *)
      "$lean" -s65536 -o "score/$mod.olean" "score/$mod.lean" ;;
  esac
done
