#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH=.:../proof295:../review/orbit125:../teams/G
if [ -n "${LEAN:-}" ]; then
  lean=$LEAN
elif [ -x ../lean-serial ]; then
  lean=../lean-serial
else
  lean=lean
fi
# Lean resolves a whole package from the first root containing its name.
# Reuse only the queue-only modules, which have no writer or geometry
# imports. The prefix and arithmetic proofs must use local parameters.
for shared in Ledger295 Score295 Growth295 Envelope295 Magnitude295 Ratios295 Value295; do
  if [ -f "../proof295/score/$shared.olean" ] && [ ! -e "score/$shared.olean" ]; then
    ln -s "../../proof295/score/$shared.olean" "score/$shared.olean"
  fi
done
if [ "$#" -eq 0 ]; then
  set -- Data125 FlowBits125 Cut125 Read125 Prefix295 Enclose295 Numeric125 Assemble125 Gate125
elif [ "$1" = "--all" ]; then
  set -- Data125 FlowBits125 Cut125 Read125 Prefix295 Enclose295 Numeric125 Assemble125 \
    WarmFacts125 Charge125 Leading125 Decimal295 DecimalCert125 Details125 Gate125 Result125
fi
for mod in "$@"; do
  case "$mod" in
    Enclose295) [ -f score/Prefix295.olean ] || ./score/build.sh Prefix295 ;;
    Numeric125) [ -f score/Enclose295.olean ] || ./score/build.sh Enclose295 ;;
    Assemble125) [ -f score/Numeric125.olean ] || ./score/build.sh Numeric125 ;;
  esac
  echo "Building score/$mod"
  if [ -f "score/$mod.lean" ]; then
    "$lean" -s65536 -o "score/$mod.olean" "score/$mod.lean"
  else
    "$lean" -s65536 --root=../proof295 -o "score/$mod.olean" "../proof295/score/$mod.lean"
  fi
done
