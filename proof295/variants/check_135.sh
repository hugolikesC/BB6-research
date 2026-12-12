#!/bin/sh
# Uses only the standard Lean 4.19.0 distribution.
set -eu
cd "$(dirname "$0")/.."
case "${1:-}" in
  "") ./check_raw.sh ;;
  --have-raw) ;;
  *) printf '%s\n' 'Use --have-raw only after checking the ordinary raw modules.' >&2; exit 2 ;;
esac
export LEAN_PATH=.
for mod in Extras135 Exceptional135; do
  printf '%s\n' "Checking variants/$mod"
  "${LEAN:-lean}" -j1 -DElab.async=false -s65536 -o "variants/$mod.olean" "variants/$mod.lean"
done
