#!/bin/sh
# Lean 4.19 with Std. Give an explicit module list for incremental builds.
set -eu
cd "$(dirname "$0")"
if [ -z "${LEAN:-}" ] && [ -x ../../lean-serial ]; then
  LEAN=../../lean-serial
fi
lean=${LEAN:-lean}
if [ ! -x "$lean" ] && ! command -v "$lean" >/dev/null 2>&1; then
  echo 'Set LEAN to a Lean 4.19.0 executable or install lean on PATH.' >&2
  exit 1
fi
check_module() {
  case "$lean" in
    *lean-serial) "$lean" -s65536 "$@" ;;
    *) "$lean" -j1 -s65536 "$@" ;;
  esac
}
export LEAN_PATH=".:../../proof295:../../review/orbit295${LEAN_PATH:+:$LEAN_PATH}"
if [ ! -f ../../proof295/reader/Queue295.olean ]; then
  mkdir -p scratch/standalone/reader
  check_module --root=../../proof295 -o scratch/standalone/reader/Queue295.olean ../../proof295/reader/Queue295.lean
  export LEAN_PATH="scratch/standalone:$LEAN_PATH"
fi
if [ "$#" -eq 0 ]; then
  set -- Interface Warm Definitions Bands Pairs Rows Sound Anchor Certificate Chunks ChunkEq
fi
for module in "$@"; do
  case "$module" in
    gscore/*|writer/*) file=$module ;;
    *) file=writer/$module ;;
  esac
  printf 'Checking %s.lean\n' "$file"
  check_module -o "$file.olean" "$file.lean"
done
