#!/bin/sh
# Run from any directory, given Lean 4.19.0 with Std.
set -eu
cd "$(dirname "$0")"
if [ "${1-}" != "--have-reader" ]; then
  ./runLean.sh reader/Queue295
  ./runLean.sh reader/Control295
  ./runLean.sh reader/Valid295
fi
for mod in Raw295 Packed295 Startup295 Atoms295 Hub295 Streams295 \
           Bounce295 Last295 Front295 Seed295 Rows295 Transfer295
do
  echo "Checking $mod"
  ./runLean.sh "$mod"
done
