#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.:../proof295:../review/orbit125:../teams/G
for f in "$@"
do
 echo "Verifying $f"
 ../lean-serial -s65536 -o "$f.olean" "$f.lean"
done
