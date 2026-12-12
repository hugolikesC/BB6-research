#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH=.:../review/orbit295:../teams/G
lean=${LEAN:-../lean-serial}
for mod in "$@"
do
 "$lean" -s65536 -o "jumps/$mod.olean" "jumps/$mod.lean"
done
