#!/bin/sh
set -eu
cd "$(dirname "$0")"
for file in blocks/Block???.lean blocks/Complete.lean
do
 mod=${file%.lean}
 if [ ! -f "$mod.olean" ] || [ "$file" -nt "$mod.olean" ] || [ blocks/Piece.olean -nt "$mod.olean" ]
 then
   printf '%s  ' "$(date -u +%T)"
   ./check.sh "$mod"
 fi
done
