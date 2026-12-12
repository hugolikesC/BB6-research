#!/bin/sh
set -eu
cd "$(dirname "$0")"
for file in old/Fresh??.lean old/Later??.lean old/Full.lean;do
 if [ ! -f "${file%.lean}.olean" ] || [ "$file" -nt "${file%.lean}.olean" ]; then
  ./check.sh "${file%.lean}"
 fi
done
