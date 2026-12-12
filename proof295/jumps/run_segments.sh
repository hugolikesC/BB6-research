#!/bin/sh
set -eu
cd "$(dirname "$0")"
for p in Segment??.lean Full295.lean
do
  m=${p%.lean}
  echo "Checking $m"
  ./check.sh "$m"
done
