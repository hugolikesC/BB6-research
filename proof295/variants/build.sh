#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
if [ "$#" = 0 ]; then set -- Mirror Starts125 Starts135 Link; fi
for mod in "$@";do
  ./runLean.sh "variants/$mod"
done
