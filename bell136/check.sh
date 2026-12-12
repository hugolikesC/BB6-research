#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.:../proof295
if [ ! -e ../proof295/Raw295.olean ] || [ ../proof295/Raw295.lean -nt ../proof295/Raw295.olean ]; then
  (cd ../proof295 && ../lean-serial -o Raw295.olean Raw295.lean)
fi
if [ "$#" = 0 ]; then set -- Raw136 Round136; fi
for f in "$@";do
  ../lean-serial -s65536 -o "$f.olean" "$f.lean"
done
