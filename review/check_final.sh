#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=$PWD
export LEAN_PATH="$root/proof295:$root/review/orbit295:$root/teams/G:$root/review/twin295"
checkone(){
  cd "$root/$1"
  echo "Compiling $2"
  "$root/lean-serial" -s65536 -o "$2.olean" "$2.lean"
}
if test "$#" = 0;then
 checkone proof295 Solved295
 checkone proof295 Large295
 checkone review/twin295 Twin
 checkone review/twin295 Claim
 checkone review/twin295 Final
else
 for mod in "$@";do checkone review/twin295 "$mod";done
fi
