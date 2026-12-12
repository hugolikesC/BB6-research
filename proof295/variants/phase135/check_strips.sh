#!/bin/sh
# Differential test. Build in a temporary directory to keep the sources clean.
set -eu
cd "$(dirname "$0")"
dir=$(mktemp -d "${TMPDIR:-/tmp}/bb6-strips.XXXXXX")
trap 'rm "$dir/strips" "$dir/out.csv" "$dir/all.csv"; rmdir "$dir"' EXIT
if [ "$(uname)" = Darwin ]; then export SDKROOT="$(xcrun --show-sdk-path)"; fi
"${CC:-cc}" -std=c11 -Wall -Wextra -pedantic -O3 strips.c -o "$dir/strips"
"$dir/strips" 2 0 > "$dir/all.csv"
for n in 3 4 5; do
  "$dir/strips" "$n" 2 > "$dir/out.csv"
  tail -n +2 "$dir/out.csv" >> "$dir/all.csv"
done
cmp "$dir/all.csv" strips.csv
printf '%s\n' 'All 28 full-tape differential tests passed.'
