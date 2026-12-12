#!/bin/sh
# Build the six independent executables one at a time.
set -eu
cd "$(dirname "$0")"
if [ "$(uname -s)" = Darwin ] && [ -z "${SDKROOT:-}" ]; then
    SDKROOT=$(xcrun --show-sdk-path)
    export SDKROOT
fi
mkdir -p .build
for name in search fold skew blocks_test sieve rays32; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "$name.cpp" -o ".build/$name"
done
