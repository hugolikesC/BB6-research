#!/bin/sh
set -eu
cd "$(dirname "$0")"
mode=${1:-all}
case "$mode" in
    all) set -- --references ;;
    standalone|finite) set -- ;;
    *) echo 'usage: ./check.sh [all|standalone|finite]' >&2; exit 2 ;;
esac
mkdir -p .work
work=$(mktemp -d "$PWD/.work/results.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export TMPDIR="$work"
python3 -B audit.py "$@" > "$work/raw.json"
diff -u raw.json "$work/raw.json"
echo "All raw tape checks match"
python3 -B arithmetic.py > "$work/arithmetic.json"
diff -u arithmetic.json "$work/arithmetic.json"
echo "All independent arithmetic checks match"
if [ "$mode" = all ]; then python3 -B compare.py "$work/arithmetic.json"; fi
if [ "$mode" != finite ]; then ./build.sh "$mode"; fi
