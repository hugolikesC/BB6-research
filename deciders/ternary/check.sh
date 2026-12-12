#!/bin/sh
# Run from the source tree or any directory. LEAN may name another Lean 4.19 executable.
set -eu
cd "$(dirname "$0")"
if [ -z "${LEAN:-}" ]; then
    if [ -x "../../lean-serial" ]; then
        LEAN=$PWD/../../lean-serial
    else
        LEAN=lean
    fi
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/bb6-ternary.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
export PYTHONDONTWRITEBYTECODE=1
"$LEAN" --version
if grep -nE '(sorry(Ax)?|admit|axiom|native_decide)([^[:alnum:]_]|$)' ./*.lean ; then
   echo 'unapproved proof shortcut in Lean sources' >&2
   exit 1
fi
(
    cd "$work"
    python3 "$OLDPWD/generate.py"
)
cmp "$work/certs.json" certs.json
cmp "$work/Sweeps.lean" Sweeps.lean
for file in Machine Pair Sweeps Line446 Line468 Vertical Quadrant Narrow Invariant; do
    echo "Checking $file.lean"
    "$LEAN" -j 1 -o "$work/$file.olean" "$file.lean"
done
python3 verify.py --steps "${STEPS:-100000}"
