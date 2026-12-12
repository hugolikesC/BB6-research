#!/bin/sh
# Run serially, retaining generated files only under .tools.
set -eu
cd "$(dirname "$0")"
mkdir -p .tools/verify
out=.tools/verify
python=${PYTHON:-python3}

build_cxx() {
    if [ -x ../../build-cxx ]; then
        ../../build-cxx "$1.cpp" -o "$out/$1"
    else
        "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "$1.cpp" -o "$out/$1"
    fi
}

quick_checks() {
    "$python" -B check.py
    "$python" -B automatic_checks.py > "$out/automatic.log"
    cmp automatic.log "$out/automatic.log"
    "$python" -B digit_witness.py --selftest > "$out/witness.log"
    cmp witness.log "$out/witness.log"
    "$python" -B runs_check.py > "$out/runs.log"
    cmp runs.log "$out/runs.log"
    "$python" -B scales_check.py > "$out/scales.log"
    cmp scales.log "$out/scales.log"
    "$python" -B ones_check.py > "$out/ones.log"
    cmp ones.log "$out/ones.log"
    echo "Python samples and digit tests passed"
}

full_checks() {
    build_cxx ones_cutoff
    "$out/ones_cutoff" > "$out/ones_cutoff.tsv"
    cmp ones_cutoff.tsv "$out/ones_cutoff.tsv"
    build_cxx periodic
    "$out/periodic" 23 > "$out/periodic.tsv"
    cmp periodic.tsv "$out/periodic.tsv"
    build_cxx depth
    "$out/depth" 28 > "$out/depth.tsv"
    cmp depth.tsv "$out/depth.tsv"
    build_cxx branching
    "$out/branching" "$out/weights.bin" > "$out/branching.log"
    cmp branching.log "$out/branching.log"
    "$python" -B verify_weights.py "$out/weights.bin" > "$out/weights.log"
    cmp weights.log "$out/weights.log"
    echo "Inverse scans and independent integer weight checks passed"
}

prefix_check() {
    "$python" -B orbits.py "$2" --compare "prefix$1.json" > "$out/prefix$1.json"
    "$python" -B replay.py "$1"
}

case "${1:-quick}" in
    quick) quick_checks ;;
    full) quick_checks; full_checks ;;
    lean) sh lean.sh ;;
    prefix20) prefix_check 20 1048576 ;;
    prefix26) prefix_check 26 67108864 ;;
    all) quick_checks; full_checks; sh lean.sh
         prefix_check 20 1048576; prefix_check 26 67108864 ;;
    *) echo "usage: sh verify.sh [quick|full|lean|prefix20|prefix26|all]" >&2; exit 2 ;;
esac
