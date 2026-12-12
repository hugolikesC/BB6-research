#!/bin/sh
# Reproduce the finite checks and/or a clean Lean build, one job at a time.
set -eu
cd "$(dirname "$0")"

usage() {
    printf '%s\n' 'Usage: sh check.sh [--python-only | --lean-only]'
}

if [ "$#" -gt 1 ]; then
    usage >&2
    exit 2
fi
case "${1-}" in
    --help|-h) usage; exit 0 ;;
    --python-only|--lean-only|'') ;;
    *) usage >&2; exit 2 ;;
esac

if [ "${1-}" != --lean-only ]; then
    python3 -B check_bounds.py
    python3 -B test_words.py
    python3 -B test_classes.py
    python3 -B scale_check.py
    python3 -B check_entropy.py
    python3 -B test_entropy.py
    python3 -B test_pairs.py
    python3 -B test_returns.py
    python3 -B test_phases.py
    python3 -B test_raw.py
fi
if [ "${1-}" != --python-only ]; then
    python3 -B rebuild.py
fi
