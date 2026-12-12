#!/bin/sh
# From any directory. The shared Lean wrapper manages its own lock.
set -eu
cd "$(dirname "$0")"
python3 -B check_bounds.py
python3 -B test_words.py
python3 -B test_classes.py
python3 -B test_pairs.py
python3 -B test_raw.py
if [ "${1-}" != --python-only ]; then
    python3 -B rebuild.py
fi
