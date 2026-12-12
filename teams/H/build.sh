#!/bin/sh
# All source builds use private copies. No .olean from the source folders is read.
set -eu
cd "$(dirname "$0")"
H="$PWD"
tool=lean
for candidate in "$H"/../../.tools/lean-4.19.0-*/bin/lean; do
    if [ -x "$candidate" ]; then tool="$candidate"; break; fi
done
lean_bin=${LEAN:-$tool}
case "$lean_bin" in
    /*) ;;
    */*) lean_bin="$H/$lean_bin" ;;
esac
if [ -x "$H/../../lean-serial" ]; then
    case "$lean_bin" in
        */lean-serial) ;;
        *) LEAN_BINARY=$(command -v "$lean_bin")
           export LEAN_BINARY
           lean_bin="$H/../../lean-serial" ;;
    esac
fi
mode=${1:-all}
case "$mode" in
    all|standalone)
        mkdir -p "$H/.work"
        work=$(mktemp -d "$H/.work/build.XXXXXXXX")
        trap 'rm -rf "$work"' EXIT
        ;;
    *) echo 'usage: ./build.sh [all|standalone]' >&2; exit 2 ;;
esac
export LEAN_PATH=.
export TMPDIR="$work"
cd "$work"
"$lean_bin" --version
compile() {
    base=$1
    path=$2
    cp "$path/$base.lean" "$base.lean"
    if command -v shasum >/dev/null; then
        shasum -a 256 "$base.lean"
    else
        sha256sum "$base.lean"
    fi
    if ! "$lean_bin" -j1 -o "$base.olean" "$base.lean" > check.log 2>&1; then
        cat check.log
        exit 1
    fi
    cat check.log
    if grep -Eq 'sorryAx|declaration uses .sorry.|failed to compile' check.log ||
       grep 'depends on axioms:' check.log |
           grep -Ev 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$' >/dev/null; then
        echo "unexpected admission in $base.lean" >&2
        exit 1
    fi
}
for f in Literal Walk HydraWalk HydraOrbit HydraTime HydraBand Window Start Borrow Panel Exit Witness Reach CompareScores; do
    compile "$f" "$H"
done
if [ "$mode" = all ]; then
    for f in ChampionCore ChampionCounters ChampionMacros ChampionStages Champion ChampionHeight ChampionBounds; do
        compile "$f" "$H/../../champion"
    done
    compile Antihydra "$H/../../dynamics"
    for f in Transfer Agreement; do
        compile "$f" "$H"
    done
    for f in ChampionSums ChampionTime ChampionModulo ChampionBits; do
        compile "$f" "$H/../../champion"
    done
fi
echo "Done ($mode)"
