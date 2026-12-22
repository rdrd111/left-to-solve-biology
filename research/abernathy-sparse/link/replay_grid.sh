#!/usr/bin/env bash
# Run with Mathlib on LEAN_PATH, e.g. via lake env bash ...
set -euo pipefail
if [[ $# != 2 ]]; then
    echo "Usage: bash replay_grid.sh path/to/note5.md path/to/note8.md" >&2
    exit 2
fi
five=$(realpath "$1")
eight=$(realpath "$2")
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -f -- "$work"/*.olean "$work"/*.lean "$work"/*.txt "$work"/*.py "$work"/*.log; rmdir "$work"' EXIT
cp "$src"/../{Sparse,Basis,Completeness,Bridge,Scale,Samples}.lean "$src"/../{products.txt,generate.py} "$work/"
cp "$src"/{GridBridge,GridExact,GridShift,GridBlock,GridSamples}.lean "$work/"
cd "$work"
python3 -I "$src/extract_grid.py" "$five" "$eight"
mv Samples.lean recorded.lean
python3 -I generate.py
cmp Samples.lean recorded.lean
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
opts=(-t0 -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false)
for module in Sparse Basis Completeness Bridge Scale Samples AASGrid ProgramSlice GridBridge GridExact GridShift GridBlock GridSamples; do
    echo "Checking $module"
    lean "${opts[@]}" -o "$module.olean" "$module.lean" 2>&1 | tee "$module.log"
done
test "$(grep -c 'Samples.sample[0-9]' Samples.log)" -eq 13
grep -q 'Samples.wrong' Samples.log
test "$(grep -c 'GridBridge.grid[0-9]' GridSamples.log)" -eq 13
for name in bin_eq fromWitness_eq checked_product checked_accumulation exact_witness shift_fits run_sound run_exact fallback_eq; do
    grep -q "GridBridge.$name' " Grid*.log
done
if grep -E 'sorryAx|ofReduceBool|uses .sorry.|error:' ./*.log; then exit 1; fi
echo 'PASS: Grid bridge, completeness, shifts, Block.times interface and 13 products'
