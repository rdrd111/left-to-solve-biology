#!/usr/bin/env bash
set -euo pipefail
five=$(realpath "$1")
eight=$(realpath "$2")
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -f -- "$work"/*.olean "$work"/*.lean "$work"/*.txt "$work"/*.log; rmdir "$work"' EXIT
cp "$src"/{Carry,Segments,CarryLink,CarryChain,Result}.lean "$src/carry.txt" "$work/"
cd "$work"
python3 -I "$src/generate.py"
python3 -I "$src/slice.py" "$eight"
python3 -I "$src/extract_grid.py" "$five" "$eight"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
ulimit -s 65536
lean --version
opts=(-t0 -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false)
for module in Carry Segments Trace AASGrid CarrySlice CarryLink CarryChain Result; do
    echo "Checking $module"
    date -u
    lean "${opts[@]}" -o "$module.olean" "$module.lean" 2>&1 | tee "$module.log"
done
test "$(grep -c 'Carry.block[0-4]' Trace.log)" -eq 5
grep -q 'Carry.first_return_columns' Result.log
if grep -E 'sorryAx|ofReduceBool|uses .sorry.|error:' ./*.log; then exit 1; fi
echo 'PASS: 65 steps of correlated error propagation, including 4 checkpoint equalities'
