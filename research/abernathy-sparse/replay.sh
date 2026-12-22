#!/usr/bin/env bash
# Run from any directory. Source files are copied to a fresh build directory.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -f -- "$work"/*.olean "$work"/*.lean "$work"/*.txt "$work"/*.py "$work"/*.log; rmdir "$work"' EXIT
cp Sparse.lean Basis.lean Completeness.lean Bridge.lean Scale.lean Samples.lean products.txt generate.py "$work/"
cd "$work"
lean --version
mv Samples.lean recorded.lean
python3 -I generate.py
cmp Samples.lean recorded.lean
export LEAN_PATH=.
opts=(-t0 -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false)
for module in Sparse Basis Completeness Bridge Scale; do
    lean "${opts[@]}" -o "$module.olean" "$module.lean" | tee "$module.log"
done
lean "${opts[@]}" Samples.lean | tee Samples.log
test "$(grep -c 'Samples.sample[0-9]' Samples.log)" -eq 13
grep -q 'Samples.wrong' Samples.log
if grep -E 'sorryAx|ofReduceBool|uses .sorry.|error:' ./*.log; then exit 1; fi
echo 'PASS: 13 products and one rejection test'
