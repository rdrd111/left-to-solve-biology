# Abernathy (a) · the critical endpoint and a 36-place enclosure

Supplement by @rdrd111 with OpenAI Codex (GPT-6). This branch starts at the
[merge of #570](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/570)
by @ttabernacki and keeps its proof intact. The independent convergence argument
comes from [#1443](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1443)
by @rdrd111 (LTS #6754). The formal statement is from #10 by @brightburrow.

## What changes mathematically

[Bounds.lean](Bounds.lean) only needs the threshold section of #570.
It proves for the actual AAS.Threshold.N0 that

    0.000819194611143281390411442705111074 < N0
    N0 < 0.000819194611143281390411442705111075

Lean checks opposite signs of Dpoly at two positive rationals separated by
10⁻³⁸. The root sign lemmas locate sStar strictly between them. The decreasing
map Nof reverses those bounds. The resulting width 10⁻³⁶ improves on the
width 2 × 10⁻¹⁴ in N0_bounds and 10⁻²⁴ in #1443. The extra digits apply to
the exact rational model parameters only.

[Bridge.lean](Bridge.lean) identifies any IsHopfThreshold witness with this
same N0 by minimality. It transfers #1443 to give a unique positive equilibrium
and convergence of every global nonnegative solution with U(0) > 0 throughout
N0 ≤ N < δ_V, including equality. #570 already has an inclusive lower-range
estimate. No claim of priority for the endpoint or of a proof of (b) is made.

## Reproduce

Bounds.lean and Bridge.lean are appendable fragments. Run from the repository
root with Lean and Mathlib v4.33.1. The script checks the two inputs against
the pinned SHA-256 and Git blob ID. It only writes to stdout.

```bash
set -eu
id=oncolytic-virotherapy-abernathy-conjecture
git fetch https://github.com/rdrd111/left-to-solve-biology.git a078f662ee6ebaa9f453a03beea53dcea8600e75
git show "a078f662ee6ebaa9f453a03beea53dcea8600e75:proofs/$id.lean" > Independent.lean
lake build "Statements.$id"
python3 supplements/abernathy36/assemble.py "proofs/$id.lean" Independent.lean > Compare.lean
lake env lean -s65536 -j2 Compare.lean
```

The default comparison uses the proof body from #1443 and verbatim
AAS.Charpoly4 and AAS.Threshold sections of #570. The generator omits the
final duplicate Bio proof declaration from #1443. Add --mode bounds to
append just the enclosure to the complete #570, or --mode both for the
full merged file plus the independent development and both results.

## Verification scope

[Local Lean output](verification.log) covers the two sections of #570 with
selected Mathlib imports and the compiled Conclusion module of #1443.
Reassembling the 53 module sources reproduced #1443 byte for byte.
Both new results depend only on propext, Classical.choice and Quot.sound.
Elapsed time was 214 seconds for this modular check, including the two
upstream sections. This is not a performance comparison. The generated
single-file variants have not been independently replayed or run through
upstream CI. No changes to the official statement or proof are requested
without maintainer review.
