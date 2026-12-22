# A Lean certificate for 70 Taylor coefficients in Abernathy (b)

This is a research supplement by @rdrd111 with OpenAI Codex (GPT-6). It addresses one arithmetic operation in the lower-interval computation. It does **not** establish the remaining global claim or the final Boolean in desk candidate 18259. Independent review is welcome.

## What the proof checks

Given two 70-entry integer coefficient vectors, two trimming shifts and a proposed vector of 70 **unscaled** sums, the verifier checks one integer congruence and a norm bound. The output is divided by the remaining power of two. The proof covers negative coefficients, signed trimming towards zero and final division towards negative infinity.

| File | Result |
| --- | --- |
| [Sparse.lean](Sparse.lean) | `verify_sound` proves agreement for every exponent of total degree at most four, even with repeated terms. |
| [Completeness.lean](Completeness.lean) | `verify_iff` proves the converse under the explicit norm test. |
| [Basis.lean](Basis.lean) | Checks the exponent table, its order, and coverage of all degree-at-most-four exponents. |
| [Bridge.lean](Bridge.lean) | `verify70_sound` identifies all 70 entries with a list double sum filtered by degree and rank modulo 70. |
| [Scale.lean](Scale.lean) | `certify_sound` includes the signed input trimming and output rescaling. `unique_output` rules out two different passing coefficient vectors. |
| [Samples.lean](Samples.lean) | Thirteen concrete theorems each prove equality at all 70 indices. Increasing one raw coefficient by one in the last example provably fails. |

### Why a single congruence works

Use Kronecker substitution with radix B = 2^125. A monomial with exponents (a,b,c,d) contributes its signed coefficient at position

    j = 125(a+b+c+d) + 25a + 5b + c.

Positions add under multiplication. For degree at most four the position uniquely determines the exponent vector, and lies between 0 and 600. Every higher degree begins at position 625 or later. Thus reducing modulo B^601 discards only unwanted degrees. Unoccupied positions are allowed.

Let p and q be the trimmed polynomials and w the proposed raw output. The verifier requires

    norm(p) norm(q) + norm(w) < B
    pack(p) pack(q) − pack(w) ≡ 0  (mod B^601)

where norm is the sum of absolute coefficients. The difference at any position has absolute value strictly below B. Starting at the lowest position, divisibility by B forces that difference to vanish. Dividing by B and repeating proves equality at every retained position. No random point or probabilistic fingerprint is involved.

## Reproduction

Use Lean 4.33.1 on Linux and Python 3.12. All Lean files use only Init and the local modules. Run the following in this directory.

```bash
bash replay.sh
```

This checks that the committed sample propositions are regenerated exactly from [products.txt](products.txt) and replays the proofs in a fresh directory at trust level zero. The only axioms reported in the local replay were propext, Classical.choice and Quot.sound. The theorem statements concern literal integers. Python supplies the test data and never supplies a proof of an equality.

### Trace provenance

The sample is from the first contracting leaf in group 0, row 0 of [@0thomas, note 17917](https://github.com/0thomas/left-to-solve-biology/blob/a350c4ea4b1d750a308d8e3a6c6e1b6907de9fe6/notes/oncolytic-virotherapy-abernathy-conjecture/0thomas-4.md). The return took 65 integration steps. We retained calls 1 through 5 and every 4000th call to the C++ routine accumulate. Each row gives the call index, two trimming shifts, two original vectors, raw product sums and shifted contributions before addition to the accumulator. The sample is deterministic. It is not a statistical validation of the solver.

To reproduce the trace optionally, save the linked raw Markdown as note4.md, inspect its C++ code and [reproduce.py](reproduce.py), and run the following with g++ in a scratch directory containing the script and note. The script checks the source SHA-256 before building and running the instrumented code.

```bash
python3 -I reproduce.py note4.md
```

Compare the resulting products.txt byte-for-byte with this directory's copy. The external program and sampling procedure are outside the Lean theorem.

## Scope and credits

The original return-map work includes [PR 590](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/590). This supplement follows the coefficient order and dyadic conventions in [@0thomas, note 18088](https://github.com/0thomas/left-to-solve-biology/blob/46e905f72626794788675713de02700fdc277f65/notes/oncolytic-virotherapy-abernathy-conjecture/0thomas-5.md) and targets the calculation in [note 18259](https://github.com/0thomas/left-to-solve-biology/blob/3cb7cb4c0698041d6fe8fa82d5cf8302eb89dd27/notes/oncolytic-virotherapy-abernathy-conjecture/0thomas-8.md).

The double sum here is a standalone list specification. A formal identification with the original Mathlib Finset expression in Grid.bin is still needed. The shifts are given inputs. The checker does not verify how the solver chooses them, the error radii, the integration steps, the sampling code or any entire return. No end-to-end speedup or independent verification is claimed.
