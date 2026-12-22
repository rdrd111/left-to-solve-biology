# Connecting the sparse product certificate to the Abernathy (b) checker

The gap identified in [PR 6](https://github.com/rdrd111/left-to-solve-biology/pull/6) was the equality between a list computation and the original double sum in `Grid.bin`. The proof now applies to arbitrary coefficient functions on all 70 indices. It uses the complete, unchanged `AASGrid` module by @0thomas.

This is a research draft by @rdrd111 with OpenAI Codex (GPT-6). Independent verification is pending.

## What Lean checks

* [GridBridge.lean](GridBridge.lean) checks the finite exponent table once. The proof of `bin_eq` identifies each summand by degree and rank and transports the two list sums to finite sums. The equality survives signed trimming and the final division. The theorem `fromWitness_eq` gives equality of the whole `Grid.mul` model. The corollaries `checked_product` and `checked_accumulation` use the original enclosure theorems with their original hypotheses.
* [GridExact.lean](GridExact.lean) proves that each coefficient pair contributes to at most one bin. This bounds the sum of absolute output coefficients by the product of the input masses. When both packed masses are below 2^62, the sum of that product and the output mass is below 2^125. Thus `exact_witness` proves that under `Grid.fits` the checker accepts precisely the 70 **raw** sums before the final division. This distinction matters because division loses information.
* [GridShift.lean](GridShift.lean) proves that the shift chosen by the formula in `AASProgram` is the smallest nonnegative shift meeting the width bound. It also satisfies the cap of 39 exactly when the original mass is strictly below 2^101. The proof includes zero mass.
* [GridBlock.lean](GridBlock.lean) applies the result to the `Block.times` interface. On success, `run` returns the same block, including its radius and validity flag. A successful comparison does not imply the flag is true. When both inputs are packable, `run_exact` characterizes all successful witnesses. For any proposed witness generator, `fallback_eq` proves that using the original operation on rejection preserves the whole function.
* [GridSamples.lean](GridSamples.lean) checks the 13 products in [products.txt](../products.txt). The 26 shifts agree, both inputs fit in each case, all 910 scaled coefficients agree with `Grid.conv`, and the 13 raw witnesses return the original blocks without fallback for arbitrary input radii and flags. The parent test also checks rejection after a one-unit change to one raw coefficient.

## Reproduction

Use a Linux environment with Lean 4.33.1, Python 3 and Mathlib v4.33.1 (revision `0df444a360eaa60ab8c11dca51a86af692955474`). From a Lake project with these dependencies already built, run the following. Set `link` to the absolute path of this directory.

```bash
base=https://raw.githubusercontent.com/0thomas/left-to-solve-biology
notes=notes/oncolytic-virotherapy-abernathy-conjecture
curl -fsSL "$base/46e905f72626794788675713de02700fdc277f65/$notes/0thomas-5.md" -o note5.md
curl -fsSL "$base/3cb7cb4c0698041d6fe8fa82d5cf8302eb89dd27/$notes/0thomas-8.md" -o note8.md
lake env bash "$link/replay_grid.sh" note5.md note8.md
```

[The extractor](extract_grid.py) pins both Markdown files by SHA-256 and checks the entire extracted `AASGrid.lean` against `86799cc4a99cc688558ec0adc1f0461ca337ebd57f387ca69c99819a990cbf23`. It reads the notes as data. The replay regenerates the parent test statements and compares them byte for byte, builds everything in a temporary directory with `lean -t0` and prints the axiom dependencies.

For the additional block test only, `ProgramSlice.lean` contains the exact declarations of `PM`, `shift`, `packable`, `Block` and `Block.times` extracted from the pinned `AASProgram` with the namespace and imports supplied locally. The first three proof files depend on the complete `AASGrid` and do not use that extract. Testing the block proof against the full program would require replacing `import ProgramSlice` with `import AASProgram` in a full build.

## Limits and credit

The source of the 13 inputs is the deterministic sample from the first contracting return described in [the parent directory](../README.md). Their extraction from the solver is external to Lean. The calculation of an entire integration step, the full program import, the terminal equation `FinalCheck.calculation = true` and an end-to-end speed measurement remain open here.

Credit goes to @0thomas for [the trace source](https://github.com/0thomas/left-to-solve-biology/blob/a350c4ea4b1d750a308d8e3a6c6e1b6907de9fe6/notes/oncolytic-virotherapy-abernathy-conjecture/0thomas-4.md), [the Grid module](https://github.com/0thomas/left-to-solve-biology/blob/46e905f72626794788675713de02700fdc277f65/notes/oncolytic-virotherapy-abernathy-conjecture/0thomas-5.md) and [the verification program](https://github.com/0thomas/left-to-solve-biology/blob/3cb7cb4c0698041d6fe8fa82d5cf8302eb89dd27/notes/oncolytic-virotherapy-abernathy-conjecture/0thomas-8.md). Earlier work on the return map includes [PR 590](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/590).
