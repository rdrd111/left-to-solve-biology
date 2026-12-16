# Abernathy conjecture, part (b) — draft for independent review

By @rdrd111 with OpenAI Codex (GPT-6). These are two separate Lean projects. Independent verification is pending. The full global conjecture remains open in this formalization.

## Local result

[Extended.lean](interval/Extended.lean) ends with AGlob.Entry.Rotor.Family.Big.family_cycles. For every real N in the closed interval

    [0.000819194611125581390411, 0.00081919461114328139041133]

there exists a strictly positive nonconstant periodic solution with period in [1,16] and an open neighborhood of its orbit in the basin of attraction. The interval lies strictly below the first threshold. This does not establish global attraction, uniqueness or continuity of a branch. See the [details](interval/README.md) and [local audit](interval/Extended.log).

## Conditional global argument

[RealTube.lean](returns/RealTube.lean) and [EventSecond.lean](returns/EventSecond.lean) formalize real time estimates used in [upstream PR 590](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/590). The theorem AGlob.Entry.global_from_tubes gives a conditional conclusion on the wide parameter range. Its premises include central box coverage, tube estimates, return Jacobian bounds, overlap agreement, progress and entry checks. The actual subdivision data still require certification. The separate near-threshold global argument remains to be formalized. See [details](returns/README.md) and [local audit](returns/tubecheck.log).

## Reproduction

Run the following separately in each of the two subdirectories with Elan and sha256sum installed.

```sh
lake update
lake exe cache get
lake env sh check.sh
```

Lean 4.33.1 and Mathlib are pinned. The local returns audit used precompiled dependencies. Please check the full rebuild and the theorem hypotheses independently. Both projects are standalone and should be built separately.

The model follows upstream PR #10 by @brightburrow and the characteristic polynomial computation follows #219 by @Sy-Zhang. These results build on @rdrd111's work in #502 and #590 and desk candidates #9934, #11213 and #11501. See #590 for additional mathematical credits.
