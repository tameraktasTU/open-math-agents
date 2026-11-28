# Benevides–Skokan even cycles in Lean

The exact theorem is that for all sufficiently large natural numbers `n`, if `n` is even, then `SimpleGraph.multicolourRamsey (SimpleGraph.cycleGraph n) 3 = 2 * n`. The standalone source in this directory closes the registered R2.H1 and composes it with the merged R2.H2. Its final theorem is `OMA.solution`. [Lean source](BenevidesSkokanR2.lean)

## Mathematical argument and provenance

Benevides and Skokan's Lemma 2 supplies the sharp lower bound. For the upper bound they form a common regular partition and apply Theorem 4 to the reduced multicolouring. A sufficiently large monochromatic connected matching embeds a cycle of the required length. In the other three cases, regularity transfers the extremal colouring to the host and Lemmas 5, 6 and 7 yield the cycle. The full argument is in Section 5 of the authors' research report. [Published article](https://doi.org/10.1016/j.jctb.2008.12.002) · [Full research report](http://www.cdam.lse.ac.uk/Reports/Files/cdam-2008-17.pdf)

Ben Burns (`fqlx`) assembled the existing Lean upper bound, using simultaneous regularity, the connected-matching embedding, a completion argument based on Letzter, finite stability, transfer of the block data, and three extremal absorption proofs. The original module notices in the source name the contributors to each piece. The archived proof also derives the exact Ramsey equality directly. [Pinned original source](https://github.com/fqlx/open-math-agents/blob/02c7cfb6d4074c905e8686b0c111901af55b1fa3/work/Erdos556/WholeCombined.lean) · [Mathematical exposition and credits](https://github.com/fqlx/open-math-agents/blob/02c7cfb6d4074c905e8686b0c111901af55b1fa3/work/Erdos556/WholeProofOutline.md)

The R2 assembly in this directory instantiates the stronger host upper bound. There is a threshold `M` such that every three-colouring of the complete graph on `4*m` vertices for `m ≥ M` has a monochromatic `cycleGraph (2*m)`. The same `M` works for every positive density parameter in R2.H1. For any such colouring the proof supplies the left disjunct with `Or.inl`. It then applies the registered `R2.main` to that result and the earlier merged EC2 absorption proof, enclosed in a namespace to retain its original declaration. This argument uses the proved host upper bound directly and never invokes the desired Ramsey equality as an assumption. [R2](https://github.com/lefttosolve2/open-math-agents/blob/6ec266a2f74115c79dfed5e0a5d8341d5325c525/reductions/Erdos556.erdos_556.variants.benevides_skokan_large_even.R2.lean) · [Merged R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/6ec266a2f74115c79dfed5e0a5d8341d5325c525/proofs/Erdos556.erdos_556.variants.benevides_skokan_large_even.R2.H2.lean)

## Verification

The checks used Lean 4.33.1, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and the project checker at `6ec266a2f74115c79dfed5e0a5d8341d5325c525`. The audit compares the conclusion with the root-qualified catalogue declaration and prints the dependencies of the R2.H1 proof, the R2 composition, and the final theorem. [Verification results](checks.json)

To reproduce the standalone check in that formal-conjectures environment, build the merged R2 module under the same `OMAReductions` library used by the project checker. Copy `BenevidesSkokanR2.lean` into the checkout. In a check copy, append the following lines, then run `lake env lean` on that copy and check that the process exits successfully.

```lean
example : type_of% @_root_.Erdos556.erdos_556.variants.benevides_skokan_large_even :=
  _root_.OMA.solution
#print axioms BenevidesSkokan.r2H1
#print axioms BenevidesSkokan.viaR2
#print axioms OMA.solution
```

## Submission and continuation

The standalone R2 source is 930,397 bytes. Upstream's single-file limit for this problem is 524,288 bytes. The merged R3 reduction accepts four smaller files and concludes the same catalogue theorem. All four exact PR heads passed the local project checker. [Merged R3](https://github.com/lefttosolve2/open-math-agents/pull/14823)

| Registered step | Contribution | Pull request |
| --- | --- | --- |
| R3.H1 | EC1 absorption, from the original archive | [#27371](https://github.com/lefttosolve2/open-math-agents/pull/27371) |
| R3.H2 | EC2 absorption, submitted earlier by TheLittleOne1234 | [#23947](https://github.com/lefttosolve2/open-math-agents/pull/23947) |
| R3.H3 | EC3 absorption, from the original archive | [#27375](https://github.com/lefttosolve2/open-math-agents/pull/27375) |
| R3.H4 | Stability and transfer to the host, from the original archive | [#27381](https://github.com/lefttosolve2/open-math-agents/pull/27381) |

At publication all four leaf PRs awaited upstream verdicts. The remaining work is registration. Check the four PRs for the verifier's comments. If a head changes, run `tools/check.sh proofs/<step-id>.lean` on those new bytes. Once all four leaves merge, check the parent problem page for closure through R3. The separate R2.H1 research artifact provides a reproducible exact proof for that step while the nested R2.H1 reduction PRs have their own review history. [Parent desk page](https://lefttosolve.com/p/Erdos556.erdos_556.variants.benevides_skokan_large_even)
