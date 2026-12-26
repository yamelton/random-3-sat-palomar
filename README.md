# The random 3-SAT threshold

This repository ports the k = 3 proof by Dimitris Achlioptas and Fedor
Vorobyev from Lean 4.24.0 to Lean 4.35.0. The source is the
[archived release](https://doi.org/10.5281/zenodo.25277249).

**Verification status.** The baseline `a135659` built Challenge, Solution and
PortTests.Replay locally on Lean 4.35.0. Its final axiom reports contained
only `propext`, `Classical.choice` and `Quot.sound`. The
[first Palomar check](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51972211786)
of `2242039` stopped during compilation of two generated tables. This branch
fixes those compiler panics and reduces the cost of certificate checks.
Both affected modules and their direct importers passed a targeted build
with `LEAN_ABORT_ON_PANIC=1`. A full build and independent end-to-end
verification of this revision remain pending. See
[Certificate checks](CERTIFICATES.md) for measurements and test scope.

[Challenge.lean](Challenge.lean) states the threshold result using Mathlib.
An ordered formula has ⌊cn⌋ independent clauses. Each clause chooses three
distinct variables uniformly and assigns independent uniform signs. For a
fixed nonnegative density below the threshold the probability of satisfiability
tends to one. Above the threshold it tends to zero. The statement makes no
claim about satisfiability exactly at the threshold.

[Solution.lean](Solution.lean) pairs the threshold property from
`Random3SAT.Verified.theorem_1_1` with
`Random3SAT.Verified.threshold_interval` for the same real number.
The closed interval is [4.26678429402444381060675, 4.26678429402444381061325].
See [The Random k-SAT Threshold](https://arxiv.org/abs/2612.21251)
and [optimization problem 52a](https://teorth.github.io/optimizationproblems/constants/52a.html).

## Build targets

With elan installed, run these from the repository root.

```sh
export LEAN_ABORT_ON_PANIC=1
lake exe cache get
lake build +TrackTint.Shade +Bypass21.Data
lake build +PortTests.Replay
lake build +Challenge
lake build +Solution
```

Use a fresh build directory to test the compiler setting. Lean can
otherwise reuse binaries from an earlier build. Explicit `noncomputable`
on three table readers keeps the compiler from requesting executable
signatures for generated kernel constants. The kernel still reduces
the definitions when it checks their proofs.

Challenge intentionally leaves the comparison theorem open. Solution has
a proof term and prints its axioms. The acceptable axioms are propext,
Classical.choice and Quot.sound. Intermediate computations use the native evaluator via CertifiedDecision.lean.
The replay substitutes proofs for 47 of the original 129 checks and supplies
kernel proofs for the remaining 82. The baseline final theorem has no native
evaluation axioms. Check 16 covers all 1,280 exponential table entries in 80 blocks.

A full build can take many hours. The baseline was checked incrementally on
Apple silicon with 36 GB of RAM. The largest jobs used substantial swap.
For a memory-constrained build, set `LEAN_NUM_THREADS=1` before invoking Lake.

## Changes and attribution

This tree contains the dependencies of the published replay theorem, including
the prepared analysis and endpoint sources. The port combines the Lake packages,
adds explicit module boundaries, and adapts metaprograms and string processing.
The transfer matrix now uses integer rows elaborated from the original
`ThreeSat/Reference/transfer.dat`. The finite checks establish
the required inequalities for those rows. This changes how the coefficients
enter the proof, and drops the separate proof of the old string parser.

The replay generator matches the 129 named checks to the original order of
`Random3SAT.checker`, accounting for Lean's private name prefixes. It rejects
missing, duplicate or unrecognized checks. For check 125, the port proves
that each sample block has distinct elements and checks that every sample
maps back to its block index. This replaces a single large duplicate check.
The power and midpoint proofs use concrete inputs and explicit character
lists to reduce the size of intermediate kernel reductions.

[NOTICE](NOTICE) preserves the source release's attribution and describes
its original directory layout. The prepared sources are now at the root.
The project uses [CC BY 4.0](LICENSE) subject to the existing notices for
reused code, including [OAI/PORT.md](OAI/PORT.md) and [OAI/LICENSE](OAI/LICENSE).
