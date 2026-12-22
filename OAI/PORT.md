# Provenance of the threshold library

The Lean files in this directory use a subset of [OpenAI's Lean project](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability)
at commit `231fff3d84657fd4e36282e32c099d048bbe6b68`. See the upstream
[overview of the limiting threshold](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/235.md).
The upstream files use Lean 4.34.1. The files included here target Lean
4.24.0 and its mathlib release, which are also used by the published
survey-propagation analysis. The Apache 2.0 license is included as
[LICENSE](LICENSE).

## Scope

* `Probability/RandomSAT` contains all fifteen files. `Model.lean`
  is unchanged. The proof edits in `CenterBounds`, `CenterComparison`,
  `ClauseProcess`, `Clauses`, `Concentration`, `Convergence`,
  `Interpolation` and `Transfer` adapt theorem names, simplification,
  casts, arithmetic tactics and a heartbeat limit.
* `Probability/SATComputability` contains the part needed for
  `relaxedPoissonMinimum_supercritical`, along with dependencies of the
  interpolation proof. Imports and the proofs of several auxiliary
  statements are adapted. Only the needed portions of some files, including
  `RelaxedEnergy`, `RootEnergy`, `AuxiliaryEnergy` and `SignLaw`,
  are retained. The port uses the v4.24.0 names for finite sums of
  integrals, conditionals and other library facts.
* `Probability/DilutedSpin/FiniteLaw.lean` collects definitions and results
  from the upstream files `FiniteLaw`, `PoissonVariance`, `FiniteProjection`
  and `FiniteProducts`. `MarkedPoisson.lean` collects the count lemmas.
  Unused parts of the diluted spin library are omitted.
* `Probability/DilutedSpin/PoissonCompat.lean` adapts results from
  [mathlib's Poisson distribution file at v4.34.1](https://github.com/leanprover-community/mathlib4/blob/v4.34.1/Mathlib/Probability/Distributions/Poisson/Basic.lean)
  to the older PMF-based definition. The source credit is preserved.
* `Probability/SATComputability/MaskLaw.lean` gives a new elementary
  proof of the mask identity used in `PoissonMaskCounts.lean`.
  Containment probabilities determine the law of a random finite set.
  Both constructions give the same generating function for each such
  probability.

The port itself is compiled, including the existence of the limiting
threshold and the positive-energy implication. The link to the signed
triples in the independent problem statement is the finite bijection
in [ThreeSat/Signed.lean](../ThreeSat/Signed.lean).

