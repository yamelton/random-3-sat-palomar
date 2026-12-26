# Finite certificate checks

The comparison statement, solution wrapper, comparator configuration,
dependency revisions and Lean version are unchanged from `a135659`.
The first four sections describe `2242039`.
The figures below measure individual operations. A complete optimized
build, final axiom report and independent replay are still required.

## Prices and matrix forms

The existing staircase supplies a cutoff for each row in windows 03–20.
Use the original partition tree up to that cutoff, then set the remaining
prices to zero. This changes the witnesses supplied to the matrix checks.
The upper and lower bounds still have to pass with the new witnesses.

The proposal loop now visits the sum of the cutoffs, previously the sum
of the full rectangle sizes. The counts from the 18 bands are as follows.

| Operation | Baseline | `2242039` |
| --- | ---: | ---: |
| Candidate pairs | 115,981,000 | 6,506,240 |
| Sheet columns | 87,320 | 21,700 |
| Rows with prices to compute | 21,860 | 16,640 |

The last fragment of each active row is evaluated directly. A preceding
fragment is stored as one word, independently of the size of the full row.
`TrackStairLow.Forms.mixed_prefix` proves that the omitted terms in each
matrix sum vanish. It uses the price bounds for the full width and the
checked width of the packed word. `TrackBatch.Forms.trimmed_checked`
proves the shortcut for zero blocks of 200 prices. `sameRow` requires
equality of both inputs and results when an empty row is reused.

The Lean 4.35.0 component checks below used one thread and cached imports.
Timings in seconds cover the replay loop for the matrix forms. They exclude
sheet construction, loading, row certificate generation and the Gram checks.
The baseline times are from earlier builds under different machine load.

| Window | Form rows | Earlier log | Optimized |
| --- | ---: | ---: | ---: |
| 04 | 1,130 | 83.983 | 6.308 |
| 09 | 830 | 281.340 | 5.700 |

An independent integer calculation using the baseline data screened all 18
windows. It passed the matrix tolerances with the shortened prices. In 04
and 09 the new Lean output matched its price words and all 196,000 form
entries. This numerical screening is separate from Lean verification.

## Shared powers

`TrackPower.PowerPlan` uses each distinct binary prefix of a degree once
in the generated expression graph. The original 62-step ladder, rounding
direction and error bounds are preserved. The kernel checks the graph
against a fold over the original list with arbitrary operation parameters.
The arithmetic identities then specialize the graph to both signs and both
tables, for the scalar rules and for signal generation.

Ten matched single-sample rule checks on one thread took 4.219 seconds
using the reference function and 0.949 seconds with shared powers.
The two plans also took 0.220 seconds in total to check once. The four
rule equalities were exported together and accepted by Lean's checker
and con-ron in verified mode (953 declarations).

## Shorter high-matrix products

`TrackHigh.checkPrefix` checks that the columnwise maximum has no nonzero
digits beyond the active width. `cross_prefix` then shortens the exact
signed dot products with a finite-sum identity. The radii, diagonal and
full-width conclusion are unchanged. For each of the 14,878 distinct
entries per window, the total number of positions across windows falls
from 87,320 to 21,700. The Gram test still checks the entire 172×172 matrix.

## Large integers and reuse within blocks

The Lean 4.35 exporter prints natural literals in decimal. Some original
literals exceed one million bits. `TrackBatch.CertificateWord` splits
selected certificates into leaves of at most 8,192 bits. Pairs of leaves
are combined with shifts and addition in a balanced tree. Decimal
conversion now deals with bounded inputs and the depth of the joins grows
logarithmically with word length. Proposed values remain subject to the
same arithmetic checks in the kernel.

Reassembling words at each use costs time. For the forms, slice vectors,
high-matrix rows and triangular Gram comparisons, small blocks of up to
eight neighboring proofs allow the kernel to reuse the fixed data.
The transpose in `Bypass21.Build.Layout` compiles 64 columns at a time.
Each program reads a 6,144-bit slice of each 2,893-lane row. Its equality
with the original column is proved for every index within the slice.

Observed on the same machine with one Lean thread, using small test cases

| Check | Earlier method | Revised method |
| --- | ---: | ---: |
| Export of 10 Gram and 10 orbit samples | 15.398 s | 2.863 s |
| 32 × 200 multiplications with split inputs, separate or grouped | 0.578 s | 0.128 s |
| Last eight high rows of window 09, split inputs, separate or grouped | 4.586 s | 1.984 s |

Both checkers accepted the 20 exported witness proofs. The 8,881
declarations for the nine targets in `PortTests.Independent` also passed
Lean replay and con-ron in verified mode. These include the general
zero-tail and power lemmas, the transpose identity and a 129×129 Gram
example with a partial final block. A targeted transpose test checked
columns 0–64, 1,450–1,451 and 2,890–2,892, using the baseline weight table.

The form timings above were taken before splitting the large integers.
The window 04 form loop with split inputs and blocks took 19.660 seconds.
The high-matrix trial for window 09 with the shortened width and blocked
checks used cached baseline column inputs. It took 3.125 seconds to propose
the entries, 11.699 seconds to check them and 3.112 seconds to verify the
Gram test. The tests on eight rows above cover the split column encoding.
These timings should not be extrapolated to a complete build or replay.

## Further reductions after `2242039`

### Paired high-matrix products

For real columns, adjacent samples have equal coordinates. For imaginary
columns, the signs are opposite. For either sign, two terms combine as

```text
x₀ y + x₁ (±y) = (x₀ ± x₁) y
```

The two weighted coordinates may have different prices.
`TrackHigh.Paired.paired` checks the required symmetry on the right operand.
If the symmetry fails or the width is indivisible by four, the original
dot product is used. Otherwise `merge` forms the sum or difference, and
`weave` interleaves the two halves of each operand into the empty slots.
The proof checks the permutation, bounds on carries, signed arithmetic
and rounding. It equates the shortened product with the full one.

When all columns qualify, this halves the 21,700 active positions per
entry across the 18 bands. In window 09, all 172 columns qualified.
With cached columns and prices, all 14,878 distinct entries matched the
earlier output byte for byte. Timings in seconds for the same window
on one Lean thread are shown below.

| Stage | `2242039` | Paired |
| --- | ---: | ---: |
| Propose rows | 3.125 | 1.327 |
| Check rows | 11.699 | 3.788 |
| Check the 172×172 Gram matrix | 3.112 | 3.365 |

Lean replay and con-ron in verified mode accepted the 6,928 declarations
behind nine targets, including the general product and cell theorems,
both signs, fallback cases and rejection of invalid rounded values.

### Shared tails in the lower matrix

The last rows of a form table can be identical. `commonStart` detects
the longest constant suffix in which all diagonal 2×2 blocks agree and
all off-diagonal 2×2 blocks agree. Each of the 25 programs still proves
its own specialization for the prefix and suffix. Only two evaluations
per output position are needed for the suffix. `Direct.split_valid`
combines the two sums before applying the original bias correction.

The 18 cutoff tables have 5,220 trailing zero rows among 21,860 rows.
Sharing exactly these rows would reduce the number of row contributions
from 25 × 21 × 21,860 = 11,476,500 to
21 × (25 × 16,640 + 2 × 5,220) = 8,955,240. This is a count based on
the cutoffs. The window 09 test detected the expected 190 rows and
checked 15 tiles, including the first and last diagonal blocks.

### Shorter witnesses

`CertificateWord.lanes` removes a common offset and packs disjoint
strips into unused bits of each digit. Reconstruction uses at most four
shift-and-union steps, a mask and addition of the replicated offset.
The generator compares the complete restored integer with its input,
falling back to the balanced representation on failure. The kernel
checks the restored integer in every consuming proof.

- In a sample of 225 real 2,893-entry slice vectors, every vector
  round-tripped. Counting distinct 8,192-bit leaves by their actual bit
  lengths gave 43,812,910 bits before and 11,707,384 after packing.
- A separate test on every fifth vector exported an arithmetic check
  over 45 vectors from each representation. Both kernels accepted both
  exports. Their sizes fell from 5,843,382 to 2,256,567 bytes. Export,
  Lean replay and verified con-ron took 10.283 and 3.362 seconds in total.
- The triangular Gram factor stores only the prefix through the diagonal.
  The reverse prefix is shared with the scalar check. A count on the
  830 baseline rows in window 09 gave 118,984,245 and 22,628,652 distinct
  leaf bits for the factors and masks. The 129×129 Lean test ran in
  0.828–0.923 seconds versus 0.837 seconds previously.
- Orbit intervals store a lower bound and width. A 480-bit lower part
  and a 160-bit width often fit in one slot. Wider cases use separate
  words. Both kernels accepted the 526 declarations for the sample rows.
- Reflected sheets reuse the first sheet with a parity mask and an
  exact correction. Window 09 passed all 1,100 sheet and 830 form checks
  with cached price proposals. Their respective loops took 10.840 and
  9.083 seconds. The tests include a short block of odd length.

The bit counts above measure selected numeric inputs. Actual exported
files also contain definitions and proofs. The independent replays used
selected targets with their dependencies. The complete Solution has yet
to be checked with these changes.

### Bounding many small terms with one quadratic form

`TrackMidpoint.Energy` partitions the real and imaginary rows by their
exponential factors. It keeps the original per-row computation for levels
below 5 in the front table and 7 in the rear table. For each high-grid
sample a guard checks that the remaining factors have magnitude at most
2⁻⁵², along with the input word, sum and phase bounds.

For a row above the cutoff, retain the predictor and the real anchor rounded
down to 50 fractional bits. `component_bound` bounds the discarded phase
term and the rounding error. It accounts for the original charge radius too.
If `s` is the adjusted integer predictor, the original squared charge is
at most 2³²⁷ s² + 2⁴³³ per coordinate. Three extra coordinates incorporate
the anchor and the two packing biases.

The adjusted predictors are the coordinates of A(u − v), for a fixed matrix
A and two nonnegative vectors depending on the sample. With G = AᵀA,

```text
∑ sᵢ² = uᵀGu + vᵀGv − 2uᵀGv.
```

`energy_eq` proves this formula for the packed implementation, including
the bounds on 320-bit digits. The kernel checks the partition, the original
program for the retained rows and each column of G. The sum of squares costs
three evaluations of a small bilinear form at each eligible sample.
`finish` proves the resulting upper bound for all inputs. If a guard fails
or the bound exceeds the budget, `screen` uses the full original calculation.
`restore_bound` transfers the result to the original sample predicate.

| Table | Original rows | Retained rows | Rows of A | Size of G | One-time preparation |
| --- | ---: | ---: | ---: | ---: | ---: |
| Front | 3,400 | 641 | 5,518 | 169×169 | 38.854 s |
| Rear | 5,600 | 1,047 | 9,106 | 94×94 | 38.259 s |

A row contributes two coordinates. Rear counts are before reflection.
The times cover constructing the block proofs and proposing and checking
all columns, with one Lean thread and cached inputs. Two separate Lean
checks also compared both paths at ten points on the high grids. They
explicitly verified that each point used the indicated branch.

| Grid indices | Original checks | Screened checks |
| --- | ---: | ---: |
| Front 1,360, 3,200, 5,030, 6,783 | 2.070 s | 1.102 s |
| Rear 780, 1,500, 2,400, 3,183 | 2.005 s | 0.775 s |
| Front 0, fallback | 0.522 s | 0.515 s |
| Rear 0, fallback | 0.520 s | 0.524 s |

These are times for the indicated samples, excluding imports, one-time
preparation and separate branch assertions. Lean replay and verified
con-ron accepted the eight general targets including `restore_bound`
(6,283 declarations) and a complete 100-row block from each side
(6,404 and 6,313 declarations). These sets of declarations overlap.
The two full prepared tables passed Lean's kernel on the original three
axioms. A full grid run and end-to-end replay are still required.

### Projection columns

The projection reserves 192 bits per entry for later weighted sums.
`Column.term` checks whether the existing column can be represented with
64 or 96 bits per entry. It uses the original representation if neither
fits. The reader recovers the complete integer before using the column.

`PortTests.MapWords` took 130 even-numbered columns of the last projection
from 0 through 258. It checked the packed value, shift, span and error of
every column and the original column predicate at 0, 1, 64, 129 and 259.
It then checked the same weighted sum with each representation.

| Representation | Bits before splitting | Setup and readback | Sum |
| --- | ---: | ---: | ---: |
| Original | 37,730,547 | 48 ms | 107 ms |
| Compressed for 128 of 130 columns | 12,589,496 | 74 ms | 17 ms |

Both setups include the round-trip test. Timings exclude imports and the
five predicate checks. Lean replay and verified con-ron accepted the same
export of both sum checks (739 declarations). This measures one linear
combination. Other parts of the projection have separate costs.

### Checking values and transforms together

The value proof and transform proof use the same power ladder at the
same point. `Signal.joint` passes the same input expression to both in
a single check. `values_checked` and `stream_checked` recover the two
original predicates. Their validity does not depend on the kernel
sharing any computation.

Previously, `T060` and `T061` performed separate sequential passes
through the grids. They now apply `finishLeft` and `finishRight` to
the proofs from the existing transform blocks. Lean checks the exact
lengths at both joins. On each side the first grid comprises 31 and
273 samples. The second grid has 16 blocks of 424 samples in front
and 8 blocks of 398 samples in the rear. This covers 10,576 samples
in total.

The sample tests also check two adjacent blocks and the sign change
at indices 30 and 31. The table gives a new run over the same five
high-grid samples per side as above. It compares checking the values
and screened transform in two declarations per point with checking
both in one. Each sum includes one fallback point.

| Side | Values | Screened transform | Separate total | Joint |
| --- | ---: | ---: | ---: | ---: |
| Front | 0.565 s | 1.712 s | 2.277 s | 1.978 s |
| Rear | 0.203 s | 1.319 s | 1.522 s | 1.555 s |

The rear sample was slightly slower. The joint version allows both
sides to schedule the value work across the existing transform blocks.
Lean replay and verified con-ron accepted the eight general targets
(4,677 declarations) including the two concluding theorems with their
range hypotheses. Only selected points were evaluated. The effect on
a complete build has yet to be measured.

### Compiler checks for generated tables

`TrackTint.word`, `Bypass21.Table.field` and `Bypass21.Table.lim`
read kernel declarations produced by the table generators. The
declarations have no compiled implementations. Marking those three
readers explicitly `noncomputable` keeps Lean 4.35.0 from trying to
obtain their executable signatures during boxing.

Recompiling `TrackTint.Shade`, `Bypass21.Data` and their two direct
importers with `LEAN_ABORT_ON_PANIC=1` succeeded using cached inputs.
Each of the following proof exports was byte-for-byte identical to
the export from before the annotation change. Lean replay and verified
con-ron accepted both files.

| Module | Selected results | Bytes | Declarations |
| --- | --- | ---: | ---: |
| `TrackTint.Shade` | `raw_eq`, `digit_bound` | 45,742,357 | 3,652 |
| `Bypass21.Data` | `witnessed`, `cost_ok`, `edge_ok`, `ready`, `nodup`, `length_ok` | 5,778,876 | 1,718 |

## Repeating the checks

After installing the dependencies as described in the README, use

```sh
export LEAN_ABORT_ON_PANIC=1
lake build +TrackTint.Level +Bypass21.Design
lake build +PortTests.EnergyFront +PortTests.EnergyRear
lake build +PortTests.EnergyFrontSamples +PortTests.EnergyRearSamples
lake build +PortTests.Words +PortTests.LanePacking +PortTests.Paired
lake build +PortTests.Sheets +PortTests.SliceWords +PortTests.TileTail
lake build +PortTests.MapWords
lake build +TrackBatch.Replay09
lake build +PortTests.Independent
lake build +PortTests.Power
lake build +PortTests.Sparse
lake build +TrackBatch.Replay04
lake build +TrackGrams.HighPoint09
```

The word test checks encoding boundaries, Gram nodes and orbit vectors.
The power test checks both implementations on the same negative, middle
and high inputs. The sparse test checks a representative of every window 09
cutoff, the last row, and the theorem transferring the result to the full
width. It uses the form checks for all 830 rows. Window 04 exercises the
other sheet generator. Use the full build targets in the README to test
all rows, both matrix bounds and the final theorem.
