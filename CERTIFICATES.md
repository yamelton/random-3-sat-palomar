# Finite certificate checks

The comparison statement, solution wrapper, comparator configuration,
dependency revisions and Lean version are unchanged from `a135659`.
The figures below measure individual operations. A complete optimized
build, final axiom report and independent replay are still required.

## Prices and matrix forms

The existing staircase supplies a cutoff for each row in windows 03–20.
Use the original partition tree up to that cutoff, then set the remaining
prices to zero. This changes the witnesses supplied to the matrix checks.
The upper and lower bounds still have to pass with the new witnesses.

The proposal loop now visits the sum of the cutoffs, previously the sum
of the full rectangle sizes. The counts from the 18 bands are as follows.

| Operation | Baseline | This branch |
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

## Repeating the checks

After installing the dependencies as described in the README, use

```sh
lake build +PortTests.Words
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
