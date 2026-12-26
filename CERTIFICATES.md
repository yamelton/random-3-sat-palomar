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

## Repeating the checks

After installing the dependencies as described in the README, use

```sh
lake build +PortTests.Power
lake build +PortTests.Sparse
lake build +TrackBatch.Replay04
```

The power test checks both implementations on the same negative, middle
and high inputs. The sparse test checks a representative of every window 09
cutoff, the last row, and the theorem transferring the result to the full
width. It uses the form checks for all 830 rows. Window 04 exercises the
other sheet generator. Use the full build targets in the README to test
all rows, both matrix bounds and the final theorem.
