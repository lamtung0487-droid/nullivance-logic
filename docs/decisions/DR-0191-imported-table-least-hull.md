# DR-0191 — From an imported rational table to the least enclosing box and a verdict

Parent: 4477c5e (DR-0190). This extension removes the trusted-corner precondition
from the public entry point TableImport.execute. The semantics and DR-0190 checker
are unchanged.

## Input contract and rejection

Input is a declared width n, a finite ordered list of arrays of rational pairs,
and a rational threshold. Column i denotes atom i (0 through n-1). The interface
starts AFTER decoding to Lean rationals; it does not parse CSV/bytes or establish
where a row came from. Row order and duplicates are preserved. Outside the schema
the formal embedding extends every row by (0,0); no observation of a physical zero
is inferred. All output formulas use only schema atoms.

The empty table returns empty, with no claimed nonempty hull or certificate.
Otherwise the width pass checks every row against n before any scalar access.
It rejects both short and long rows; input_cell proves a valid access is exactly
the original array element (not a fallback value). For each column, initialize
both ends from the first pair; each remaining row updates two minima and two
maxima. Store the resulting spans once in a vector. Test the lower channels
against 0 and the upper channels against 1. By domain_iff this test succeeds
exactly when ALL source channels are in [0,1]. No invalid value is clamped.
A rectangular nonempty table of width zero is valid.

## Why the box is least, and why the verdict is justified

For every column and arbitrary real pair y, column_bounds/bounds prove:

- y is below the computed lower end iff y is below every row;
- y is above the computed upper end iff y is above every row.

These equivalences follow by folding the defining order laws of min and max,
not by sampling the data in a few examples. Consequently encloses includes all
rows, and least places both ends inside every other coordinatewise enclosing box.
This is minimality among boxes, not equality with the compatible set. The
different extrema need not be attained by a single row. hullBox is constructed
only for a feasible nonempty in-range table. The actual lower/upper numeric
vectors remain available via build and spanAt.

execute_spec covers each returned constructor without a width, range, or box
precondition. On success it packages a least box, containment and DR-0190 Valid
for the *actual* result: either the two original row indices have the required
bit patterns, or the signed formula is true on all rows but not certified by
the box. The infeasible verdict inside the old checker cannot describe a
nonempty accepted table. Bad width, bad value and no rows are distinct outcomes.

## The cost model

R = number of rows; n = number of columns; assume R>0 and valid input below.
K counts low bits at the lower corner plus high bits at the upper corner among
the 2n channel positions; 0 <= K <= 4n. Define M = 4n + R*K (the DR-0190
threshold-comparison count). The reference program scans columns and rows in
full; there is no claim of comparison optimality.

| Stage | Width checks | Logical scalar reads | Rational comparisons |
| --- | ---: | ---: | ---: |
| Width validation | R | 0 | 0 |
| Build and cache min/max | 0 | 2nR | 4n(R-1) |
| Validate cached endpoints | 0 | 4n | 4n |
| Compute witness indices or separator | 0 | M | M |

A scalar read is one logical channel value (a hull input pair counts two).
The seed reads two channels per column; every four-comparison merge adds two
more reads. Domain and pattern checks each charge one value read per comparison.
A width check bundles reading the stored array size and comparing to n.
For output, W=3 for a verdict tag and two row indices; W=2+nodes(phi) for a
separator tag, sign and formula tree, charging one word per syntax node
(including its atom payload); W=1 for an error tag. These are logical output
units, not a wire encoding. A different serialization will have a different cost.

work_ok and total_ok give these exact counts for this implementation. Charging
one unit per table entry in the above resource columns plus W yields

    rational comparisons = 4nR + 4n + RK
    logical scalar reads = 2nR + 8n + RK
    total = R + 6nR + 12n + 2RK + W.

A separator uses at most 2n literal occurrences and at most one unary negation
per literal. total_bound proves total <= R + 14nR + 18n + 3, independently of
the threshold, data and size of the returned syntax tree. Empty input costs one
output unit. A malformed width costs R+1. For bad values after successful width
checks, the total is R+6nR+4n+1; no pattern scan follows. The two rejection
branches have separate work theorems.

This is not total CPU time, rational bit complexity or a claim about disk I/O.
It excludes list/vector bookkeeping, allocation, counters and proof terms. The
cost includes every stage under the stated tariffs, not every machine instruction.

## Concrete checks and reproducibility

TableHullValidation.lean checks missing/extra columns, empty vs zero-width,
both out-of-range directions, duplicates, equality at the threshold, both types
of separating formula, and an explicit hull with absent corners. One-column
rows (0,1),(1,0) at threshold 1/2 give T+ of (not p) OR p. Here K=4,
R=2, W=6: 2 width checks + 20 scalar reads + 20 comparisons + 6 output words
= 48. These executable guards illustrate the separately kernel-checked general
theorems; they are not substitutes for the proofs.

From the repository root:

    python -B scripts/Test-LeanResearchGate.py
    python -B scripts/Verify-LeanResearch.py --jobs 6

Local verification (22 November 2026, Asia/Saigon): all 9 gate controls,
204/204 library modules, 47/47 audit entry points, 49/49 commands passed.
Default lake build completed 3203 jobs under the pinned Lean 4.32.1. The
new TableHullValidation log contains 13 theorem dependency reports and its
13 executable guards passed. Reported dependencies are subsets of propext,
Classical.choice and Quot.sound. No new axiom or native-decision exception.
Receipt: output/lean-research/20261122T110910Z-dd204948/receipt.json
(257 hashed inputs; separate raw command logs).

No changes to published snapshots or unrelated DAG goals. Remaining boundary:
byte-level parsing with normalized rational sizes, parser rejection costs and
bit-complexity proofs; absence of a row does not certify a property.
