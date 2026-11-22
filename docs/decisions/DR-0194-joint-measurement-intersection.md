# DR-0194 — One state measured repeatedly: exact intersection or a two-row byte certificate

Parent: DR-0193 (f3bebc5). This is a separate protocol and reader. It does
not alter the interpretation of the DR-0193 union-of-alternatives reader.

## Claim and hypotheses

Given a fixed state measured by R rows of closed coordinate intervals, find
the entire compatible domain, or certify inconsistency. Assume all rows refer
to the same state and atom schema, every interval is a hard bound, and there
are no further dependencies between coordinates. This is not a statistical
estimator or a proof that an instrument satisfies those assumptions.

Select the joint reader explicitly. Reuse the DR-0193 format: header R,n,q;
all R lower rows, then all R upper rows; two channel octets per atom (truth
then falsity), in hundredths. Enforce exact file length 3+4Rn and q≤100;
the threshold is retained for format compatibility and does not enter the
geometric intersection. A schema state assigns a real number to each of the
d=2n declared coordinates. Values between grid points are included. Data
outside these coordinates are not inferred.

## Algorithm and proof

1. Check framing and scan every local bound pair (a,b), requiring a≤b≤100.
   A malformed row is not a contradiction between two well-formed measurements.
   The invalid-row result takes precedence over any possible inter-row clash.
2. For each coordinate, take the maximum L of reported lower bounds and the
   minimum U of reported upper bounds, retaining the original row supplying
   each extremum (strict updates keep the earlier tie). ext_spec establishes
   both source identities and all domination inequalities by induction on
   the rows. The actual metered fold is equivalent (measured_spec, cache_spec).
3. If every L≤U, return the ordered list of closed intervals [L/100,U/100].
   coordinate_exact and run_spec show both implications for every real
   state: it belongs to the output **iff** it satisfies every input row and
   the unit-domain constraint. The vector of lower endpoints is a witness
   of nonemptiness. If there are no rows the intersection is the full
   ambient cube on the declared atoms; this means *no restriction*, not
   affirmative measurement evidence. With zero atoms it is the empty vector
   of constraints. Touching endpoints give a singleton, not a conflict.
4. Otherwise return the first conflicting coordinate (in wire order), its
   atom and channel, the two original row indices i,j, their byte positions,
   and the original codes L>U. For c=2*atom+channel the low address is
   3+2ni+c; the high address is 3+2n(R+j)+c (all zero-based). Genuine checks
   in-bounds access to the actual bytes, not fallback values. The two rows
   are distinct: the same row cannot have inverted endpoints after local
   validation. No real coordinate can satisfy L/100≤x≤U/100 (pair_alone);
   hence these two rows alone refute compatibility, regardless of any other
   rows. Each row individually is a nonempty box. No uniqueness of a conflicting
   pair and no claim that every kind of measurement model has a two-row core.

run_spec covers **every** result of the public reader, including all four
input rejections. The feasible and conflict branches are mutually exclusive;
together they decide existence of a common real state for well-formed data.

## Cost

Reference tariff: one per source octet read, one per scalar order comparison,
one per logical output word. Header size/length arithmetic, indices, list and
array bookkeeping, constructing the counters, allocation, serialization/printing
and OS I/O are excluded. Validation reads two octets and makes two comparisons
per row-coordinate. The cached extrema fold reads two octets at the seed and
two octets plus two comparisons per subsequent row. The final full scan
checks L≤U once per coordinate, even if it finds a clash. A nine-word conflict
is one tag plus eight fields. A feasible result uses 1+2d words.

For a well-formed in-memory input the exact cost from framed_run is:

    3 + 4Rd + 2Rd + 2 max(R-1,0)d + d + W.

For R>0 this is 3+(8R-1)d+W, linear in table size. At R=0 it is
3+d+(1+2d). A well-framed file with any invalid row costs 4+4Rd; a short
header, length mismatch, and out-of-range threshold cost respectively 1, 3,
and 4. A malformed file is NOT reported as a feasible region or a conflicting
pair. These are implementation-specific logical counts, not optimality or
wall-clock claims. The CLI reads the entire file before validation.

## Refutation tests and replay

For one atom, rows with truth intervals [.20,.40] and [.60,.80] and falsity
[0,1] give L=.60 from row 1 (byte 5), U=.40 from row 0 (byte 7): impossible,
42 units. Change the second lower truth endpoint to .40: .40 is feasible.
The audit also tests duplicates, reversed row provenance, failure on the
second atom's falsity channel, domain errors, empty headers, surplus bytes,
zero rows, zero columns, and contact. The file smoke test constructs files
independently, enumerates the 101 possible grid values per coordinate as
a regression oracle, and checks both cited offsets and bytes on conflict.
That test is not the proof for intermediate real values.

From the repository root:

    python -B scripts/Test-LeanResearchGate.py
    python -B scripts/Verify-LeanResearch.py --jobs 6
    python -B scripts/Test-JointMeasurements.py

From Nullivance/: `lake env lean --run ReadJointMeasurements.lean FILE`.
Exit 0 = feasible, 1 = certified clash, 2 = rejected format/invalid row or
usage (operating-system read errors are not mathematical verdicts).

Local verification (22 November 2026): Lean 4.32.1, 9 gate controls passed;
211/211 library modules covered by the default build (3210 jobs),
53/53 top-level Lean checks and 55/55 gate commands passed; 270 inputs
stable. JointMeasurementValidation contains 14 executable guards and 11
dependency reports. Dependencies reported for these theorems are subsets of
propext, Classical.choice and Quot.sound, without a native-decision exception.
The independent file test passed all four fixtures: contact (38 units),
second-atom falsity conflict (72), no rows with two atoms (16), invalid row
(12). Gate receipt: output/lean-research/20261122T120209Z-a7fd9d40/receipt.json,
SHA-256 703194a2fbf06fcfcac4f66bc87cea77ffa4f679e0d72574f65f4d1479b880f2.
Supplementary joint-file-smoke.log (outside receipt, same directory):
9b2bfea2a5b11cb331dfbb1581fd07edd2473efef209d5ddc0b8b228af5e240b.

Next boundary: adding rows incrementally with immutable occurrence references;
an index into the upper plane of one complete file is not automatically the
same byte offset after appending rows. Drift of the hidden state, soft errors
and nonrectangular constraints require separate specifications.
