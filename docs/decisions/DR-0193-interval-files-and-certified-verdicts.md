# DR-0193 — Interval files with source-row witnesses or a separating formula

Parent: DR-0192 (537625e). This extends the research tree without changing any
core definition, published artifact or DR-0192 exact-file reader.

**Question.** If each possible observation is a row of channel intervals, can
we replace the union of all compatible valuations by its least enclosing box
without losing any signed propositional conclusion at a fixed threshold?
The answer depends on the file. The program decides this and returns evidence
for its answer. It does not decide the truth of an unspecified formula.

## Input, failure, and provenance

The caller explicitly selects the interval reader. Unsigned byte header R,n,q:
number of rows, number of atoms, threshold in hundredths (q ≤ 100). The
payload consists of **all R lower rows first**, then all R upper rows in the
same order. Each row contains n pairs (truth, falsity) in atom order. The
length is exactly 3+4Rn. Each accepted channel byte is at most 100 and denotes
that value divided by 100 exactly. For row i and atom j the lower pair begins
at 3+2(in+j), the upper at 3+2((R+i)n+j). source_endpoint proves the actual
array accesses are in bounds and decode to the original occurrences on either
plane, not to default values. Coordinates outside the schema extend by zero;
this is a representation convention, not an additional measurement.

The check order is short header, length, threshold, then both lower ≤ upper
comparisons in every cell, then DR-0191 domain and hull checking on the 2R
endpoints. Do not swap inverted limits, clip a byte, pad missing bytes, or
discard individual illegal rows. Mixed defects have this precedence (e.g.
inversion is reported even when another channel is out of range). Empty input
*file* and zero-row framed *table* are distinct. A nonempty family at width
zero is legal. accepts_iff proves **both** directions: a checked answer is
returned exactly for a framed file with R>0, no inversion and all channels
in [0,100] before scaling; order_iff and good_iff justify the two validations.

## Why the output is about the original intervals

A row describes a closed coordinate box; every point in that row is feasible.
The rows describe alternative states, not repeated measurements of one shared
state. Under that contract, checked_spec constructs the actual row boxes from
the source and proves containment and leastness of the reported abstraction
among all enclosing coordinate boxes. The hull is constructed internally; the
user does not supply a trusted outer box. Each of its bounds is determined by
the endpoints. A box enclosing all endpoints encloses every intermediate point
by transitivity; conversely each endpoint is a world of its own row.

For a witness answer (i,j), the lower endpoint of ORIGINAL row i has the
threshold-bit pattern of the outer lower corner, and the upper endpoint of
ORIGINAL row j that of the outer upper corner. Both indices are in range.
DR-0192's exact_iff_row_patterns then gives equivalence for every signed
formula over the schema. Proof detail: flattening may locate a match on the
other plane. The code maps k to k if k<R and to k-R otherwise. Merely changing
the index would not prove the result. On a lower match, the row's lower
endpoint is between outer lower and the matched endpoint; on an upper match
the dual sandwich holds. Monotonicity of each literal preserves every bit
in question. This works for duplicates as well as distinct rows.

For a separator (s,p), the actual signed formula uses only schema atoms,
is forced on the **nonempty union of row boxes** but is not certified by
the outer box. Universal truth on endpoint rows extends to the entire union
by DR-0192's all_iff_ends. Thus the abstraction genuinely loses this
conclusion, not merely the ability of a particular heuristic to derive it.
No checked verdict can be 'infeasible'. These are formal results about the
model; there is no attestation of the file's author, sensor accuracy or
feasibility of every point of a real measurement interval.

## Cost and falsification checks

Reference implementation deliberately validates in a full pass before
decoding the endpoints in another pass. order_cost counts 2Rn order
comparisons. Each is charged two input-octet reads and one comparison.
framed_run proves that the tariff for a noninverted framed file is
|file| + 6Rn + T_0191(2R endpoint rows), including the final output once.
Normalized indices occupy the same two logical output words as the flattened
indices; index arithmetic, allocations, loop control, rational normalization,
file-system I/O and printing are not charged. It is not a minimum-cost claim.

For legal files, substituting DR-0191's exact count gives
3 + 2R + 22Rn + 12n + 4RK + W, where K ≤ 4n is determined by the selected
lower/upper threshold literals, and W is the DR-0191 logical output size.
legal_bound proves a data-independent bound 2R + 38Rn + 18n + 6. For an
inverted framed file the cost is 4+6Rn (three header reads, full order scan,
one error tag; no hull build). A framing defect costs respectively 1, 3 or 4
in the in-memory tariff. The CLI reads the file into memory first, so size
rejection does not bound OS resource use.

Two one-atom rows with lower pairs (0,.75),(.75,0) and upper pairs
(.25,1),(1,.25), threshold .50: T+ of (not p) OR p holds throughout both
rectangles, but the outer (0,0) violates it. File bytes in hex:
`02 01 32 00 4b 4b 00 19 64 64 19`. Cost = 11 source bytes + 12
order-scan units + 78 endpoint-table units = 101. Conversely a single
[.49,.51] truth interval receives exactRows 0 0: its hull is exact, NOT an
assertion of T+ or T- for that atom. A distinct-row regression requires high
endpoint index 3 of the flattened data to be reported as original row 1.

## Reproduction

From the repo root:

    python -B scripts/Test-LeanResearchGate.py
    python -B scripts/Verify-LeanResearch.py --jobs 6
    python -B scripts/Test-IntervalFile.py

From Nullivance/, use `lake env lean --run ReadIntervalBytes.lean FILE`.
The supplementary script uses actual temporary files, checks verdicts and exit
codes (including an inversion only at the second atom), and removes its own fixtures.

Local verification, 22 November 2026: Lean 4.32.1; 9/9 gate controls,
209/209 library modules reachable, 3208 default build jobs, 51/51 top-level
checks passed, 53/53 commands successful, 266 source/config inputs stable.
IntervalWireValidation contains 14 executable guards and 10 theorem dependency
reports, limited to propext, Classical.choice and Quot.sound. No new axiom
or native-decision exception. Four additional real-file fixtures passed:
distinct witnesses (98 units), separator (101), inversion (16),
out-of-domain (32). These costs apply to the respective fixture sizes.
Receipt: output/lean-research/20261122T115300Z-c4e0d137/receipt.json;
SHA-256 56fdeb3ab3783188497ad2e9a7a65f8d13202eef57c83f71be34984ee2582c51.
Supplementary interval-file-smoke.log in the same directory (outside the
gate receipt): dae20a88df138c8114a464a5a4e9a3906db541937c419861030e3995eab83235.

Next separate question: if rows are successive constraints on **one** state,
when is their intersection feasible, and can a contradiction be traced to
specific input rows/channels? The union-of-alternatives result is not an
answer for that different observation protocol.
