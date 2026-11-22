# DR-0192 — From octets to exact observations; what changes under measurement uncertainty?

Parent: DR-0191 (e9a51ba). Separate optional modules; no change to the logic,
the meaning of a sign, the DR-0191 table checker, or a publication snapshot.

## 1. Exact observations: which two bytes support this cell?

Contract, version 1: the caller selects this binary format. The first three
unsigned octets are the number of rows R, the number of atoms n, and a threshold
code q. Exact length must be 3+2Rn. Require q ≤ 100. In row-major order each
cell has a truth byte x followed by a falsity byte y. Interpret them as exact
rationals x/100 and y/100; reject channels outside [0,1] using DR-0191, do not
clamp. This is a finite grid, not a representation for arbitrary rationals.
No magic number, checksum, sender authentication, CSV, or claim of calibration.
Rows and width are independently limited to 255, and may be zero.

Claim and proof: for zero-based row i<R and column j<n, the first offset is
k=3+2(in+j). Since in+j < (i+1)n ≤ Rn, k and k+1 exist. The decoded row has
width n and its j-th pair is exactly the two original octets at those offsets,
scaled by 1/100 (table_shape, payload_offsets, source_cell). No default read
can stand in for a missing payload byte in an accepted file. decoded_iff and
decoded_spec transfer the full DR-0191 specification, including occurrence
indices, the least box and separator semantics. A framing success is not the
same as domain acceptance. Empty tables are not evidence. scalar_size bounds
the absolute normalized numerator by 255 and denominator by 100, even for
invalid channel bytes: normalization divides both by their gcd.

Cost tariff: one unit per source octet inspected, plus DR-0191's logical cost;
on a framing error charge the single error tag instead. Testing array size,
conversion to a rational, and the adapter/OS/printing are not charged.
cost_rejections: short header costs 1 (size test, no octet); wrong length 3
(two header bytes and tag); bad threshold at matching length 4. cost_framed:
exactly |file| + T_0191 on a well-framed buffer, also for domain rejection.
For a valid nonempty table, substitution gives R + 8nR + 12n + 2RK + W + 3,
where K is the number of selected bit tests per row and W the logical output
size (DR-0191). The new addition is decoding; subsequent accesses are to the
decoded table. Bounding the encoded and normalized operands does not count
the bit operations of the Lean runtime. The IO adapter reads the whole file
into memory before these tests: short-circuit cost is NOT a disk-I/O bound.

Example: hex `02 01 32 00 64 64 00`: two rows, one atom, threshold 1/2,
rows (0,1) and (1,0). The returned T+ separator is (not p) OR p: each row
has a channel equal to one, unlike the enclosing box's lower corner. The
tariff is 7+48=55. In `02 01 19 00 64 19 4b`, the threshold is 1/4 and
the witness indices are 0 and 1; their byte pairs begin at offsets 3 and 5.

## 2. Uncertain observations: preserve the alternatives

Model: a row denotes one closed coordinate box of possible real valuations;
every point within that row box is possible. Rows are ALTERNATIVES, so the
compatible set is their union, not an intersection and not a single large box.
This is a separate semantic interpretation. The binary format above does not
encode interval endpoints or turn an exact value into a noisy measurement.

For any family of rows, any propositional formula, any real threshold and any
of the four signs, forcing holds iff the family is nonempty and the relevant
endpoint of every row satisfies the signed formula (forcing_iff). Proof:
each endpoint is possible; within its own row the DR-0187 monotonicity and
sign-specific endpoint theorem give the converse. Thus replacing a row family
by its endpoint valuations preserves all universal signed-formula tests
(all_iff_ends); no claim of equality of sets. If the family is finite, no
interior point has to be enumerated.

More strongly, for any **nonempty** family contained in a given outer box and
a **finite atom list** at one fixed threshold, replacing the family by the
outer box preserves **every** signed formula over those atoms iff (i) the
lower endpoint of some row realizes the outer lower threshold-bit pattern,
and (ii) the upper endpoint of some possibly different row realizes the
outer upper pattern (exact_iff_row_patterns). Proof: DR-0190 gives matching
worlds. On a matching lower world the corresponding row lower endpoint lies
between outer lower and that world; monotonicity sandwiches every literal bit.
Dual argument above. Conversely the two endpoint worlds themselves suffice.
Numeric equality with either outer corner is NOT required. An infinite family
does not thereby become a finite search procedure.

Counterchecks (ObservationImportValidation): [0.49,0.51] on truth at threshold
0.50 forces neither T+ p nor T- p. For a more diagnostic example take two
alternative rows with (truth,falsity) ranges [0,.25]×[.75,1] and
[.75,1]×[0,.25]. In either row max(truth,falsity) ≥ .75; thus T+ of
p OR not p is forced at .50 although the enclosing square does not certify it.
The latter failure is a loss of correlation, not evidence that the formula is
false. These are mathematical examples; correlations *within* one row, such
as a prescribed diagonal, are not generally preserved by the rectangular
assumption. The source, accuracy, and completeness of measurements remain
external hypotheses.

## Reproduce

From the repository root:

    python -B scripts/Test-LeanResearchGate.py
    python -B scripts/Verify-LeanResearch.py --jobs 6
    python -B scripts/Test-ObservationFile.py

The last command writes three temporary binary fixtures, invokes the real
Lean file reader, checks exit codes and outputs, and removes the fixtures.
For one's own file, from Nullivance/: `lake env lean --run ReadObservationBytes.lean FILE`.
Use the matching raw gate receipt for command hashes, logs and exact inputs.

Local result (2026-11-22): pinned Lean 4.32.1; 9 gate controls passed,
206/206 library modules reached by the default build (3205 build jobs),
49/49 top-level Lean checks passed, 51/51 commands exited zero, 261 hashed
inputs unchanged. ObservationImportValidation checks 10 executable guards
and prints 14 theorem dependency lists: only propext, Classical.choice and
Quot.sound, no new or native axiom. Earlier direct compilation exposed a
failed proof tactic and missing noncomputable annotations for real-valued
examples; both were repaired before this full run. The grid-size proof uses
the normalization-by-gcd identities, not a native decision oracle.

Evidence directory: output/lean-research/20261122T113758Z-854a7896/.
Receipt SHA-256: 86f681ec8d890192201cc888824ffb5c39efea832776b2080aa470f17a8b06a8.
The supplementary file-smoke.log is outside the gate receipt; its SHA-256 is
0c73fd022aa5d9afc7827b1c51d6f7c749f3614f3cd74f2036555e8e2dd9b9cc.
All three file tests passed, with costs 55, 48 and 3 respectively.

Next research obligation: checked interval-row import, with original row and
endpoint provenance and a costed witness or separating formula. If successive
measurements constrain a single state, specify that protocol separately;
do not reuse the union-of-alternatives theorem as an intersection theorem.
