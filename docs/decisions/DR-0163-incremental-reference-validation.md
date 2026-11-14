# DR-0163 — Incremental reference generation during imported-block validation

14 November 2026. Parent DR-0162 (a3f541e).
Status: locally Lean-checked research extension; not a new release.
No previous definition, axiom, published file or checker is modified.

## Claim card and algorithm

Question: can the reference digits excluded from DR-0162's incoming-read
metric be generated incrementally, without weakening validation of arbitrary
input? Observation: a finite list of three-field binary rows, with a trusted
initial clock. Hidden source marks are not supplied. Hypothesis for semantic
correctness: the initial seed equals (clock+1).bits.

SeededImport.step nominates a mark only from the incoming denominator digits.
It increments the retained binary seed once, creates one doubled-denominator
head, selects canonical coordinate digits, and compares all three fields with
DR-0162's executable comparator. Failure still incurs the current step's
generation charge. SeededImport.run advances with that successor seed only
after a successful row; it stops at the first malformed row. Positive marks
do not stop validation. It neither rebuilds a natural clock in each step nor
consults an original-source oracle.

The initial seed and fixed half literal are outside the constructor metric.
The latter may be implemented as a shared constant, but no compiler-allocation
claim is needed for the counted definition.

## Statements and mathematical proof

For any clock c and arbitrary finite rows xs, reference proves the pair
(answer, incoming reads) equals DR-0162's block c xs when initialized at
(c+1).bits. This proves cost equivalence, not just output equivalence.
Its proof uses the definitional step equality and allowanceInc_bits to
maintain the seed invariant, then induction on the input.
Combined with DR-0161, accepts gives, for every bs:

    run((c+1).bits,xs).answer = some bs iff xs = encodeContactBlock(c,bs).

For any seed, even one lacking the semantic invariant, work proves that the
visited count v is at most the input length n, and the fresh variable-digit
constructor charge is exactly allowanceDigitRun(seed,v)'s charge. Induction
distinguishes rejecting the head (v=1) from recursing into the suffix.
DR-0157's potential identity therefore applies to the actual visited prefix.

For the canonical clock-zero seed [true], zero_bound proves:

- generated variable-digit constructors B <= 3v;
- incoming-digit inspections R <= W + 2n;
- B + R <= W + 5n,

where W is the sum of lengths of the three input digit lists. The units B
and R are kept separate; the last inequality is only their unit-weight sum.
For every k, the all-false canonical block of n=2^k-1 rows attains the last
bound exactly (sharp). All rows are visited, the generation bound is sharp
by DR-0157, and the reads bound is sharp by DR-0162. This is a worst-case
family for this algorithm, not an information-theoretic lower bound.

## Counterexamples, scope and limits

A single valid row at clock 6 starts with binary seed 7 and costs five new
variable-digit heads for one visit: the naive arbitrary-clock 3v bound fails.
seed_bound instead proves B <= 3v + allowanceOnes(seed). This term does not
charge the separate acquisition/construction of that initial seed.

Six kernel regressions cover empty input; malformed first row with untouched
suffix; a positive valid row followed by an invalid one; valid false; the
late-start carry counterexample; and the three-row sharp generation cost.
For a malformed empty triple at clock zero, R=0 but B=3: zero incoming-digit
reads does not mean zero work.

The construction count includes binary-increment heads and the doubled head,
including the successor for the last visited row. It excludes constant-half
digits, initial seed, list-tag tests, pairs/records/outer spines, comparison
of trusted digit heads, allocation mechanics, integer counter arithmetic,
transport, and original-source acquisition/comparison. There is no claim of
complete machine time, heap use, full bit complexity, or a measured speedup.
Those end-to-end implementation costs remain open. The original-source
provenance limit of DR-0161 remains: canonical membership is not authentication.
This finite validator does not decide permanent absence on an infinite stream.

## Reproduction and evidence

Run from Nullivance/ with leanprover/lean4:v4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean DigitImportCostValidation.lean
    lake build Nullivance.RecognitionSeededImport
    lake env lean SeededImportValidation.lean

All six exited 0. Default/explicit builds report 2166/2123 jobs respectively.
The explicit module build is necessary: this additive file is not imported
by the default root. Nine public axiom reports use only subsets of propext,
Classical.choice and Quot.sound. Six executable examples use kernel decisions.
The new-source scan found no sorry, admit, added axiom or native decision shortcut.
Logs: output/dr0163-seeded-import-2026-11-14/.

SHA-256, module followed by audit:

    4a755b5b740386c35fe877c0f6cdd2bc600876042317ee02ee5c23b4180d32a9
    c35cc70f882b3059f0d007bab9c10019818dcdac4f020d612db857a1ce190178
