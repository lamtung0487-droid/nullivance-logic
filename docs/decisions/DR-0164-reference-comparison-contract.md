# DR-0164 — Reference comparison after exact imported-block validation

14 November 2026. Parent DR-0163 (e4c26a6).
Locally Lean-checked extension, not a release; existing semantics unchanged.

## Obligation and inputs

DR-0163 explicitly excluded comparing recovered marks with an independently
supplied original-source projection. Here that finite comparison is implemented
and counted. Input: arbitrary finite three-field digit rows xs, a finite
reference list ref, and a binary seed. Correctness requires seed=(c+1).bits
for the independently specified initial clock c. Reference acquisition and
authenticity are not postulated by the checker and remain outside its guarantee.

ReferenceImport.check executes SeededImport.run once, retaining its full
validation result. It then compares the recovered list to ref using DR-0162's
short-circuit Boolean-list comparator. An invalid block is not compared to ref.
The finite verdicts invalid/mismatch/matched are protocol outcomes, not the
four truth/falsity values or a new recognition semantics.

## Exact contracts and proof

The following are universal theorems, not conclusions from the examples:

- invalid_iff: invalid iff DR-0161's full-block checker returns none.
- mismatch_iff: mismatch iff xs encodes some bs at c and bs differs from ref.
- matched_iff: matched iff xs equals the complete encoding of ref at c.
- source_iff: for ref=(range' c n).map bits, matched iff xs is exactly
  the n original digit rows at consecutive indices c through c+n-1.
- validation_preserved: all underlying generation and read counters are
  unchanged by the wrapper.

Proof: split the validated option. In the failure case the verdict is invalid.
In the success case, DR-0162's comparator result is decide(bs=ref), and
DR-0163's accepts identifies the input with the entire canonical encoding
of bs. These equivalences include empty inputs, lengths, positions and all
three fields. Validation occurs before comparison, so even a differing first
mark does not suppress inspection of a malformed suffix.

The program is executable over finite lists. There is no unbounded search,
new oracle, custom axiom or change to the original encoder.

## Cost model and sharpness

A new counter Q counts Boolean-head pair comparisons: one operation compares
one decoded mark with one reference mark. This is not the count of two reads.
List-tag tests (including length mismatches) remain uncharged.

comparisons_bound proves Q <= n, where n=xs.length, for arbitrary reference
length and arbitrary input, provided the initial seed is canonical. An invalid
input gives Q=0. On successful validation, the decoded length is n by the
encoding theorem, and DR-0162 bounds comparisons by the left-list length.
matched_comparisons proves Q=n whenever matched is returned.

Starting at clock zero, let W be the sum of lengths of all three incoming
digit lists. zero_bound proves the unit-weight sum B+R+Q <= W+6n, where
B and R retain DR-0163's variable-digit-constructor and incoming-read metrics.
For each k, n=2^k-1 canonical false rows compared with n false reference
marks attain this sum exactly (sharp). This combines simultaneous sharpness
from DR-0163 with Q=n; it is not a lower bound on all possible algorithms.

The sum is not full machine time or bit complexity. It excludes obtaining
the reference, initial seed, fixed half digits, list tags, allocation and
counter arithmetic, and all other exclusions of DR-0163. It establishes
no bound on external source acquisition, no measured performance claim.

## Counterexamples and limits

matched_not_authentication proves at every c that a canonical true row matched
to [true] is accepted, although it differs from an all-false source row.
Consequently matching a supplied reference is not proving that reference's
origin, authorship, physical validity or freshness. If an attacker controls
both rows and ref, the theorem still establishes equality, not authentication.

Six kernel regressions cover two empty lists; an empty block with a nonempty
reference (mismatch with Q=0); a valid but differing mark (Q=1); a missing
reference mark; a valid positive row followed by malformed data (invalid,
Q=0); and the one-false-row sharp total cost 11. Missing or extra reference
entries are rejected, not silently truncated.

Open: authenticating or acquiring an independent reference, complete runtime
cost, and an online fused source-comparison implementation with its own cost
proof. This milestone does not solve infinite-stream absence or general cognition.

## Reproduction

From Nullivance/ using pinned Lean 4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean SeededImportValidation.lean
    lake build Nullivance.RecognitionReferenceImport
    lake env lean ReferenceImportValidation.lean

All six exited 0. Default/explicit build counts: 2166/2124 jobs.
The explicit module build is required because the default root does not import
this standalone extension. Ten public axiom audits use only subsets of
propext, Classical.choice and Quot.sound; six examples use kernel decisions.
New-source scan: no sorry/admit, added axiom or native decision shortcut.
Logs: output/dr0164-reference-import-2026-11-14/.

SHA-256 (module, audit):

    4830b126ab0ecef580ddb8bb0ebaac8fed6be39dc78a182a6e5939b44f886fe6
    ac4e31e0566c072daa8ac6b1ea6fddfee7388d2205ae0ddc32a5c255de3142c4
