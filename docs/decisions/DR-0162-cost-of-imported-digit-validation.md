# DR-0162 — Sharp incoming-digit cost of full contact-block validation

14 November 2026. Parent: DR-0161 (3d07b67). Additive research module;
the data model, reference checker and source-comparison contract are unchanged.

## Question and answer

For an arbitrary finite input of n three-field digit rows, let W be the sum
of the lengths of the three supplied bit lists over all rows. Can validation
retain DR-0161's result, with a proved bound even on malformed inputs? Yes:
the instrumented checker returns exactly the same option of marks and
inspects at most W + 2n incoming digits. This bound is attained at every
starting clock and every block length on the canonical all-unmarked block.
This is sharpness for this implementation, not a lower bound on all decoders.

## Model and proof

A charge is one incoming digit inspected by the mark reader or compared with
a trusted digit. Repeated inspections count again. List-tag tests, trusted
digits, clock arithmetic, generation of expected rows, memory allocation,
transport and comparison with a separate source are not charged. Inputs
are finite Lean lists, not files; the clock is supplied independently.

The executable comparator stops at the first unequal Boolean or list-tag
mismatch. Induction on the first list proves its Boolean equals structural
equality, and its charge is at most that list's length. Identical lists cost
exactly their length. The ordered three-field test applies these facts in
sequence, never charging a later field after rejection. Adding the original
low-bit nomination gives a per-row budget of its actual nomination reads
plus its width. Induction on rows gives equality of the decoded result to
DR-0161 and an upper bound by the sum of the budgets. Invalid heads stop
without testing their suffix. On canonical input all comparisons succeed,
so the budget is an equality. Each false canonical row incurs two
nomination reads; hence the all-unmarked family attains W + 2n.
Key declarations: block_spec, block_canonical, block_linear, allFalse_sharp.

The kernel regressions distinguish a zero-digit rejection from zero runtime,
a mismatch in the second digit from a list-length mismatch, and a false mark
from a malformed row. At clock zero one valid false row costs seven reads
(five supplied digits plus two nomination reads), refuting a two-reads-per-row
validation bound. A valid positive row followed by a malformed empty triple
is rejected; validation does not stop at the first positive. Equivalence
preserves DR-0161's conclusions but adds no authentication claim. End-to-end
bit or machine cost, including generating the expected rows, remains open.

## Reproduction

From Nullivance/ with the pinned Lean 4.32.1 run:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean DigitRowContractValidation.lean
    lake build Nullivance.RecognitionDigitImportCost
    lake env lean DigitImportCostValidation.lean

All six commands exited 0; default and explicit builds reported 2166 and
2122 jobs respectively. The explicit build is required: the standalone
module is not imported by the default root. Ten public axiom reports contain
only subsets of propext, Classical.choice, Quot.sound; five regression checks
use kernel decisions. No proof placeholders or added axioms in the new files.
Logs: output/dr0162-import-cost-2026-11-14/. SHA-256 (module then audit):

    0d53e04ae77c67027abc241a96d79c7d6339cd4e567212576bb2e529aff9ae4d
    0227184343d632d2ac1d68015957e072f090e98dd16ca0d5c914eb51e9bd5306
