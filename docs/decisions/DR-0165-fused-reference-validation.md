# DR-0165 — Fused reference comparison preserving invalidity priority

14 November 2026. Parent DR-0164 (83f6cfe).
Locally Lean-checked additive research module, not a new release.

## Open obligation and design

DR-0164 left an online fused reference-comparison implementation and its cost
proof open. Its two-pass checker validates into a recovered mark list, then
compares that list against the independent reference. Can this intermediate
list be removed while preserving all three outcomes on arbitrary inputs?

Inputs remain finite Lean lists: three-field binary rows, reference Booleans,
and an initial binary seed. This is a fused finite-list traversal, not a
network streaming API, resumable protocol, or infinite-stream decision.

FusedReference.run uses the existing SeededImport.step once on each visited
row. A malformed row stops processing. A valid row with a reference head
performs one Boolean comparison and processes the tails. With no reference
head, processing continues to validate the rows, and the result cannot be
matched. Base case checks whether the reference is empty. The combine function
gives invalid priority over mismatch. It never constructs a list of recovered
marks. It still uses recursion and receives both input lists; no constant-space
or compiler/heap optimization claim is made.

## Claim and proof

For every seed, arbitrary finite rows and reference list:

- batch_equiv proves exactly the same verdict as DR-0164.
- invariant proves exactly the same visits, fresh variable-digit constructors
  and incoming-digit reads as DR-0163; it also proves Q <= n Boolean-pair
  comparisons, where n is the input row count.
- With seed=(c+1).bits, matched_iff identifies acceptance with exact encoding
  of the reference at clock c, and invalid_iff identifies invalidity with the
  original full-block checker returning none.

Proof proceeds by input-list induction. finish describes a verdict from the
old optional recovered list. finish_cons proves how prepending one mark
combines with a suffix verdict, including missing reference heads and failure.
The none row-step case stops both algorithms identically; the some case uses
the induction hypothesis and finish_cons. Thus no semantic theorem is used
alone to infer cost equivalence: equality of all three validation counters
is proved in the same induction.

For canonical input with marks bs, canonical_comparisons proves
Q=min(length bs,length ref), regardless of whether their values agree.
Consequently comparison work is NOT generally the batch comparison work,
which short-circuits at the first unequal mark (and does none on invalid data).

## Cost and adversarial analysis

At clock zero, let W sum the three incoming digit-list lengths, and let n be
the number of rows. zero_bound proves B+R+Q <= W+6n for this fused program.
B counts variable-digit constructors, R incoming-digit inspections, and Q
Boolean-head pair comparisons. This is only their unit-weight sum, not full
machine cost. All prior exclusions remain: initial seed, fixed half digits,
list-tag tests, allocations, counter arithmetic, reference acquisition,
trusted-side operations and runtime implementation overhead.

For every k, canonical false blocks of length 2^k-1 with matching references
attain W+6n (sharp). The proof uses the separately proved equality of validation
counters plus the exact comparison count; it does not transfer the bound
merely from verdict equivalence.

Seven kernel regressions cover empty input, excess/missing reference marks,
a matched singleton, late-start carry, and these two counterexamples:

1. A canonical true row disagrees with a false reference head, followed by an
   invalid empty triple. The final verdict is invalid, not mismatch.
   The fused checker has already performed one comparison; batch performed zero.
2. Two canonical true rows against two false reference marks yield mismatch.
   Fused performs two comparisons; batch performs only one.

Thus immediately returning mismatch on the first differing mark would break
the specified verdict semantics. Also, this transformation is not claimed
to be uniformly faster: it removes recovered-mark-list construction but can
perform more comparisons. No empirical speedup or full memory bound is proved.

## Boundaries and next obligations

The independent-reference authenticity limit is unchanged. Fusing computation
cannot certify that a caller-supplied reference originates from the claimed
source. Trusted-clock initialization is required for interpreting a match as
the canonical block at that clock, even though program equivalence holds for
arbitrary seeds. No permanent-absence decision over infinite observations,
general cognition, or change in core logical axioms follows.

Still open: full runtime/memory accounting, authenticated reference acquisition,
and a genuinely resumable, chunked validator with proved state invariants.
A mismatch latch could avoid further mark comparisons while still validating
the suffix, but it requires a separate implementation and cost proof.

## Reproduction and evidence

From Nullivance/ with leanprover/lean4:v4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean ReferenceImportValidation.lean
    lake build Nullivance.RecognitionFusedReference
    lake env lean FusedReferenceValidation.lean

All six commands exited 0. Default and explicit build counts: 2166 and 2125.
The explicit build checks this additive module, which the default root does
not import. Nine public axiom reports contain only subsets of propext,
Classical.choice, Quot.sound. Seven executable examples use kernel decisions.
No sorry/admit, added axiom or native decision shortcut in the new-source scan.
Logs: output/dr0165-fused-reference-2026-11-14/.

SHA-256 (module, audit):

    26f9ef258a9d45079d4352e93abeb46d88196bca16b4e48812cebd1c808db0ff
    a30d9901d5c4ee6a96b5f929329b54bef5168443066cb54029272704347a220d
