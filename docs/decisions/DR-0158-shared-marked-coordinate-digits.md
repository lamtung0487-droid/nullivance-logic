# DR-0158 — Shared digits for the reduced marked coordinate

11 November 2026. Parent: DR-0157 (`09115ef`). Lean-verified within the
persistent binary-list model. This is a separate module; no change to the
encoder specification, scanner, latent state, or axioms is required.

## Question and result

DR-0157 generated only the allowance denominator. Can the same pass emit the
two canonical magnitude lists of the first observation coordinate without a
second carry chain, a GCD or additional digit construction? Yes, for the
specific rational encoding `bitContact` and a supplied canonical seed.

Let s=n+1 be the positive seed at clock n. A step of DR-0157 already constructs
the digits of d=2s and u=s+1 (the next seed). Unmarked, the first coordinate
is the fixed fraction 1/2. Marked, its original common-denominator form is
u/d. Its greatest common divisor is gcd(2,u): subtract 2s from 2u, using
u dividing 2u. Therefore the normalized digits can be selected as follows:

| Mark | Low bit of u | Numerator | Denominator |
|---|---|---|---|
| false | either | fixed digits of 1 | fixed digits of 2 |
| true | one | u | d |
| true | zero | tail of u (u/2) | s |

Taking the tail divides this positive even integer by two in the chosen
least-significant-digit-first representation. There is no search for a common
factor in the executable selection. Equality is with the **actual reduced
numerator and denominator** of the rational observation, not merely a
numerically equivalent fraction. At n=0 a marked output is 1/1, not 2/2;
at n=1 it is 3/4; at n=2 it is 2/3, not 4/6. These cases will detect dropping
a digit on the wrong branch.

## Whole-run proof and cost boundary

`markedDigitRun_observations` proves the ordered rows agree with all three
variable magnitude fields of the original observations at c through c+t-1.
The other fields (allowance numerator 1 and three zero coordinates) need not
be emitted by this interface. Assumptions: seed digits equal the canonical
digits of c+1, supplied half equals the canonical pair for 1/2, and the
mark function supplies the same bits as the source. Zero fuel emits no rows.

The instrumented run explicitly computes one increment and one new head
for the doubled seed per row. The selector only returns existing lists or
a tail. `markedDigitRun_account` proves equality of the final seed and the
counter with DR-0157 by induction on this new program, independently of
which marks occur. Hence from c=0 at most 3t digit heads are constructed,
with equality for all t=2^k-1, even if every sample is marked. This is not
a bound of three per individual sample: the one-sample regression from
seed 7 costs five. The final advance is charged in both implementations.

The metric counts fresh integer digit heads, not all execution steps.
Creating a row, selecting a branch, reading the mark, clock arithmetic,
the outer list spine, initial seed and constant setup, copying or serializing
an unshared result, and rational threshold comparisons are outside it.
The bound does not establish elapsed time, measured allocation, or recognition
of additional hidden states. Digit-level comparison of observations and the
cost of an end-to-end consumer remain open.

## Reproduction

In `Nullivance/` with the pinned Lean 4.32.1, all eight commands exited 0:

```text
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean ContactReductionValidation.lean
lake env lean AllowanceDigitsValidation.lean
lake env lean Nullivance/RecognitionMarkedDigits.lean
lake build Nullivance.RecognitionMarkedDigits
lake env lean MarkedDigitsValidation.lean
```

Default/dedicated builds: 2166/2119 jobs. The seven theorem audits use only
subsets of propext, Classical.choice and Quot.sound. New-source scan: no proof
placeholders, custom axioms or native decision bridge. Logs:
`output/dr0158-marked-digits-2026-11-11/`. Verified SHA-256:

- `Nullivance/RecognitionMarkedDigits.lean`: `7fda9dbb4818c4b6a8115080dfaa8647d6bd5464219820dc60503a6f1e5a0e85`.
- `MarkedDigitsValidation.lean`: `f5a898172ba18594903aa69f5708da972d330e39c570d8cd470e5cab0d85cf6d`.

The 363 DR0149-r3 inputs match the published receipt in both checkouts. All
24 milestone files from DR-0150 through DR-0157 match byte for byte.
