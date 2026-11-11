# DR-0156 — Exact Euclidean remainder counts for contact-fraction reduction

11 November 2026. Parent: DR-0155, official commit `8efd977`. Status:
Lean-verified for the explicit reducer and cost unit specified below.

## Claim and model

DR-0155 measures normalized output digits. It does not count the work to
obtain those digits. Here the question is narrower than total bit complexity:
when the allowance and first coordinate are produced from DR-0155's common
denominator, how many remainder operations does a denominator-first Euclidean
reducer perform? Inputs are a natural clock and one Boolean mark. The other
three coordinate fields are fixed at zero. Neither the observation contract
nor any inference about the latent state changes.

`reduceNatFraction a d` reuses the existing executable `euclidCounted d a`,
then divides both input magnitudes by its returned GCD. Its output pair is
proved identical to the absolute numerator and denominator of Lean's reduced
`mkRat a d` whenever d is positive. This hypothesis matters: at d=0,
Lean's `mkRat` represents zero, not a general fraction with denominator zero.
For `contactReduce`, d=2(n+1) is always positive. `contactReduce_fields`
proves both reduced pairs equal the corresponding fields of the *original*
`bitContact` sample, using DR-0155's fraction identity.

## Derivation and edge cases

Count one remainder per nonterminal Euclidean call, including the last one
with zero remainder; charge none when the divisor is already zero. For the
allowance the numerator is 1, costing one remainder. For the unmarked first
coordinate the numerator n+1 divides 2(n+1), costing one more.

For a marked first coordinate let M(n) count its remainders alone. For n≥3
the successive divisions have remainders n, 2, and n mod 2. If n is odd a
fourth division, 2 mod 1, is needed. For n=0,1,2 the generic chain need not
hold and direct reduction gives M(0)=1, M(1)=M(2)=2. Thus:

| Clock | Unmarked: both fields | Marked: both fields |
|---|---:|---:|
| 0 | 2 | 2 |
| 1 or 2 | 2 | 3 |
| Even n≥4 | 2 | 4 |
| Odd n≥3 | 2 | 5 |

A universal four-remainder bound is false: at n=3 the marked coordinate
5/8 has remainders 3,2,1,0; the allowance 1/8 adds one. The upper bound 5
is therefore sharp. Kernel regressions compare both pairs and the counter,
including reduction to the integer 1 and cancellation to 2/3 or 3/5.

## Whole tested prefix and interpretation

`reductionPrefixCost` sums these returned counters once per materialized
sample, not once per possible future clock. By the original scanner's
first-hit specification and `bitContact_floor`, a finite no-hit result at
budget B means precisely that its tested bits were false. Its prefix costs
exactly 2B, including zero when B=0. A first hit at zero-based k means the k
earlier bits were false and the final one is true. Its cost is exactly
2k+1+M(k), independent of unused fuel; for example, the first hit at clock 3
costs 11, not 20. A finite no-hit need not exclude a later contact.

The counter measures **this program's remainder operations**, not a trace
of Lean's native rational library or the total cost of the original scanner.
It excludes the final exact divisions, bit costs of each remainder or division,
input arithmetic, threshold comparisons, allocation and mark generation.
Constant remainder count per sample is compatible with unbounded operand
width and DR-0155's superlinear explicit prefix volume. Costing the actual
digit operations (or a different specialized arithmetic backend) remains open.

## Reproduction

With pinned Lean 4.32.1, from `Nullivance/`:

```text
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean ContactPayloadValidation.lean
lake env lean ReplayEncodingCostValidation.lean
lake env lean Nullivance/RecognitionContactReduction.lean
lake build Nullivance.RecognitionContactReduction
lake env lean ContactReductionValidation.lean
```

All eight exited 0. The default build reported 2166 jobs and the dedicated
target 2117. Audit of all eight public theorems lists only subsets of the
standard `propext`, `Classical.choice`, `Quot.sound`; the two new Lean files
passed the proof-hole/custom-axiom/native-shortcut scan. Logs:
`output/dr0156-contact-reduction-2026-11-11/`. Use `default-build.log` for
the successful default build: the earlier `lake-build.log` is a shell
argument error before Lean ran, not verification evidence.

SHA-256 of verified Lean inputs:

- `Nullivance/RecognitionContactReduction.lean`: `a917b2f277d54f63f653b12729ed7a644b6119ce9de66b16bae59b65cccb1e82`.
- `ContactReductionValidation.lean`: `84c1d295e8775a40a677af2b4841fd6b8e117b26dc106c4630dad1e6e16675f9`.

All 363 inputs in the DR0149-r3 receipt match in C and F; the 18 files
from DR-0150 through DR-0155 are also byte-identical in the two checkouts.
This is a local research extension, not a revision of the publication.
