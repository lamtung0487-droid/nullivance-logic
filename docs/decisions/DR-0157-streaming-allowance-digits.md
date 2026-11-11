# DR-0157 — Amortized binary construction of the allowance denominator stream

11 November 2026. Parent milestone: DR-0156 (`0bb6650`). Status: Lean-checked
for the specialized digit program and cost metric below.

## Claim card

DR-0156 left digit work and specialized arithmetic backends open. We isolate
one observable field: the denominator of the reduced rational allowance in
`bitContact bits n`. By DR-0155 it is exactly 2(n+1), independent of the
Boolean mark. Can its canonical digits be built over a stream without rebuilding
every digit of each integer? The clock may be any natural and the prefix length
any finite natural. No latent state, sensor, or correctness of an externally
supplied seed is inferred: at starting clock c the seed must be the canonical
little-endian digits of c+1. Initialization of that seed is outside the count.

## Program, observable and counter

The seed stores the least significant digit first; zero has empty digits.
`allowanceInc` copies a run of leading (least significant) ones as zeros,
then either changes the first zero into one and returns the existing tail,
or creates a leading one on overflow. `allowanceInc_bits` proves that on
canonical input its result equals Lean's canonical digits of the successor.

`allowanceDigitRun` prepends one zero digit to the positive seed to emit its
double, advances the seed, and repeats. It also returns the next seed after
the final emission; zero budget emits nothing and does not advance. The
observation theorem proves equality of the *whole ordered list of digits*
with the actual normalized allowance denominators of the original observations
at c,...,c+t-1, and identifies the returned seed as the digits of c+t+1.
This is not an algorithm for the four other coordinates, including the marked
first coordinate. It does not strengthen what the underlying observations
can establish about a hidden state.

The count charges each new Boolean-list digit head in increment and doubling
once; returning an existing tail does not copy its elements. Outer list nodes,
the input seed, tuple management, instrumenting the counter itself, and
serializing or traversing each completed output are excluded. This is a
persistent-list source-level model, not a heap-allocation or CPU measurement.

## Exact balance and counterexample

Let P(x) be the number of ones in the seed x. One increment satisfies

    new digit heads + P(next) = 2 + P(x).

This follows by induction: seeing zero or the end creates one digit and adds
one one-bit; propagating through a one constructs a zero and removes one
one-bit. Each emission costs one additional digit head for doubling. The
telescoped identity, proved by induction on t, is therefore

    full run count + P(final seed) = 3t + P(initial seed).

At clock zero the initial seed is 1 and the final seed is positive, so the
count is at most 3t. At every length t=2^k-1 the final seed has exactly one
one-bit; equality holds. The c=0 bound must not be read as a per-sample bound
from every starting state. Incrementing the canonical digits of 2^k-1 alone
costs k+1 new heads; emitting its double as well costs k+2. For example,
starting with seed 7 costs 5 for one sample. The kernel regressions also check
zero fuel and the emitted digits of 2,4,6, returned seed 4, and total cost 9.

DR-0155 measured the digits present when fields are written out separately.
Here an output can reuse existing tails. The results are compatible: a bound
on newly constructed digit heads is not a bound on bytes in an unshared file.
Remaining work includes digit-level generation of the marked coordinate,
rational comparison and end-to-end cost; no new empirical claim is made.

## Reproduction

From `Nullivance/`, using the pinned Lean 4.32.1, all eight commands exited 0:

```text
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean ContactPayloadValidation.lean
lake env lean ContactReductionValidation.lean
lake env lean Nullivance/RecognitionAllowanceDigits.lean
lake build Nullivance.RecognitionAllowanceDigits
lake env lean AllowanceDigitsValidation.lean
```

The default and dedicated builds reported 2166 and 2117 jobs respectively.
The nine public theorem audits report only subsets of propext, Classical.choice
and Quot.sound; the concrete regression has no axiom dependencies. The two new
Lean files passed the proof-hole/custom-axiom/native-shortcut scan. Logs:
`output/dr0157-allowance-digits-2026-11-11/`. Verified source SHA-256:

- `Nullivance/RecognitionAllowanceDigits.lean`: `a9496568281815ee5260ad1d20b3427d9344d03dee9a508aacb30426d59fda83`.
- `AllowanceDigitsValidation.lean`: `a0c18a6220f559246064d9e56484c26b7d3f4ba280f9d8cecf19a84ce9b55098`.

All 363 published inputs match the DR0149-r3 receipt in both checkouts, and
the 21 post-publication files through DR-0156 match byte for byte. This
standalone module does not modify the published inputs or earlier semantics.
