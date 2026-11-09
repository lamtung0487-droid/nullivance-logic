# DR-0150 — Checked orbit recurrence and transient contact cutoff

2026-11-09. Research checkout base: `9219099`. The existing publication inputs
were synchronized with the separately published DR0149-r3 milestone `3933c59`.
This is a subsequent research module, not a replacement of that archive.

## Claim card

- Question: can the tail/cycle premise left open by DR-0149 be checked from an
  explicitly supplied deterministic generator rather than inferred from samples?
- Input: a `ContactGenerator S`, decidable whole-state equality, a proposed tail
  length a and loop length p. Neither `Fintype S` nor a claimed period is trusted.
- Observation contract, where required: the generator mark at every index is
  equivalent to the observed rational lower endpoint equaling threshold tau.
- Desired result: a positive loop length and checked state recurrence at a and
  a+p imply that any contact occurs before a+p. A negative observation scan then
  means permanent absence, provided the independent observation contract holds.
- Counterexamples: zero loop length; identical marks at different states;
  contact only in the transient; infinitely many distinct states with constant
  marks. Rejection is not a negative recognition verdict.
- Scope: a finite checker for a concrete generator-relative certificate, not
  automatic period discovery, sensor identification or validation of physical data.

## Algorithm and proof

The checker rejects p=0. Otherwise it advances from the actual start for a steps,
retains that state, advances for another p steps, and compares the two complete
states. It accepts exactly when p>0 and the states agree. Supplied endpoint states,
hashes and visible marks are never accepted as substitutes for recomputation.

Determinism implies that applying any n further transitions to those equal states
preserves equality. Thus state(a+p+n)=state(a+n) for every n. If a first marked
index m were at least a+p, this equality would yield a marked index m-p<m,
contradicting firstness. This proves the a+p cutoff without enumerating a state
type or assuming it finite. The argument does not assert pure periodicity from
index zero: the transient is included in the scan.

`checkedLasso_observation_decision` transfers the cutoff to the existing observed
contact scanner under an explicitly quantified observation contract.
`checkedLasso_boundary` connects its negative answer to permanent non-success of
the canonical threshold search, assuming a common fitting alpha/Theta state,
positive threshold, and threshold equal to the state's true maximum intensity.
This does not say that the latent intensity is below the threshold.

`checkedLasso_encoded_decision` discharges the observation contract for the
existing rational `bitContact` encoding of the given generator. It is therefore
a concrete mathematical realization, not only a theorem assuming an unspecified
sensor contract. Arbitrary external observations still require that contract.

`checkAndScanContact` distinguishes a rejected certificate (outer `none`) from
an accepted certificate with no contact (inner `none`). Its negative specification
requires both acceptance and permanent contact absence under the contract.

## Exact counted work and computability

`advanceOrbitCounted` instruments the actual recursive traversal: each transition
call adds one to its count. `checkOrbitLasso_cost` proves zero counted work when
p=0, and exactly a+p transition calls and one state-equality decision otherwise,
including failed equality checks. These are abstract operation counts. The period
guard, counters, arithmetic, state allocation, stack use, transition internals,
equality internals, rational arithmetic and elapsed time are not charged.

The subsequent observation scanner has DR-0149's independently proved bound of
a+p contact tests and a+p index transitions, with early stopping. The checker
cost is not a new measured wall-time bound or a bit-complexity theorem.

The functions are finite recursions for each supplied pair a,p. Executability
requires executable transitions, state equality and sample provision; an arbitrary
Lean function or classical equality instance is not a proof of computability.
No minimization over all candidate certificates runs in this implementation.

## Adversarial evidence and limits

Kernel-checked regressions accept a Nat-valued generator whose start is marked
but whose later constant state is unmarked, reject p=0, and reject a forged loop
whose two marks agree but whose states differ. The latter generator has its first
contact after those matching marks. These test the transient and negative-verdict
boundaries, rather than merely testing a successful periodic example.

`lasso_infinite_limit` proves incompleteness for periodic marks on an infinite
carrier: the successor orbit on Nat has constant false marks, but no positive
whole-state loop can be accepted. The format is deliberately stronger than
periodicity of the contact predicate. Symbolic quotient certificates, automatic
certificate discovery and independently justified application/sensor contracts
remain open. This does not invalidate DR-0149's observation-period result.

## Reproduction and verification status

Status: `[VERIFIED]` for the scoped statements in the separate module.
All six commands below exited 0 on 9 November 2026 in the C research checkout,
with Lean `leanprover/lean4:v4.32.1`. The full default build completed 2166 jobs;
the explicit new-module build completed 2110 jobs. The separate dependency audit
checks all twelve public theorems. It reports only the standard `propext`,
`Classical.choice`, `Quot.sound` or subsets; both concrete regressions use no axioms.
The new-source scan found no `sorry`, `admit`, custom axiom, opaque declaration
or native decision bridge. Existing validation entry points also exited 0.

Source SHA-256:

- `Nullivance/RecognitionLassoCertificate.lean` (relative to the Lean project):
  `738d27c5f1d1df3ed0fc711fd20e42983d2d7a040a92e0ea7c951c5eaab67074`.
- `LassoValidation.lean` (relative to the Lean project):
  `2a2959b7daad96cc0acab7943a33377234bc0a3464a08a3976184a436a51b226`.

From `Nullivance/`:

```text
lake env lean Nullivance/RecognitionLassoCertificate.lean
lake build
lake build Nullivance.RecognitionLassoCertificate
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean LassoValidation.lean
```

The new module is deliberately imported by a separate audit entry point rather
than modifying the published DR0149-r3 root or existing validation files.
Logs: `output/dr0150-lasso-2026-11-09/` in the research checkout, also copied
with SHA-256 comparison to the official F repository's matching output directory.
All 363 existing DR0149-r3 publication-input hashes remain unchanged in both
checkouts. This module and its audit are additional, unpublished DR-0150 files.
No core axiom or definition was changed. No push or publication is authorized
by this research milestone.
