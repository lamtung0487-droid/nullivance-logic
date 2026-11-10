# DR-0154 — Exact replay-versus-streaming transition work

2026-11-11 (local date). Builds on DR-0153 (`aa85fda` in the official F repository).
Existing publication inputs and prior modules are preserved. This adds a new
instrumented reference provider and a separate theorem audit.

## Claim card

- Open obligation selected: DR-0153 deliberately did not quantify the old
  random-access provider's separate reconstruction cost. Define that provider
  explicitly and compare its actual counters with the state-retaining adapter.
- Input: deterministic generator g, fixed origin x, first clock n, finite budget.
  At each clock the reference reconstructs g.state(x,n) from the same origin.
- Desired result: identical first-hit output and sample count; exact reconstruction
  work; comparison with streaming, including a precise failure of universal dominance.
- Adversarial cases: zero samples, negative budgets 1 and 2, the crossover at 3,
  late positive contact, and a resumed scan with nonzero initial clock.
- Limits: concrete transition calls, not hardware time or rational bit complexity.

## Executable reference and proof connection

`replayEncodedScanCounted` invokes the already instrumented `advanceOrbitCounted`
from the fixed origin at each requested clock. It constructs the existing rational
contact sample from that reached state, tests 1/2, and either stops or increments
the clock and repeats. No prior reached state is reused. Its second work counter
accumulates the advance routine's returned transition count, including the first
sample of a resumed scan. A zero-fuel call does not reconstruct any state.

The fuel induction proves both its output and counters. Correctness of the advance
routine supplies the precise reconstructed state and work; `bitContact_floor`
reduces the rational branch to the original generator mark. This proves equality
of the first-hit result and sample-stage count with the streaming implementation
starting from g.state(x,n). Their transition counts are not equated.

At clock zero, both implementations agree with the existing observation-only
scanner on the same indexed rational stream. Thus the previously proved recognition
semantics are unchanged; this milestone strengthens the cost account, not the
logic's axiom system or its observation contract.

## Exact quantitative comparison

Let W(n,t) be the sum of the t tested clock indices beginning at n. The instrumented
reference is proved to charge exactly this number of concrete transition calls.
The subtraction-free identity proved in Lean is:

    2 W(n,t) + t = t (2n+t).

In particular, at clock zero W(0,t)=t(t-1)/2. The report uses the familiar rational
expression; the Lean identity avoids ambiguity about truncated natural subtraction
and division, including t=0.

For a finite negative scan of B samples:

- streaming uses exactly B concrete transitions;
- replay uses exactly W(0,B), with 2 W(0,B)+B=B squared.

For a positive scan whose first contact has offset k:

- both test k+1 samples;
- streaming uses exactly k transitions;
- replay uses W(0,k+1), with 2 W(0,k+1)=k(k+1).

These are exact formulas, not only asymptotic estimates. They exhibit linear
versus quadratic growth of this selected transition metric on long scans.
No cost claim is inferred solely from equal outputs: both recurrences are
instrumented independently and their exact-cost theorems are proved first.

## Necessary correction to an overly broad speedup claim

Under the existing convention, streaming advances once after the last failed
test, while replay has no need to reconstruct an untested following state.
Consequently unconditional transition-count dominance is false:

- B=1 with no contact: replay 0, streaming 1;
- B=2 with no contact: replay 1, streaming 2;
- B=3 with no contact: both 3.

`stream_le_replay_of_none_iff` proves the exact condition for streaming to use no
more transitions in a negative scan: B=0 or B>=3. For every positive scan,
`stream_le_replay_of_hit` proves streaming uses no more concrete transitions.
This is a limitation of an optimization claim, not a refutation of the core logic.

At nonzero starting clock n, replay pays to reconstruct that initial state.
The streaming comparison takes g.state(x,n) as an already supplied state; its
setup cost is excluded. No free-resumption or universal speedup is claimed.
The general W(n,t) identity makes this accounting difference explicit.

## Scope and regression evidence

The reference is an explicit source-level implementation of indexed reconstruction;
the proof does not assert that a compiler must execute the original stream lambda
without memoization or optimization. Counters exclude sample encoding internals,
rational arithmetic, mark and transition internals, index arithmetic, allocation
and stack costs. There is no wall-clock benchmark or full bit-complexity result.

Kernel regressions exercise zero budget, the B=2 dominance counterexample, B=4
negative counts, positive contact at offset 3, and resumption at clock 3. The
universal formulas and dominance conditions are separate general Lean theorems.

## Reproduction

Status: `[VERIFIED]` for the scoped statements in the new module. All ten
commands below exited 0 in the C research checkout on 11 November 2026, using
the pinned `leanprover/lean4:v4.32.1`. The default build completed 2166 jobs;
the new-module target completed 2114 jobs. All eleven new theorem dependency
audits report only standard `propext`, `Classical.choice`, `Quot.sound`.
The new-source scan found no proof holes, custom axioms, opaque declarations,
native decision shortcut or `ofReduceBool` bridge.

Source SHA-256 (relative paths under the Lean project):

- `Nullivance/RecognitionReplayEncodingCost.lean`:
  `9ac7058f8e87858c9f4649d61c611249a18801753bf4086890163e2633f4838e`.
- `ReplayEncodingCostValidation.lean`:
  `e136a53bc4557339100d952fc01c521ffca4d8d95862a41f1946f060f1206896`.

Logs: `output/dr0154-replay-cost-2026-11-11/`. The three new milestone files
and ten logs are preserved at matching paths in C and F with SHA-256 comparison.
All 363 published DR0149-r3 inputs and twelve prior DR-0150 through DR-0153
milestone files remain unchanged and identical between the checkouts.
This research does not revise the archived publication or previous modules.

From `Nullivance/`:

```text
lake env lean Nullivance/RecognitionReplayEncodingCost.lean
lake build
lake build Nullivance.RecognitionReplayEncodingCost
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean LassoValidation.lean
lake env lean LassoDiscoveryValidation.lean
lake env lean SymbolicLassoValidation.lean
lake env lean StreamingEncodingValidation.lean
lake env lean ReplayEncodingCostValidation.lean
```

Rational bit-cost bounds and application-specific validation remain open.
No new empirical, general-cognition or unrestricted infinite-domain completeness
claim is made. No push or external publication is part of this research milestone.
