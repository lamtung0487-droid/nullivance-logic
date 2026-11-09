# DR-0151 — Bounded automatic discovery of orbit-lasso certificates

2026-11-09. Builds on DR-0150 (`f2853a5` in the official F repository).
The C research checkout retains its earlier Git base and synchronized publication
files. Existing work is preserved; this milestone adds a separate module and audit.

## Claim card

- Open obligation selected: DR-0150 checks a supplied lasso but does not discover
  one. Construct a bounded producer and prove that its output passes that checker.
- Model: an explicit deterministic `ContactGenerator S`, decidable whole-state
  equality and a natural budget B. The program does not infer states from samples.
- Desired conclusion: discovery succeeds exactly when an accepted lasso closes
  by B, including on an infinite carrier. For a finite carrier, B at least its
  cardinality suffices. Identify precise costs and the meaning of failed discovery.
- Candidate counterexamples: B=0, a new endpoint before stabilization, constant
  marks on an injective infinite orbit, and an initial-state self-loop.
- Boundaries: no automatic physical-model identification, no sound negative from
  discovery failure, no minimal-period claim, no hardware or rational bit-cost claim.

## Construction and argument

`discoverOrbitLassoCounted` first advances the actual start B transitions and
retains the endpoint state. It then replays the start, comparing each state at
indices 0,...,B-1 with that endpoint and stopping on the first equality. A success
returns a; the certificate is (a,B-a). The original marks are not queried during
discovery. No table of all previous states and no carrier enumeration is used.
The recursive implementation does not claim constant stack or memory usage.

The scanner is the existing counted scanner instantiated with a whole-state
equality mark. Its trajectory is proved equal to the original generator's
trajectory. The returned a is below B and its state equals state(B), with no
earlier occurrence of that endpoint. Hence B-a>0 and DR-0150's checker accepts
(a,B-a), whose sum is exactly B. The period returned need not be the least period.

Conversely, suppose a checked lasso (a,p) has a+p<=B. DR-0150's tail identity at
n=B-(a+p) equates state(B) with state(B-p), and B-p<B. The replay must therefore
find an endpoint equality. This proves the exact bounded existence criterion
`discoverOrbitLasso_exists_iff`, not just soundness of successful examples.

For finite S, DR-0139's orbit-coverage theorem supplies an occurrence of state(B)
at an index below card(S). Consequently B>=card(S) implies discovery succeeds.
The cardinality is a proof-side bound; `Fintype` is not an input of the program.
This does not improve DR-0137's direct finite contact cutoff: its extra purpose
is to produce a portable checked loop certificate and work with recurring orbits
in infinite state types. No algorithmic novelty or optimality is claimed.

## Costs and computability

The counted implementation includes both traversals, not merely their equivalent
outputs. With the count order (transition calls, whole-state equality decisions):

- no matching endpoint: exactly (2B,B);
- success at a: exactly (B+a,a+1), with a<B;
- therefore at most 2B transitions and B equality decisions in every case.

The target traversal uses DR-0150's instrumented advance. The replay uses the
existing instrumented scanner. Equality internals, transitions' internal work,
natural arithmetic, allocation, stack operations and runtime optimizations are
outside this abstract operation model. These bounds describe discovery only;
subsequent contact scanning or independent certificate rechecking costs extra.

Each invocation terminates by finite recursion for finite B. Executable instances
require executable transitions and equality. No classical state equality is
silently asserted computable. There is no unbounded retry loop or supplied uniform
bound for all infinite carriers.

## Observation bridge and failure interpretation

`discoverAndScanContact` returns an outer `none` if no certificate was found.
After discovery it returns the existing contact scan inside `some`; an inner
`none` then has permanent-negative meaning only under the independent all-index
contract relating generator marks to observed rational contacts. The negative
theorem explicitly includes successful discovery. The finite-carrier theorem
can remove that conjunct only with the certified cardinality bound.

`discoveredLasso_boundary` transfers an obtained certificate to the canonical
alpha/Theta threshold search. It retains the common fitting state, positive
threshold, equality-to-true-intensity and observation-contract assumptions.
It concludes that this search never certifies the threshold, not that the
underlying intensity is smaller or that every possible observation interface fails.

Kernel regressions cover B=0; failure before a Nat-valued orbit stabilizes;
success with tail 2 and period 1; a self-loop; and exact associated counts.
`lasso_discovery_infinite_failure` proves failure with exact cost for every B
on the successor orbit on Nat with constant false marks. This is a limit of
concrete-state loop discovery, not a disproof of periodic mark reasoning.

## Verification

Status: `[VERIFIED]` for the scoped statements of the separate module.
All seven commands below exited 0 in the C research checkout on 9 November 2026,
using Lean `leanprover/lean4:v4.32.1`. The default build completed 2166 jobs and
the explicit new-module build completed 2111 jobs. The new audit checks all
fifteen public theorems and reports only standard `propext`, `Classical.choice`,
`Quot.sound`, or subsets. The concrete regression and trajectory lemma require
no axioms. The existing research, recognition and DR-0150 audit entry points
also passed. The new-source scan found no proof holes, custom axioms, opaque
declarations or native decision bridge.

Source SHA-256 (paths relative to the Lean project):

- `Nullivance/RecognitionLassoDiscovery.lean`:
  `49e13dd315d1bdcbad307b91c08085ee78dfed8e42b904f36ad9b430753baa84`.
- `LassoDiscoveryValidation.lean`:
  `4c85c8f748cce6194b13ec4d4e64e2ce5e5464e1d799e89a60c3f63b00636ad0`.

Logs: `output/dr0151-discovery-2026-11-09/`. The three new milestone files and
seven logs are copied to the matching paths in the official F repository and
compared by SHA-256. All 363 DR0149-r3 publication inputs and the three DR-0150
milestone files remain unchanged and identical between C and F. This is new,
unpublished research rather than a modification of the archived publication.

From `Nullivance/`:

```text
lake env lean Nullivance/RecognitionLassoDiscovery.lean
lake build
lake build Nullivance.RecognitionLassoDiscovery
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean LassoValidation.lean
lake env lean LassoDiscoveryValidation.lean
```

The standalone audit avoids modifying the published DR0149-r3 import root and
validation entry points. Remaining obligations include symbolic quotient loop
certificates for nonrepeating concrete states, application-specific observation
contracts, and sharper implementation/bit-cost models. No core semantics or
axioms are changed; no upload or publication is part of this milestone.
