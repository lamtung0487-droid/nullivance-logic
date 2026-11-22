# DR-0187 — Exact signed formula certification from rectangular evidence

22 November 2026 (Asia/Saigon). Baseline: DR-0186, official repository
commit `3db3831`. Separate mathematical modules; no core definition or axiom
changes. Scoped local Lean verification, NOT a full publication release gate.

## Question and claim card

When does interval information about atomic truth/falsity coordinates force a
signed propositional formula in every compatible valuation? Can an actual
value exactly on the positive threshold be certified?

Model: the existing finite propositional syntax and `Continuous.evalC`.
Each atom has independent truth and falsity coordinates in [0,1]. Negation
swaps coordinates; conjunction/disjunction/consensus use the existing min/max
operations. Negation is NOT the scalar operation x -> 1-x.

Input: lower and upper valuations, coordinatewise ordered and square-valued.
Compatible valuations lie between them. This is rectangular evidence with no
additional cross-coordinate constraints. Both corners are compatible, so the
universal certification statement is not vacuous.

Hypotheses: finite formula; rectangular feasible box. The corner theorem works
for any real threshold; the intended threshold interpretation can restrict it
to 0 < tau <= 1. Claims about an actual state additionally require that it fits
the box. Neither feasibility nor convergence establishes measurement accuracy.

Counterexample search: positive threshold equality; one-sided versus two-sided
intervals; swapped channels under negation; consensus; replay traces whose
quantified and grounded interpretations differ. These are mathematical cases,
not empirical validation of a cognitive system.

## Exact theorem and proof

Module: `Nullivance/Nullivance/RecognitionFormulaBox.lean`.
Namespace: `Nullivance.Recognition.FormulaBox`.

`Certifies b tau s phi` means EVERY valuation fitting b satisfies sign s.
Write L and U for its lower and upper valuations, and t/f for the two
coordinates of formula evaluation. `certifies_iff` proves:

| Sign | Necessary and sufficient condition |
| --- | --- |
| T+ phi | tau <= t(evalC L phi) |
| F+ phi | tau <= f(evalC L phi) |
| T- phi | t(evalC U phi) < tau |
| F- phi | f(evalC U phi) < tau |

Proof: structural induction gives coordinatewise monotonicity (`eval_mono`),
since min and max are monotone and negation swaps coordinates. Thus L and U
bound every compatible evaluation. Necessity uses the feasible corner itself;
sufficiency uses monotonicity and transitivity of the appropriate inequality.
`failed_endpoint_witness` returns that corner as a compatible valuation
violating the sign when its test fails. This does NOT imply the actual state
violates the sign: it proves that these observations do not force it.

`lower_fits`, `upper_fits`, and `fits_square` establish feasibility and range.
`certificate_sound` specializes a universal certificate to a fitting actual
state. `refinement` preserves certificates under inclusion of compatible-state
sets; no temporal nesting is silently assumed.

## Convergence and threshold contact

`eval_tendsto` proves that coordinatewise convergence on atoms implies
coordinatewise convergence of each fixed finite formula, by induction and
continuity of min/max. It does not claim uniform convergence over all formulas.

`eventually_certifies` assumes the sign-appropriate corners of a sequence of
boxes converge coordinatewise to x. If the relevant coordinate of evalC x phi
is strictly ABOVE tau for a positive sign, or strictly BELOW tau for a negative
sign, then every sufficiently late box certifies the sign. This is eventual
certification (there exists a finite index), not an extracted stopping-time
bound. No convergence rate or computable real comparison is provided.

The external review's unconditional positive-sign 'iff strict margin' proposal
is too strong for arbitrary converging interval evidence:

- At tau=1/2, evidence t(atom 0) in [1/2,3/4] already certifies T+ atom 0,
  even if its actual value is exactly 1/2. The interval has positive width.
- For every 0 < epsilon <= 1/2, evidence [1/2-epsilon,1/2+epsilon] does NOT
  certify T+ atom 0: its lower corner is a compatible value below threshold.
  Shrinking epsilon without reaching zero does not remove this alternative.

Both statements are Lean regression proofs in `FormulaBoxValidation.lean`.
The first is a single-box counterexample; an explicit converging sequence of
contact boxes is not separately formalized here. The second is quantified in
epsilon, not just a numeric sample. The audit also checks T-, negation/F+,
and consensus/F-. A general formula-level impossibility theorem for a specified
strict two-sided observation protocol remains open.

## Unifying algebra, not a novelty claim

`eval_map` proves that applying the same monotone real function to every atomic
coordinate commutes with finite formula evaluation. Proof: structural induction
using preservation of min/max by monotone maps on a linear order.
The current syntax has no truth constants; extensions with constants require
additional preservation conditions. The theorem does not require the map to
preserve [0,1], so use as a square-valued model transformation requires that
extra premise. This result supports the reviewer's proposed algebraic viewpoint;
we do not claim that this elementary order-theoretic fact is novel. A new formal
derivation of existing exact_projection or quantified projection results from
this theorem has NOT been supplied in this milestone.

## Preserved replay counterexample (reviewer contribution)

Module: `Nullivance/Nullivance/ReplayGroundBoundary.lean`.
Namespace: `Nullivance.FiniteFO.ReplayGroundBoundary`.
The construction was supplied by the external reviewer in the conversation;
it is independently compiled here and attributed, not claimed as our discovery.

The admissible trace consists of qFoldConjTail T- [a,b] followed by T+ a.
Its replay closes, but its ground branch is satisfiable at a=T, b=N.
The ground reading is T-(a conjunction b), T+a; the quantified branch reading
includes T-a and T-b separately. These are different conditions.

Five checked declarations: `admissible`, `replay_closes`,
`ground_satisfiable`, `ground_not_closes`, and
`unrestricted_ground_soundness_refuted`. The last refutes precisely the claim
that EVERY admissible ReplayTrace 0 closed by ReplayClosesCore yields a closed
groundBranch. Assignment 0 here has a singleton carrier, not an empty domain.
This is not a refutation of core soundness or of soundness for the intended
quantified projection. Any manuscript statement about arbitrary replay-to-ground
certificates must be restricted; this milestone does not rewrite that manuscript.

## Reproduction and evidence

Toolchain: `leanprover/lean4:v4.32.1`, existing project dependency pins.
Run from the project's `Nullivance/` directory, in this order:

```powershell
lake build
lake build Nullivance.RecognitionFormulaBox Nullivance.ReplayGroundBoundary
lake env lean FormulaBoxValidation.lean
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
```

All five commands completed with exit code 0 on the C worktree. Logs:
`output/dr0187-formula-box-2026-11-22/` contains `build.log`, `module.log`,
`audit.log`, `ResearchValidation.log`, and `RecognitionValidation.log`.
An intermediate audit referenced a theorem before its updated olean was built;
the final explicit module rebuild and audit resolved that stale-artifact error.
The new modules are explicitly built above; default `lake build` alone does not
cover them. The broader unified-gate coverage issue remains open.

The new audit prints dependencies of 16 named theorems and proves five examples.
All 16 depend only on propext, Classical.choice, and Quot.sound; no sorryAx or
native computation bridge is present in these printed dependencies. The three
new Lean files contain no sorry/admit/custom axiom declarations. This statement
is scoped to this milestone, not an axiom audit of all previous research.

SHA-256 of the checked source files:

| File | SHA-256 |
| --- | --- |
| RecognitionFormulaBox.lean | BA91D58870BC9C04C1CD0A152644A7EBF1495AA9CC69C32DE56B34424B53F8F2 |
| ReplayGroundBoundary.lean | BE3C2EA76D109387EBF64F77BD7C1D905B437DE5B3043D7A256E8420F17FB0F0 |
| FormulaBoxValidation.lean | 36A3DBA47088E3E5F7E0F9EFB08CE6CDBA660839203E6DF5EBC0C1680E861B49 |

Before adding these files, 241 tracked Lean/config files in the official F
repository were byte-identical to their C counterparts. New source/report/log
copies are hash-compared when archived to F. Validation was executed in C;
byte identity is not a claim that a second independent execution occurred in F.

## Limits and next obligations

1. Box is a mathematical pair of valuations Nat -> real pairs, NOT a finite
   serialized evidence format or executable decision procedure. Finite support,
   rational endpoint checking, a counted evaluator and bit-cost bounds remain
   separate implementation obligations.
2. No automatic reduction of correlated alpha/Theta feasible states to these
   rectangular boxes is proved. Correlations may make a corner infeasible and
   invalidate the necessity direction; enclosure can still give a sufficient
   test only after an appropriate bridge is established.
3. Quantifiers, infinite suprema, and richer observation protocols are not
   covered. In particular, monotonicity alone does not preserve arbitrary suprema.
4. Compare the recognition interpretation with Vickers/Kelly and related
   finite-observation literature before asserting novelty. No new literature
   comparison was performed in this milestone.
5. Unify the release gate, correct the earlier broad axiom-accounting language,
   and align manuscript claims about replay/explicit trees. These review items
   are not resolved by the present theorem.

This record is a local proof milestone. It does not assert completion of the
overall logic/recognition program, publication readiness, or completion of a
shared-manager DAG item. No GitHub push or publication is part of this work.

Shared-manager handoff: recall returned an earlier Lean coordination goal,
`goal::nullivance-lean-collision-sensitive-cost-and-finite-infinite-sem`, but
`npl_goal_next` timed out. No corresponding current subgoal/lease was established;
no evidence submission or goal_done claim is made. Local files and local Git
commit are not substitutes for manager-hosted evidence acceptance.
