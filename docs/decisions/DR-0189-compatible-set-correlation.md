# DR-0189 — Compatible-state forcing and correlated endpoint exactness

22 November 2026 (Asia/Saigon). Infrastructure parent: DR-0188 / eeb3862.
Mathematical parents: DR-0027 recognition and DR-0187 formula boxes.

## Question and scope

When observations constrain states jointly rather than independently, when do
box endpoint tests exactly describe what the observations certify? This milestone
connects the existing recognition definition to formula-box certification,
characterizes exactness for one formula coordinate across all real thresholds,
and constructs an observation-induced correlated example in the alpha/Theta
model. It does not characterize all observation protocols or give an algorithm
for arbitrary compatible sets. No core definition or axiom is changed.

DR-0188 first repaired default build coverage and the overbroad axiom annotation
for the historical native-decision example. Both new library modules here are
immediately imported by the root; the new audit is automatically discovered.

## Claim card: one common semantic account

- State: an arbitrary type S, or GenState F in the concrete example.
- Evidence: a compatible-state set C, required to be nonempty for certification.
- Property: P : S -> Prop; for formulas, a specified signed threshold assertion.
- Definition: Forces C P means C.Nonempty AND every state in C satisfies P.
- Failure candidates: empty C; mixed satisfying/non-satisfying states; enclosing
  corners that are not compatible; an unattained supremum at the tested threshold.
- Conclusion: the existing Known and box Certifies are instances of this account.
- Boundary: the account is semantic; neither finite observability nor a decision
  procedure for universal quantification follows just from the definition.

In RecognitionCompatibleSet.lean:

1. `known_iff_forces`: Known observe P s is equivalent to forcing on the fiber
   {t | observe t = observe s}. The actual state s witnesses nonemptiness.
2. `forces_image_iff`: representation by an image preserves forcing and feasibility.
3. `forces_box_iff`: forcing over Fits b is exactly the existing Certifies b.
   The lower corner witnesses that the full box is nonempty.
4. `box_sufficient`: if nonempty C is contained in the box, box certification
   implies certification on C. The reverse implication is not asserted.

This unifies the earlier two presentations without identifying object-language
four-valued negation with classical complementation. A single Known assertion
also remains distinct from global recognizability of a property on all states.

## Exactness theorem and the strict/non-strict distinction

Fix a real-valued observable g on C and candidate endpoint values l and u.
The following quantify over ALL real thresholds, not just a single chosen
threshold or only thresholds in (0,1].

`lower_cut_exact_iff` proves:

    [for every tau, (for every s in C, tau <= g(s)) iff tau <= l]
      iff IsGLB (g '' C) l.

Proof: exactness makes l a lower bound by taking tau=l and makes it greater
than every lower bound by taking that bound as tau. Conversely the defining
greatest-lower-bound property gives both implications. Attainment is not needed.

`upper_cut_exact_iff`, ASSUMING g(s) <= u for every s in C, proves:

    [for every tau, (for every s in C, g(s) < tau) iff u < tau]
      iff there exists s in C with g(s)=u.

Proof: at tau=u, exactness prevents all values from being strictly below u;
the upper-bound assumption yields an attaining witness. Conversely that witness
makes universal strict inequality imply u<tau, and the upper bound gives the
reverse implication. This is a classical existence proof, not witness extraction.

`lower_formula_exact_iff` and `upper_formula_exact_iff` instantiate these facts
with either truth or falsity coordinate of evalC v phi and the corresponding
box corner value. The upper instance derives its upper bound from containment
and eval_mono. For epistemic use C must additionally be nonempty; the generic
order-theoretic equivalences themselves do not assert that an empty observation
constitutes knowledge. The positive signs T+/F+ use non-strict lower cuts;
T-/F- use strict upper cuts. This yields a semantic necessary-and-sufficient
criterion per formula coordinate, not yet an effective structural test for C.

In particular, requiring an entire corner valuation to lie in C is stronger
than necessary: the formula's endpoint VALUE is the relevant quantity.
For lower cuts even that value need not be attained. Necessity at one fixed
threshold is weaker than the all-threshold conditions above.

## An explicit alpha/Theta observation, not assumed latent correlation

RecognitionCorrelatedFrame.lean stipulates the observation

    observeSum(s) = s.init.truth + s.init.falsity
    balanced F = {s : GenState F | observeSum(s)=1}.

For every admitted GenFrame F, `balanced_image` proves exactly:

    GenState.init '' balanced F
      = { (t,f) in [0,1]^2 | t+f=1 }.

It uses the EXISTING init_surjective theorem, rather than assuming a new
restriction on alpha or Theta. `balanced_nonempty` supplies feasibility.
The correlation comes from the explicitly chosen observation. The unrestricted
initialized image is still the whole square. This observation is an exact-real
mathematical protocol, not a proved physically available finite-precision sensor.

For a one-atom example, valuation s interprets every atom by s.init. This does
not claim an independently generated valuation for every atom. Let

    phi = p OR NOT p;     psi = p AND NOT p.

Existing continuous semantics gives truth(phi)=max(t,f) and
truth(psi)=min(t,f). On t+f=1, max(t,f)>=1/2 and min(t,f)<=1/2<3/4.
Thus `balanced_forces_positive` certifies T+ phi at threshold 1/2, and
`balanced_forces_negative` certifies T- psi at threshold 3/4.
`positive_known` also expresses the first result using the original Known.

The coordinatewise enclosing square has lower corner (0,0) and upper corner
(1,1). Neither corner is in the observed image (`neither_corner_in_image`).
The lower corner fails the first test and the upper corner fails the second;
`box_misses_positive` and `box_misses_negative` prove both failures. Forgetting
the sum constraint therefore loses certifiable conclusions. Box failure here
means insufficient evidence through that abstraction, not falsity on C.

## Boundary regressions

CompatibleSetValidation.lean checks four additional examples:

1. Empty evidence cannot force even True.
2. C=(0,1/2), g(x)=x has exact lower-cut tests at l=0 without attaining 0.
3. The same C has supremum 1/2, but all its values are strictly below 1/2;
   testing the upper endpoint at tau=1/2 fails. A supremum-only replacement
   for the upper attainment condition would be false.
4. C={(0,1),(1,0)} has exact lower-cut tests for the first coordinate at 0,
   although it contains neither whole corner (0,0) nor (1,1) of its box.
   The formal example checks the cut equivalence; the corner exclusion follows
   directly from these displayed two points.

## Literature positioning and novelty boundary

[Genin and Kelly, The Topology of Statistical Verifiability (2017), section 1](https://arxiv.org/html/1707.09378#S1)
already use possible-world sets and information entailment for verification.
Their information basis supports the characterization of verifiable hypotheses
as open sets. This supplies prior context for the compatible-set viewpoint,
not a novelty claim for it. Moving from one evidence set to eventual finite
verification requires an observation family and its refinement assumptions.

[Vickers, Topology via Logic, author's description](https://sjvickers.github.io/papersfull.html)
places finite-observation logic within locale theory. The present milestone
does not formalize that constructive/topological framework. In particular,
our exact sum observation and box endpoints cannot be identified automatically
with ordinary open-neighborhood observations.

The GLB and attainment equivalences are elementary order facts. The scoped
contribution here is their checked connection to existing Nullivance definitions
and a concrete observation-induced alpha/Theta example. This targeted comparison
is not an exhaustive novelty survey. No priority or philosophical originality
is established by a successful Lean build.

## Verification and reproducibility

From the repository root, using the pinned Lean 4.32.1 environment:

```powershell
python scripts/Test-LeanResearchGate.py
python scripts/Verify-LeanResearch.py --jobs 4
```

Seven gate control tests passed. The fresh full gate PASSED: 200/200 library
modules reachable from Nullivance.lean, 44/44 audit entry points passed,
46/46 commands exited zero (version, lake build, all audits). This includes
ResearchValidation.lean, RecognitionValidation.lean, AxiomBoundaryValidation.lean,
FormulaBoxValidation.lean and CompatibleSetValidation.lean. Receipt and raw logs:

    output/lean-research/20261122T080449Z-7a96527b/receipt.json

The receipt binds source SHA-256 values and raw log hashes and checks source
stability across the run. All 17 named new theorem axiom lists were inspected:
known_iff_forces and forces_image_iff are axiom-free; the other 15 use only
propext, Classical.choice and Quot.sound. No new theorem uses native_decide,
sorry/admit or a custom axiom. The gate's historical native-dependency reports
remain visible; this is not a claim that every old theorem is native-free.

New-source SHA-256 values:

| File | SHA-256 |
| --- | --- |
| RecognitionCompatibleSet.lean | 19118e1bb01aaec4be42bc4ec070283d76c7040c7f676da191716344895783cd |
| RecognitionCorrelatedFrame.lean | 34d05f7e70e8a84d27d4d7ed99d6ef770e8ac54ef05b9a167f3a79dedcb8005f |
| CompatibleSetValidation.lean | 4dbfc3687353601f6d0cd107f3e09c13c29ac2b325de8cd8e9c7afca22506177 |

## Still open

- Structural conditions on feasible observation sets giving exactness for a
  whole formula class, rather than one formula's semantic extremum criterion.
- Computable finite representations, rational/noisy sum observations, witness
  extraction and operation/bit costs. No cost theorem is claimed here.
- Quantifier and infinite-observation extensions with their needed regularity.
- A deployed implementation matched to the Lean specification; the checkpoint
  results still concern the modeled Lean programs, not external storage software.

This milestone does not update the frozen published PDFs or source ZIPs and
does not authorize a push or publication. The shared-manager goal request timed
out earlier in this turn: no lease, evidence acceptance or manager-side goal
completion is claimed. Local artifacts and commits are a separate status.
