# DR-0152 — Symbolic transfer of discovered loops to contact recognition

2026-11-09. Builds on DR-0151 (`c72165a` in the official F repository), using
DR-0140's existing symbolic relation and DR-0142's residue quotient proofs.
No new quotient semantics, core axiom or relation-proof format is introduced.

## Claim card

- Open obligation: DR-0151 cannot discover loops on concrete states that never
  repeat, even with periodic marks. Connect its certificate producer to a proved
  finite reference representation and the alpha/Theta observation interface.
- Inputs: deterministic generators g:S and h:T, an existing `GeneratorRelationProof`
  relating their starts, equal marks at related pairs, and preserved transitions.
  Only T needs decidable equality; finite T is required only for the cardinal bound.
- Output: a checked loop of h yields a contact cutoff for g, without asserting
  any repeated concrete state. Execute abstract discovery followed by observed
  contact scanning, proving results and separately instrumented costs.
- Counterexamples: identical initial marks without future trace agreement; a
  concrete successor orbit with constant marks and no concrete loop.
- Limits: the symbolic relation and observation contract must be proved, not
  inferred from finitely many matching samples. This is a compositional extension
  of existing machinery, not a novel general abstraction synthesis algorithm.

## The distinction that is preserved

By DR-0140, related generators have equal marks at every natural index. A checked
loop (a,p) of h therefore yields equality of g's marks at a+p+n and a+n for every n.
It does not yield equality of g's states. The first-mark cutoff a+p transfers by
the same trace equality. This separates the information needed for contact
recognition from the concrete representation's possibly unbounded state history.

The relation may be any proved synchronized relation; it need not be a quotient
map or a total functional abstraction. It is supplied as Lean proof fields.
Checking an arbitrary infinite relation is not implemented as a Boolean routine.
The previous symbolic-relation proof is reused rather than claimed as a new result.

## Executable pipeline and guarantee

`abstractContactCounted h B r tau` executes DR-0151's counted discovery on h and,
if discovery succeeds, executes DR-0149's counted observation scan for B indices.
It returns an outer `none` on discovery failure, and an inner optional contact
index only after successful discovery. No concrete state equality is queried.

`symbolicLasso_pipeline_negative` proves that a permanent-negative result is
equivalent to successful discovery and absence of any observed contact, assuming
both the symbolic proof and the independent all-index contact contract for g.
If T is finite and B>=card(T), discovery is guaranteed and the extra success
condition can be removed. No cardinality or equality assumption on S is needed.

`symbolicLasso_pipeline_boundary` ties the result to the canonical threshold
search, retaining the common fitting alpha/Theta state, positive threshold and
equality to its true maximum intensity. The conclusion is failure of that search
to certify the threshold, not a claim that the latent intensity is lower.
Raw runtime output without those proofs is not a certified negative verdict.

`residueSymbolicLasso_negative` instantiates the whole argument with DR-0142's
already proved residue relation and DR-0147's rational stream encoding. It requires
only the supplied bound B>=P for the finite representation; it does not postulate
a new abstraction or external sensor contract. The nonconstant kernel regression
has alternating marks and first contact at index 1. This does not improve the
earlier stride-sensitive arithmetic cutoff; it validates the generic pipeline.

## Cost model

The actual composed runner returns four counters:

1. abstract transition calls, at most 2B;
2. abstract whole-state equality decisions, at most B;
3. rational contact-test operations, at most B;
4. observation-index successor operations, at most B.

The last two counters are zero if discovery fails. The proof uses the actual
counted discovery and contact scanner, plus a result-equivalence theorem for
the composed runner. No cost equality is inferred from trace equivalence of g,h.

These units exclude operation internals, arithmetic, allocation, stack use,
construction/checking of symbolic proofs, and producing observations. In
particular, evaluating an encoded stream may itself recompute concrete generator
states; that cost is not paid by these four counters. No end-to-end bit complexity,
constant-memory implementation or measured speedup is claimed. Executability
requires executable abstract operations and a computable sample provider.

## Strict extension and rejected shortcut

The strict-extension theorem supplies an actual proof relating the successor
orbit 0,1,2,... with constant false marks to a single-state reference. DR-0150
proves there is no concrete-state loop, while the reference accepts (0,1). The
composed runner returns a negative on the concrete trace's rational encoding,
with counts (1,1,1,1). This demonstrates coverage beyond concrete-loop discovery.

A second example starts with the same false mark as a single-state false model
but becomes marked at index 1. The finite reference loop passes, yet no symbolic
relation proof can exist: its trace-equality consequence would equate true and
false at index 1. Initial agreement and a reference loop alone are insufficient.

## Reproduction

Status: `[VERIFIED]` for the scoped module statements. All eight commands below
exited 0 in the C research checkout on 9 November 2026 with Lean
`leanprover/lean4:v4.32.1`. The default build completed 2166 jobs and the explicit
new-module build completed 2112 jobs. The new audit checks twelve public theorems;
only standard `propext`, `Classical.choice`, `Quot.sound`, or subsets occur.
The missing-relation impossibility theorem is axiom-free. The new-source scan
found no proof holes, custom axioms, opaque declarations or native decision bridge.
Both existing research/recognition checks and the two prior lasso audits passed.

Source SHA-256 (paths relative to the Lean project):

- `Nullivance/RecognitionSymbolicLasso.lean`:
  `7dd5a94329da87b23291be3b6661f49692bbd20e99b5334897daa55eab18dc87`.
- `SymbolicLassoValidation.lean`:
  `e21e6201636dd75b9d95eca8b63482354c92421443bc96e31036c6ff215e7343`.

Logs: `output/dr0152-symbolic-lasso-2026-11-09/`. The three new milestone files
and eight logs are preserved in matching C/F locations and compared by SHA-256.
The 363 existing DR0149-r3 publication inputs and six DR-0150/DR-0151 milestone
files are unchanged and identical between C and F. No published archive is revised.

From `Nullivance/`:

```text
lake env lean Nullivance/RecognitionSymbolicLasso.lean
lake build
lake build Nullivance.RecognitionSymbolicLasso
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean LassoValidation.lean
lake env lean LassoDiscoveryValidation.lean
lake env lean SymbolicLassoValidation.lean
```

The new module and audit are separate from the published import root. Open work:
automatic construction of suitable symbolic relations outside the restricted
families already checked by DR-0141, application-specific observation contracts,
and stronger computational cost models. Arbitrary infinite-domain quantified
completeness and general cognition are not conclusions of this milestone.
