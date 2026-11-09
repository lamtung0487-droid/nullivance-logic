# DR-0153 — Stateful generation of rational contact observations

2026-11-09. Builds on DR-0152 (`5b4e4eb` in the official F repository).
The C research checkout preserves existing publication changes and earlier
milestones. This extension uses a separate module and validation entry point.

## Claim card

- Open cost obligation: DR-0152 excludes sample production. Its mathematical
  encoded stream computes `g.state start i` separately for each index i. Expose
  concrete generator transitions in a state-retaining observation adapter.
- Inputs: executable concrete generator g, retained state x, natural clock,
  finite fuel, and the existing rational `bitContact` encoding at threshold 1/2.
- Desired result: identical bounded first-hit result, exact sample-stage and
  concrete-transition counts, and preservation of the prior symbolic pipeline's
  certified negative semantics when the same hypotheses hold.
- Counterexamples/edges: zero fuel, first contact just beyond fuel, immediate
  contact from a resumed state, nonzero clock, and abstract discovery failure.
- Limits: this is an adapter for the specified synthetic rational encoding,
  not a model of arbitrary sensors or a universal rational bit-cost theorem.

## Construction and proof

`streamEncodedScanCounted` reads g.mark at the retained state, creates the
`bitContact` sample using the current clock, and tests its rational intensity
floor against 1/2. A successful test returns the current offset. A failed test
advances g.step and the clock once, then continues with one less unit of fuel.
There is no call to `g.state` in the executable scanner. The final failed test
also advances once, matching the established scanner convention.

At synchronized state g.state(x,n) and clock n, `streamEncoded_sample_value`
proves the generated rational pair is exactly the original indexed sample.
The `bitContact_floor` theorem makes the contact branch equivalent to g.mark=true
at every clock. Induction on fuel then proves equality of the whole instrumented
result with the existing counted generator scanner, including both counters.
This is not a cost claim deduced solely from uninstrumented output equality.

The result is subsequently proved equal to `scanObservedContact` on the original
encoded stream, via the first-hit and no-hit specifications. A separate theorem
shows changing only the clock leaves results and counts unchanged for this
particular threshold encoding. Rational sample values themselves can change;
this clock theorem is not a claim about all time-dependent observations.

## Counted work

A sample/test stage includes one concrete mark read, one rational encoding and
one rational contact test in the source-level recursion. These are counted as
a stage, not assumed to have constant internal bit cost. The second counter
counts actual concrete transition calls; it also equals clock increments.

- No contact within fuel B: exactly B stages and B concrete transitions.
- First contact at offset k: exactly k+1 stages and k concrete transitions.
- Both counters are bounded by B. Zero fuel performs neither operation.

`streamEncodedPipelineCounted` first performs counted abstract loop discovery,
then, only upon success, this concrete sample-producing scan. Its four counters
are bounded by (2B abstract transitions, B abstract equalities, B generated
sample/test stages, B concrete transitions). It never runs the concrete scanner
if abstract discovery fails. Compared with DR-0152, the concrete generator work
inside the sample adapter is now exposed rather than hidden in an arbitrary
sample oracle; DR-0152's fourth counter was only an observation-index counter.

No unit-cost assumption about rational numerators/denominators, generator
transition internals, mark internals, allocation, stack use, or the compiler is
proved. The old random-access provider's separate cost model is not formalized
here, so no quantified speedup against it or wall-time benchmark is claimed.
The recursion is finite when the supplied operations are executable; a mathematical
function in Lean alone does not establish an executable physical data provider.

## Semantic preservation and limits

The new pipeline's result equals DR-0152's pipeline on the same concrete trace's
rational encoding. For a supplied symbolic relation proof to a finite abstract
generator, and B at least its cardinality, the new pipeline returns `some none`
exactly when the canonical recognition search never reaches readiness at 1/2.
The encoding discharges the observation contract using existing theorems; no
new hypothesis about an unknown sensor is smuggled into the result.

The outer `none` still means failed abstract discovery, not absence of future
contact. Correctness of the symbolic relation remains an explicit proof premise.
The negative conclusion concerns this threshold search on this encoded family;
it is not a conclusion that the latent intensity is below 1/2.

Kernel regressions check the zero-fuel and just-too-short cases, contact at the
last tested index, immediate success after resuming at state 2 with clock 17,
the alternating residue example, and zero-budget discovery rejection. The general
theorems, not these examples, establish correctness for arbitrary finite budgets.

## Reproduction

Status: `[VERIFIED]` for the scoped statements in the new module. All nine
commands below exited 0 in the C research checkout on 9 November 2026, using
Lean `leanprover/lean4:v4.32.1`. The default build completed 2166 jobs and the
new-module target completed 2113 jobs. All twelve new theorem dependency audits
report only standard `propext`, `Classical.choice`, `Quot.sound`. The new-source
scan found no proof holes, custom axioms, opaque declarations or native decision
bridge. The existing research and recognition entry points and all three prior
lasso audit entry points passed.

Source SHA-256 (relative paths under the Lean project):

- `Nullivance/RecognitionStreamingEncoding.lean`:
  `bf794b8a32d9a801bc4d6a5a75a2301714e349fcedd9250b26359d3674ad28fc`.
- `StreamingEncodingValidation.lean`:
  `45f6e1bcea865d5bb6f22667306491123aa8862bc790908f92d4a14f206c8f72`.

Logs: `output/dr0153-streaming-2026-11-09/`. The three new milestone files and
nine logs are preserved at matching paths in C and F with SHA-256 comparison.
All 363 published DR0149-r3 inputs and nine prior DR-0150/0151/0152 milestone
files remain unchanged and identical between the checkouts. The new research
does not revise the archived publication or the earlier verified modules.

From `Nullivance/`:

```text
lake env lean Nullivance/RecognitionStreamingEncoding.lean
lake build
lake build Nullivance.RecognitionStreamingEncoding
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean LassoValidation.lean
lake env lean LassoDiscoveryValidation.lean
lake env lean SymbolicLassoValidation.lean
lake env lean StreamingEncodingValidation.lean
```

Core axioms, prior modules, published PDFs and archive sources are unchanged.
Remaining work includes genuine rational bit-cost bounds, other observation
adapters and application-specific validation of symbolic relations and sensors.
No general cognition or unrestricted infinite-domain completeness is claimed.
