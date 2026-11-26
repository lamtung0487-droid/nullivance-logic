# Research workflow

Every canonical Nullivance item follows the same public evidence pipeline. No
stage may be skipped.

`proposal → [DRAFT] → [CONJECTURE] → [PROVEN] → [VERIFIED]`

A conjecture falsified by a checked counterexample moves to `[REFUTED]`; the
statement and counterexample remain in the canonical record.

## Stage rules

| Stage | Entry criterion | Exit criterion |
|---|---|---|
| Proposal | Informal mathematical intent | Terms and scope are made explicit |
| `[DRAFT]` | All prerequisites are defined | Stress tests and a governing Design Record are complete |
| `[CONJECTURE]` | A precise statement exists | A serious counterexample search has found none |
| `[PROVEN]` | A proof strategy is identified | A complete, justified paper proof passes adversarial checking |
| `[VERIFIED]` | Paper and Lean statements agree | The proof is `sorry`-free and the full release gate passes |
| `[REFUTED]` | A candidate counterexample exists | The counterexample is checked and recorded next to the statement |

Definitions and conventions are not truth-valued. They follow
`[DRAFT] → [PROVEN] → [VERIFIED]`. A `[PROVEN]` definition has passed
well-formedness, circularity, dependency, edge-case, and impact checks. A
`[VERIFIED]` definition additionally has a synchronized, compiling Lean
declaration.

## Required evidence

- Every axiom or core-definition change has a Design Record with downstream
  impact analysis.
- Every conjecture receives a counterexample-first analysis before proof work.
- Every proof step cites a prior result, definition, or named standard theorem.
- Every novelty statement is bounded by the literature record in
  `references/npl-positioning.md`.
- Every numbered-item change regenerates `docs/CLAIM_LEDGER.md`.
- Every core-definition change updates `docs/DOC_LEAN_MATRIX.md`.
- `[VERIFIED]` requires a fresh proof-hole scan and successful `lake build`.

Release checks are version-specific. Use `scripts/Verify-Release.ps1` on the
archived **0.7.1** software checkout: it intentionally requires version 0.7.1
in CITATION.cff. For the **DR0149-r3** collection, use the pinned source and
instructions in `publications/DR0149-r3/README.md`. Do not relabel current
metadata or use skip flags to make a different release gate pass.

For the CURRENT Lean research tree (including post-publication modules), run
`python scripts/Test-LeanResearchGate.py` and
`python scripts/Verify-LeanResearch.py`. This requires every library module to
be reachable from `Nullivance.lean`, then builds that root and runs every
top-level Lean audit file. Each run writes a fresh source-bound receipt under
`output/lean-research/`. Native-decision dependencies are reported, not silently
classified as standard logical axioms. The required LibraryTrustValidation audit
also inspects the imported library's theorem and axiom declarations by owning
module, with transitive dependencies from Lean. The library-native baseline is
a record of exact observed consumer/dependency pairs, **not** an expansion of
the two historical exceptions for ordinary printed-dependency audits. Changes
to either the baseline or the gate require independent review of the raw log.
This gate does not rebuild papers or
replace the publication/release gates; passing it alone does not promote a
canonical item to `[VERIFIED]`. See DR-0188.

For the cross-project assessment, corrections to the interpretation of the
tableau/replay results, and prioritized proof obligations after DR-0196, see
[the November research review](audits/2026-11-26-research-review-and-roadmap-vi.md).

## Canonical document layout

| File | Contents | Numbering prefix |
|---|---|---|
| `00-motivation.md` | Informal motivation; never used as a proof premise | 0.x |
| `01-syntax.md` | Language and formation rules | 1.x |
| `02-semantics.md` | Models, valuation, satisfaction, consequence | 2.x |
| `03-proof-theory.md` | Tableaux, rules, derivability | 3.x |
| `04-metatheory.md` | Soundness, completeness, decidability, compactness, translations | 4.x |
| `05-generative-tier.md` | Optional generative interface, isolated from chapters 1–4 | 5.x |

Canonical statements use the following form:

```markdown
**Definition 2.3 (Nullivant valuation).** `[VERIFIED]`
Let … Then …
> *Lean:* `Nullivance.Semantics.nullivantValuation` · *DR:* DR-0003 · *Depends on:* Def 1.2, Def 2.1
```
