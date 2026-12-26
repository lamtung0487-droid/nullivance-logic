# Nullivance Logic (NPL)

[![Paper IV v3, Paper III R6, R3 (EN/VI) and Paper V](https://zenodo.org/badge/DOI/10.5281/zenodo.25659162.svg)](https://doi.org/10.5281/zenodo.25659162)

Nullivance is a research programme in mathematical logic with a Lean 4
formalization. The repository contains a propositional two-channel logic, a
finite-domain quantified extension, canonical mathematical documentation, and
manuscripts on foundations, threshold certificates and active recognition.

## Paper III · Threshold search in the α/Θ model · R6

[Paper III on alphaXiv](https://www.alphaxiv.org/abs/2612.nullivance-threshold-search) ·
[Zenodo archive](https://doi.org/10.5281/zenodo.25652938) ·
[When Can Short Certificates Be Found? (English PDF)](publications/DR0201-III-R6/Paper-III-R6/III.pdf) ·
[Lean proofs, verification logs and reproduction guide](publications/DR0201-III-R6/) ·
[Download the R6 bundle](publications/DR0201-III-R6/Paper-III-R6.zip)

Paper III distinguishes having a short certificate for each stored report from
having one strategy that can always find it. It also separates exact threshold
queries from access to increasingly accurate rational approximations.

## Foundations R3 and Paper V · DR-0201

[Zenodo: R3 in English and Vietnamese, Paper V and sources](https://doi.org/10.5281/zenodo.25649569) ·
[Original R3 (VI) and V archive](https://doi.org/10.5281/zenodo.25647540) ·
[R3 in English on alphaXiv](https://www.alphaxiv.org/abs/2612.nullivance-foundationsv2) ·
[Paper V on alphaXiv](https://www.alphaxiv.org/abs/2612.nullivance-state-changing-measurements)

[English monograph (PDF)](publications/DR0201-R3-English/Nullivance-Foundations-R3-EN.pdf) ·
[English source and checks](publications/DR0201-R3-English/README.md) ·
[Vietnamese monograph (PDF)](publications/DR0201-R3-V-RC1/Nen-tang-Nullivance.pdf) ·
[Paper V (PDF)](publications/DR0201-R3-V-RC1/V.pdf) ·
[Lean proofs and verification evidence](publications/DR0201-R3-V-RC1/README.md) ·
[Reproduction archive](publications/DR0201-R3-V-RC1/Nullivance-R3-V-RC1.zip)

These preprints share results on state-changing measurements. Their
verification bundle pins the Lean library at `55bc550` and includes four
supplemental Lean files. The earlier DR0149-r3 collection remains available below.

## DR-0201 · Active recognition under bounded errors

The current Lean tree asks for a property
of the **original** state even when reading changes the state. Start with
[the noisy plane](docs/decisions/DR-0201-noisy-plane.md) and its
[Lean audit](Nullivance/PlaneRecognitionValidation.lean). The two-clear-time
criterion is exact for gain and permutation; simultaneous mixing has bounds
and a sharp four-read example, not a general solution. See also
[destructive tests](docs/decisions/DR-0198-destructive-recognition.md),
[cross-activation](docs/decisions/DR-0199-cross-activation.md),
[coupled steering](docs/decisions/DR-0200-coupled-steering.md) and
[limitations](docs/audits/DR-0200-referee-vi.md).

From the repository root with Python 3 and the pinned Lean toolchain:

```sh
python -B scripts/Test-LeanResearchGate.py
python -B scripts/Test-DestructiveRecognition.py
python -B scripts/Test-CrossActivation.py
python -B scripts/Test-CoupledRecognition.py
python -B scripts/Test-PlaneRecognition.py
python -B scripts/Verify-LeanResearch.py --jobs 1
```

The last command runs the build and top-level audits, producing a
source-bound receipt in `output/lean-research/`. The numerical comparisons
are finite cross-checks. Neither they nor Lean establish physical validity.

## Paper IV · DR-0197 · Exact threshold certificates and measurement histories

[alphaXiv v3](https://www.alphaxiv.org/abs/2612.nullivance-logic-threshold-certificatesv3) ·
[Zenodo archive](https://doi.org/10.5281/zenodo.25659162) ·
[Read the English v3 PDF](publications/DR0197-v3/Nullivance-DR0197-v3.pdf) ·
[v3 materials and examples](publications/DR0197-v3/) ·
[v3 bundle](publications/DR0197-v3/Nullivance-v3-materials.zip) ·
[Download verified sources (ZIP)](https://github.com/lamtung0487-droid/nullivance-logic/archive/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c.zip) ·
[Original proof guide, logs and previous edition](publications/DR0197-v2/README.md)

When can we discard correlations without changing a threshold decision?
For a fixed threshold and finite vocabulary, two attainable **bit patterns**
characterize agreement on all universal signed formula tests. The real
corners need not occur. For repeated observations of one state, a separate
checker intersects intervals or identifies conflicting source rows. A
summary sufficient for restarting need not identify the input history.

The [Lean project](Nullivance/) and [research decisions](docs/decisions/)
through DR-0197 are public. The checked source revision is
[`0fc2734`](https://github.com/lamtung0487-droid/nullivance-logic/tree/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c).
The Zenodo DOI below refers to the earlier collection, not this extension.

## Public Zenodo collection DR0149-r3 (9 November 2026)

Read the [three-part collection](RESEARCH_SNAPSHOT_DR0149.md):
[Part I — overview and recognition](papers/npl-research-2026/main.pdf),
[Part II — propositional foundations](papers/npl-core/main.pdf), and
[Part III — finite-domain quantified logic](papers/npl-finite-fo/main.pdf).
The [Vietnamese explanation](papers/npl-research-2026/TOM_TAT_VI.md),
[version history](papers/npl-research-2026/VERSION_HISTORY.md),
[claim-to-Lean review](papers/npl-research-2026/claim-review.md), and
[reproduction guide](papers/npl-research-2026/README.md) explain scope and evidence.

This consistently labeled collection covers DR-0001–DR-0149. It does not claim
unrestricted infinite-domain completeness or empirical cognition. Earlier online
records remain historical; current companion PDFs are revised collection editions,
not unchanged v0.7.1 copies. For this particular collection cite:
[10.5281/zenodo.24058589](https://doi.org/10.5281/zenodo.24058589).
The [publication manifest and verification evidence](publications/DR0149-r3/README.md)
identify the exact archived PDFs and source bytes.

## Archived software release

Release: **0.7.1** (2026-08-16). Contact: `lamtung0481@gmail.com`.

Canonical repository: <https://github.com/lamtung0487-droid/nullivance-logic>.
Archived release: <https://doi.org/10.5281/zenodo.21964600>.

## What is established

The canonical status of every numbered claim is recorded in `docs/`:

- `[VERIFIED]`: paper proof mirrored by a compiling, `sorry`-free Lean proof;
- `[PROVEN]`: complete paper proof, not yet mirrored completely in Lean;
- `[CONJECTURE]`: open;
- `[REFUTED]`: retained with a counterexample;
- `[DRAFT]`: not yet accepted.

The headline propositional soundness/completeness results and the finite-domain
quantified core completeness theorem are `[VERIFIED]`. The older head-sensitive
replay-certificate conjectures remain `[REFUTED]`; a separate
membership-selecting certificate is `[VERIFIED]`. See `docs/CLAIM_LEDGER.md` for
the complete inventory.

## Repository map

| Path | Role |
|---|---|
| `docs/` | Canonical definitions, theorems, design records, evidence matrix, and claim ledger |
| `Nullivance/` | Lean 4 library; the machine-checked mirror of the canonical core |
| `papers/npl-core/` | Propositional manuscript and PDF |
| `papers/npl-finite-fo/` | Finite-domain quantified manuscript and PDF |
| `papers/npl-research-2026/` | Research overview, certified recognition, and claim-to-Lean correspondence |
| `publications/DR0149-r3/` | Published-file hashes, verification report, and original/extracted-run evidence |
| `references/` | Shared bibliography and scoped literature-positioning record |
| `scripts/` | Reproducibility, verification, paper-build, and release-package gates |

## Reproduce and verify

For all **current Lean research**, including modules after DR-0149, run:

```text
python scripts/Test-LeanResearchGate.py
python scripts/Verify-LeanResearch.py
```

This separate gate checks root-import coverage and runs all current top-level
Lean audits, with source hashes and exit codes in `output/lean-research/`.
It does not update the archived DR0149-r3 collection or certify paper alignment.

For DR0149-r3, use Python 3.11+, Git, `elan`, LaTeX (`pdflatex` and `bibtex`),
and Poppler (`pdftotext`). See the [complete prerequisites and reproduction
guide](papers/npl-research-2026/README.md). The Lean toolchain and Lake dependencies
are pinned; do not run `lake update`.

From the repository root:
```text
python scripts/Verify-ResearchPublication.py
```

This gate checks the Lean build, four validation entry points, dependency/source
audits, packaging tests, and all three manuscripts. It writes a receipt binding
the checked inputs and outputs. The published source ZIP additionally contains
`SOURCE_MANIFEST.sha256`; the reproduction guide explains how to check that manifest
before and after a build. The repository itself is not the source ZIP.

## Packaging and historical release tooling

For the current collection, `python scripts/Package-ResearchPublication.py`
requires a valid complete verification receipt and creates a source ZIP with
SHA-256 evidence. The immutable published DR0149-r3 ZIP remains on Zenodo;
rebuilding PDFs with a different TeX/font environment need not reproduce identical bytes.

`Verify-Release.ps1`, `New-ReleasePackage.ps1`, `Verify-Archive.ps1`, `ARTIFACT.md`
and `RELEASE_CHECKLIST.md` document the earlier tagged software-release workflow.
Those legacy gates are not substitutes for the full DR0149-r3 collection gate.

## Citation and license

Citation metadata are in `CITATION.cff`. The repository is licensed under
CC BY 4.0; see `LICENSE`.
