# Nullivance Logic · DR-0197 · alphaXiv v2

**Exact Threshold Certificates and the Limits of Measurement Summaries**
Trinh Tung Lam · December 2026

[Article](https://www.alphaxiv.org/abs/2612.nullivance-logic-threshold-certificates) · [PDF](Nullivance-DR0197-v2.pdf) · [TeX](Nullivance-DR0197-v2.tex) · [Lean source ZIP](https://github.com/lamtung0487-droid/nullivance-logic/archive/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c.zip) · [Verification evidence](verification.zip)

V2 adds direct code links, clarifies attribution to the public archive, and
expands reproduction instructions. It does not revise the mathematical results.
The pinned revision [`0fc2734159f0e3219fc9e3179788e9a2ab45ea1c`](https://github.com/lamtung0487-droid/nullivance-logic/tree/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c)
contains the full source tree through DR-0197. This companion was added later:
download it separately if using the pinned ZIP.

## From a claim to the proof

| Question | Lean source |
| --- | --- |
| When do two endpoint bit patterns suffice for every signed test? | [exact_iff_patterns](https://github.com/lamtung0487-droid/nullivance-logic/blob/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c/Nullivance/Nullivance/RecognitionThresholdPatterns.lean#L98) |
| How is the enclosing box derived from a table of alternatives? | [Table hull](https://github.com/lamtung0487-droid/nullivance-logic/blob/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c/Nullivance/Nullivance/RecognitionTableHull.lean) |
| What if rows constrain **one** state instead? | [Intersection](https://github.com/lamtung0487-droid/nullivance-logic/blob/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c/Nullivance/Nullivance/RecognitionJointCheck.lean), [conflict certificates](https://github.com/lamtung0487-droid/nullivance-logic/blob/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c/Nullivance/Nullivance/RecognitionJointCertificates.lean) |
| Can we append rows and restart? | [Append](https://github.com/lamtung0487-droid/nullivance-logic/blob/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c/Nullivance/Nullivance/RecognitionJointAppend.lean), [restore](https://github.com/lamtung0487-droid/nullivance-logic/blob/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c/Nullivance/Nullivance/RecognitionJointRestore.lean) |
| Does a summary identify the original history? | [Counterexample and first discrepancy](https://github.com/lamtung0487-droid/nullivance-logic/blob/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c/Nullivance/Nullivance/RecognitionArchiveHistory.lean) |

The criterion assumes a nonempty compatible set, a fixed threshold and a finite
vocabulary. Restart correctness does not imply historical authenticity. The
byte comparison needs an independent reference. Costs count modeled operations,
not processor time. See the [decision records](https://github.com/lamtung0487-droid/nullivance-logic/tree/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c/docs/decisions) for the wider project.

## Reproduce

Use Git, Python 3.11+ and elan (Lean 4.32.1). Preserve LF and the manifest.
From a clone at the publication revision, run:

```sh
python -B publications/DR0197-v2/verify.py
python -B publications/DR0197-v2/check_patterns.py
cd Nullivance
lake exe cache get
lake build
lake env lean ThresholdPatternValidation.lean
lake env lean ArchiveHistoryValidation.lean
cd ..
python -B scripts/Test-LeanResearchGate.py
python -B scripts/Verify-LeanResearch.py --jobs 5
python -B scripts/Test-ArchiveHistory.py
```

The cache fetch is optional; dependency installation needs network access.
The independent two-atom enumeration prints `166 81 17040 48495`. It is a
cross-check, not the proof. The file test includes `same-summary` at row 2,
offset 0, expected 60, actual 50, cost 14 (zero-based positions).

[verify.py](verify.py) also accepts a local path to the pinned ZIP or an
extracted source tree. It compares 285 input hashes and 62 command logs per
receipt. This integrity check is **not** a Lean rerun or a signature.
[verification.zip](verification.zip) contains the original run (6 December UTC,
7 December in Vietnam) and the 20 December rerun. Both cover 218 library
modules and 60 audit entry points; the two extra commands check Lean's version
and build. The original folder also contains two supplementary test logs.
Native dependencies are reported separately in AxiomBoundaryValidation and
LibraryTrustValidation; do not infer a uniform three-axiom result across the project.

## Version and citation

Cite the article and the source commit above for this extension. The earlier
[public Zenodo collection DR0149-r3](https://zenodo.org/records/24058589)
contains the three foundational reports and their own source archive.
Its DOI [10.5281/zenodo.24058589](https://doi.org/10.5281/zenodo.24058589)
does **not** identify the DR-0197 software or article.
