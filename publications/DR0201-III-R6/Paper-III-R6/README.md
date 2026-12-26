# When Can Short Certificates Be Found? Threshold Search in the α/Θ Model — Paper III, R6

Internal prepublication manuscript, 26 December 2026. Not a submission or an external review.
Read III.pdf; III.tex is the English source. See REVIEW-VI.md for the scope audit.
The local proofs are separate from the published R3 files. No change to library axioms,
frames, semantics or the recognition target. FoundationProfile.lean is the exact R3 supplement.
The public R3 archive (not this paper) is https://doi.org/10.5281/zenodo.25649569 .

## Replay

Use a fresh checkout of https://github.com/lamtung0487-droid/nullivance-logic at
55bc55003e7e7aa652fbe6ceb21f2c67f5b55e1a (library), or
54dd538969a85523f25bc6ba21dc1c1fd32a4d2a (same Lean tree plus publications).
Keep this unpacked directory outside the library module tree.
With Python 3.11, elan, the pinned Lean 4.32.1 toolchain and dependency cache available:

0. From this directory run `python -B check_files.py` before replay. The manifest detects
   diverging copies, not modification by a party able to replace the manifest.
1. From the project root run `python -B scripts/Verify-LeanResearch.py --jobs 2`.
   This includes lake build and all top-level audits, including ResearchValidation.lean
   and RecognitionValidation.lean. See evidence/receipt.json and the matching raw logs.
   Two pre-existing entry points, AxiomBoundaryValidation and LibraryTrustValidation,
   report native dependencies. This is not a whole-library three-axiom claim.
2. From this directory run `python -X utf8 -B verify.py "path/to/project"`.
   This builds FoundationProfile.olean locally and CutRecognition.olean locally, then builds PositiveNoise, Review and SearchKernel and Search, then checks Audit.lean.
   It verifies 84 + 35 + 48 + 15 + 4 + 25 + 14 = 225 named axiom reports against the standard allowlist.
   The reports include helpers. Counts refer to axiom reports, not original research results.
   The prepare and quick options are for development, not final verification.
3. Run `python -B crosscheck.py` for exact rational checks (standard library).
4. Run twice: `pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape III.tex`.
   TeX timestamps may vary. SHA256SUMS.txt identifies the original package files;
   check it before rebuilding. The receipt is evidence of the run, not a proof oracle.

Theorems 1–3 recapitulate R3. Theorems 4–9 (including Lemma 5) concern stored
reports. Search by the names in §13. The product prior is represented by two
independently chosen pairs of subtypes in Rows; obs and target call the actual
R3 readings and original GenState.Quasivant. The correlated prior is not a Grid.
Theorems 10–12 are Paper III's bounded-error analysis, not part of the public monograph.
For the arbitrary-prior quantifiers see controller_gap, Filterable and Blocks.
For the realizable two-branch protocol see driver, online_gap and race_cost.
For the critical-radius result see finer_menu, one_radius, readings_range, possible_radius
and tuned_gap. Numerical examples and cost interpretation are detailed in REVIEW-VI.md.
No licensed external PDF or user credential is required.

Review.lean adds fixed_blocks_iff, tri_local and tri_no (local versus schedulable),
strict_comparator, driver_budget and critical_cut. No R3 Lean file was edited.
See CLAIM.md for the statement map and REVIEW-VI.md for priority limitations.
Run python -B boundary.py and python -B spectrum.py for independent finite checks. test_bundle.py and pack.py
are authoring tools; repacking expects the original sibling evidence directory.
For reader replay, use steps 0–4 above, not the authoring scripts.

## Retained from R5

The central results are now the Main Theorem and Search Criterion of Section 9.
The four earlier Lean files are retained unchanged. SearchKernel.lean is a
standalone Lean Std module. It takes a stream of Boolean pairs and a finite
window; the real observations are not passed to the search loop. Search.lean
connects that loop to GenState.Quasivant. See short_cert, least_menu, controller_iff,
finds_iff, scan_complete, exported, path_lower and palette_barrier.
The two threshold bits are observations; producing exact comparisons and supplying
an enumeration of the rim are separate assumptions.

## R6 — adversarial checks

All six R5 Lean files are byte-identical. Audit.lean imports Search.lean.
The 14 new checks cover splice-closed covers, arbitrary local Boolean questions,
a certificate using the actual pair of observed bits, and the failure of finite
positive verification on all fast rational names when the rim is nonempty.
Names approximate the stored report, not the hidden state. For limitations,
including the proof on paper relating these facts to algorithms, see §9 and §13.
The package has no automatic dependency on R5, an API or a remote evaluator.
