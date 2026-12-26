# When Can Short Certificates Be Found? Threshold Search in the α/Θ Model

Trinh Tung Lam · Nullivance Paper III · English preprint, R6 · 26 December 2026

[alphaXiv](https://www.alphaxiv.org/abs/2612.nullivance-threshold-search) · [Zenodo DOI: 10.5281/zenodo.25652938](https://doi.org/10.5281/zenodo.25652938) · [Public download checks](public-sync.log) · [GitHub Actions for the source commit](https://github.com/lamtung0487-droid/nullivance-logic/actions/runs/51928350516)

[Read the paper](Paper-III-R6/III.pdf) · [Download all R6 files](Paper-III-R6.zip) · [Theorem-to-proof index](Paper-III-R6/CLAIM.md) · [Reproduction instructions](Paper-III-R6/README.md)

Can a short certificate exist for every report even when no single procedure can always find one? Section 9 gives a precise answer for correlated states with bounded errors. It separates the existence of two local bits, a terminating search, a common finite menu and what is possible with rational approximations. The measurement is fixed; this is not the state-changing protocol of Paper V.

The R6 archive and its unpacked copy preserve the reviewed files byte for byte, including their draft labels and the internal review note. This is a public preprint, not an assertion of external peer review. AI assisted with research, Lean formalization, checks and writing.

## Verification

Start with the [pinned base library](https://github.com/lamtung0487-droid/nullivance-logic/tree/55bc55003e7e7aa652fbe6ceb21f2c67f5b55e1a/Nullivance). The seven Lean supplements are not part of its default build. From the unpacked folder, run `python -B check_files.py` before replaying the proofs. See [base receipt and 66 logs](Paper-III-R6/evidence/receipt.json), [supplement verifier](Paper-III-R6/verify.py), [new checks](Paper-III-R6/Audit.lean) and [package tests](package-tests.log). The 225 supplement axiom reports include helpers; they are not a count of original results. Two base audits report native dependencies.

SHA-256:

- English PDF: `38b6844e790fc91c9f4c5cf104dc0df21b99878c344bc6f1ad6b9373951cd9e9`
- Full supplement ZIP: `c042356cf13f1cb15a9deb934cc5d82d205b8e07765ece24b714f212932cfc7c`

The [previous collection](https://doi.org/10.5281/zenodo.25649569) contains Foundations R3 and Paper V, not Paper III.
