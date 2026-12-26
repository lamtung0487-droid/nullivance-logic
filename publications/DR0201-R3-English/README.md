# Foundations of Nullivance · R3 English edition

Trinh Tung Lam · [Read the English PDF](Nullivance-Foundations-R3-EN.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.nullivance-foundationsv2)

**From Two Evidence Channels to State-Changing Measurements.** This is an English translation of the 47-page [Vietnamese R3 monograph](../DR0201-R3-V-RC1/Nen-tang-Nullivance.pdf), not a new set of mathematical results. The page numbers, figures, 24 references and 124 Lean index entries correspond to that edition. The original [DR-0201 release](https://doi.org/10.5281/zenodo.25647540) contains the Vietnamese original, Paper V and reproducibility bundle, not this translation. The DOI printed in the English PDF points to those source materials.

- English PDF SHA-256: `126baeb40e7718e506d2b3bb1523ea79cf6f6bb2b38e055deefc3221ce29a79f`.
- [Proof sources, logs and reproduction instructions](../DR0201-R3-V-RC1/README.md) use Lean 4.32.1 and library commit `55bc550`. This translation does not modify the proofs. AI assisted with writing and translation; the checks are not external peer review.
- Read the Markdown source here. To typeset a **working copy** on Windows, use Python 3.11, ReportLab and the fonts listed in render.py. Run `python -B render.py` in the copy; the script regenerates the PDF. Fonts and software versions can affect output bytes.
- In this directory run `python -B -m pytest -p no:cacheprovider test_edition.py` with pytest, PyMuPDF, requests and beautifulsoup4. Local tests inspect structure, log indices, selected policy cutoffs, glyphs and links, not semantic equivalence of prose. For the publication-time network check, set R3_PUBLIC_VERSION to v2; this check assumes v2 is still current. Use the archived PDFs, not a re-typeset copy.
