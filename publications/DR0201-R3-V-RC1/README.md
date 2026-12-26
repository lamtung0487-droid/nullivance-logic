# Nullivance · Foundations R3 and Paper V

Trinh Tung Lam · 26 December 2026 · DR-0201 · RC1 · Preprints, not externally peer-reviewed

**Cite this collection:** [Zenodo DOI 10.5281/zenodo.25647540](https://doi.org/10.5281/zenodo.25647540)

- [R3 on alphaXiv](https://www.alphaxiv.org/abs/2612.nullivance-foundations) — Nền tảng của Nullivance: Từ hai kênh bằng chứng đến phép đo làm đổi trạng thái.
- [Paper V on alphaXiv](https://www.alphaxiv.org/abs/2612.nullivance-state-changing-measurements) — Recognizing an Initial Property from State-Changing Measurements: Sharp Budgets and Retention under Bounded Errors.
- [Frozen publication files](https://github.com/lamtung0487-droid/nullivance-logic/tree/9465b597722ac5105b761da0e7f5d20b0b2ce097/publications/DR0201-R3-V-RC1). The PDFs on GitHub, Zenodo and alphaXiv were compared byte for byte. The ZIP on GitHub and Zenodo had the same SHA-256 at publication. The PDFs have descriptive filenames on Zenodo.

[Chuyên khảo nền tảng (tiếng Việt, 47 trang)](Nen-tang-Nullivance.pdf) · [Paper V (English, 8 pages)](V.pdf) · [Full reproducibility ZIP](Nullivance-R3-V-RC1.zip) · [Claim-by-claim review (Vietnamese)](PHAN-BIEN.md)

**What survives a measurement?** The monograph separates support and opposition, hidden structure, and the observations actually available. Paper V asks whether an initial label can still be identified when reading changes the specimen. The budget criterion is exact in the gain-and-permutation model. For simultaneous mixing, it gives comparison bounds and a sharp example, not a general decision rule. Sections 20–28 of the monograph and Paper V share results. They are not independent replications.

**Phạm vi.** Bản tiếng Việt đặt hệ logic và lý thuyết nhận biết trong cùng một chuyên khảo. Bài V trình bày riêng động lực thay đổi trạng thái. Hai bản không thay thế bài về chứng nhận ngưỡng và lịch sử đo. Công cụ AI hỗ trợ nghiên cứu, hình thức hóa và soạn thảo.

## Proofs and reproducibility

The ZIP contains [the exact source tree](https://github.com/lamtung0487-droid/nullivance-logic/tree/55bc55003e7e7aa652fbe6ceb21f2c67f5b55e1a) as DR0201-source.zip, both papers, editable sources, checksums and verification evidence. Extract the outer archive into its own directory; follow its README.md. Run the included package.py with --check and the original ZIP path to verify the bundle offline. Building Lean from a clean machine may require fetching the pinned dependencies.

- [FoundationProfile](FoundationProfile.lean) and [DynamicIndex](DynamicIndex.lean): theorem types and dependencies for the monograph's L/M indices.
- [MixedGap](MixedGap.lean): an outer test that fails even though the mixed device admits a winning policy.
- [PrintedPolicy](PrintedPolicy.lean): the specific four-read strategy printed in both papers.
- [Supplement checks](audit.py) and [independent numerical tests](checks.py). These files belong to the review supplement, outside the frozen library.

Lean 4.32.1: 230 modules, 64 audit files and 66 successful commands. The 128 supplemental dependency reports use only standard logical axioms. The full library has separately inventoried native dependencies. The public copy redacts a workstation name in the PDF build trace only; the PDFs, Lean sources and verification logs are unchanged. See [artifact hashes](SHA256SUMS.txt).

Earlier collection: [DR0149-r3](https://doi.org/10.5281/zenodo.24058589). Earlier article: [Exact Threshold Certificates and the Limits of Measurement Summaries](https://www.alphaxiv.org/abs/2612.nullivance-logic-threshold-certificates).
