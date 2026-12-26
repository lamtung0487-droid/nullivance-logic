# Nullivance · DR-0197 · alphaXiv revision 3

Article: https://www.alphaxiv.org/abs/2612.nullivance-logic-threshold-certificatesv3
Verified PDF SHA-256: 46e80c4c961158ba260b6865875f7c0e28771df982309037b4a8beb88843b4e4
Source: https://github.com/lamtung0487-droid/nullivance-logic/tree/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c
Original evidence and enumeration: https://github.com/lamtung0487-droid/nullivance-logic/tree/5d5b735b8ad399bb55355f356af332278e081cbf/publications/DR0197-v2

Build in this directory: python -B figures.py (ReportLab including the Vera fonts),
then run pdflatex -no-shell-escape Nullivance-DR0197-v3.tex twice.
PDF creation timestamps and toolchain differences may change binary output.

After lake build in the pinned Nullivance/ project, invoke lake env lean with
the absolute path to PrintedExamples.lean, then to Examples.lean (also prints
19 dependency reports). These are supplementary checks, not edits to the library.
The archived DR0149-r3 collection has its own citation identity and is not v3.
The prior GitHub workflow on 5d5b735 passed the current Lean step but failed
the old collection editorial metadata check. Do not conflate those steps.
