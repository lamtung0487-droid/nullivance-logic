# DR-0188 — Current-source Lean coverage and corrected axiom accounting

22 November 2026 (Asia/Saigon). Parent: DR-0187 / aa1199b.
Infrastructure and documentation repair before further mathematical extensions.
No core semantics, theorem statements, or proof axioms are changed.

## Finding and repair

The prior root reached 159 of 198 library modules. Thirty-nine modules, including
both DR-0187 modules, were only built by explicit milestone commands. Their
previous individual checks are not evidence that future default builds cover
them. All 39 are now imported from Nullivance.lean.

`scripts/Verify-LeanResearch.py` is a separate current-source gate. It checks
the transitive import graph against every library .lean file, rejects missing
coverage and proof placeholders, runs lake build, then discovers and executes
ALL top-level Lean entry points except Nullivance.lean and lakefile.lean. Thus
adding a module without a root path fails; adding a top-level audit schedules it
automatically. This deliberately does not claim that each theorem has a bespoke
regression example or that every file outside these documented source locations
is covered. Files under .lake are dependency artifacts, not project sources.

Each run has a fresh output directory, an input SHA-256 map including Lean
sources, dependency pins and gate scripts, exact command exit codes, and raw-log
hashes. Source/inventory changes during execution prevent a passed receipt.
Nonzero commands and sorryAx diagnostics fail. Existing native-decision
dependencies are flagged, NOT treated as ordinary logical axioms and NOT
blanket-rejected as though all historical computational examples were invalid.
This is a scoped source/build gate, not a compiler/hardware proof or an audit of
every transitive axiom of every declaration.

Root CI now runs the gate's negative controls and the full current Lean gate
before the existing publication gate. The immutable published DR0149-r3 source
ZIP and PDFs are not changed. A current-source pass is not a fresh paper review
or publication receipt. README and WORKFLOW distinguish these scopes.

## Item 2.97

The general `analyzeRelationalEqualityROBDD_sound` theorem uses only propext,
Classical.choice and Quot.sound. The concrete transitivity example
`equalityTransitivityBoundary_theory_repaired` additionally uses
`equalityTransitivityEqBool_theory_tautology._native.native_decide.ax_1_1`.
The old common three-axiom annotation was overbroad. It is corrected without
changing either proof. A dedicated AxiomBoundaryValidation.lean prints four
relevant dependencies, including the general theorem and computational examples.
The claim ledger is regenerated; numbered statements/statuses are not promoted.

## Verification

Reproduce from repository root:

```powershell
python scripts/Test-LeanResearchGate.py
python scripts/Verify-LeanResearch.py --jobs 2
```

Seven negative/control tests passed: transitive coverage and audit discovery;
unimported module rejection; commented import rejection; placeholder rejection;
required audit absence; source-byte mutation; and command/sorry-axiom failure.
Full gate PASSED: 198/198 library modules reachable, 43/43 audit files passed,
45/45 commands exited zero (version, default build, 43 audits). Lean 4.32.1;
default build completed 3197 jobs. Receipt and raw logs:
`output/lean-research/20261122T075837Z-a1a7026f/receipt.json`.
The receipt binds exact source and log hashes. All 243 preexisting input files
other than the deliberately changed root were byte-identical to the F baseline.
Claim-ledger regeneration produced the same content; original UTF-8 BOM/LF
format was restored and its bytes match the baseline, so it needs no commit.

## Boundaries and next work

This repair is a prerequisite to the next research step, not a new mathematical
result. Checkpoint claims concern the Lean source functions and their semantics,
not an independently implemented storage system. The unified recognition account
will use nonempty compatible-state sets and universal forcing; it must preserve
the distinction between four-valued evidence and factive certification.

The shared-manager `npl_goal_next` call timed out in this turn. No lease or
manager-side completion was obtained. Local verification and commits must not be
reported as manager evidence acceptance. No push or publication is authorized.
