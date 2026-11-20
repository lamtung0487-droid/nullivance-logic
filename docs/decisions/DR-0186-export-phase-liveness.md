# DR-0186 — Export-phase liveness under explicit retention policies

21 November 2026 (Asia/Saigon). Parent: DR-0185, commit 95958ae.
Separate abstract instrumentation module; no existing algorithm/core change.
Scoped local Lean verification, not a full publication release gate.

## Claim card

Question: can equal export results and work/allocation counters hide different
peaks in the number of live list nodes, depending on retained input references?

Scope: ONLY the reversed-prefix export phase of DR-0183. Input rev and initial
output tail out are finite lists. List-node identity, address space and GC are
not represented by Lean lists here. We explicitly choose an abstract liveness
policy and prove its arithmetic, not a physical heap semantics or compiler fact.

The intended interpretation assumes input-chain nodes and output-chain nodes
are disjoint, with an optional pinned original input chain containing the current
input suffix. A positive retained parameter represents that original chain's
size, not an additional disjoint chain to be summed with the suffix. Its union
with the suffix has size max(retained,length(suffix)). This interpretation must
not be applied to arbitrary alias graphs or structurally equal lists without
separate node-identity/ownership evidence. That evidence is NOT proved here.

Candidate counterexamples: empty input, singleton transient overlap, nonempty
output tail, pinned roots beyond the current suffix, and incoming counters that
count constructions but do not determine current liveness.

## Instrumentation and policy

Module: `Nullivance/Nullivance/RecognitionExportLiveness.lean`.
Namespace: `Nullivance.Recognition.ExportLiveness`.

`tracked retained rev out reads made work` returns the original export receipt
and an abstract peak. It follows exactly the existing export recursion:

- Empty rev: same verified(out) receipt, work+1, peak=retained+length(out).
- Nonempty rev of length A: recursively export its tail onto x::out, with the
  same made+1/work+2 counters. Peak is max of the recursive peak and
  max(retained,A)+length(out)+1.

The last +1 counts the new output cons BEFORE the old input head is released.
This ordering is part of the chosen model, not a claim about Lean's optimizer.
With retained=0, the consumed head becomes unreachable at the recursive call.
With retained>=A, the original chain remains pinned even after export finishes.
The input candidate ByteArray, source closure, receipts, counters, stack frames,
allocator headers and collector delay are outside this list-node model.

The tracked function is an analysis instrument, not a replacement installed in
production check/run. Its arithmetic/max computations have no claim of being
free in a real execution. The first receipt projects the ORIGINAL cost units;
it does not measure the instrumentation's own execution overhead.

## Five checked theorems and proof

1. `result_eq`: the entire receipt projection is identical to exportBytes for
   every retained count, rev/out and incoming counters. Thus result bytes/order,
   source-read count, construction count and original work counter all agree.
2. `released_peak`: retained=0 gives A+O+(if rev=[] then 0 else 1), where A and O
   are incoming list lengths. In particular the singleton peak includes overlap.
3. `pinned_peak`: assuming A<=retained, peak=retained+O+A.
4. `fresh_export`: with out=[], the unpinned peak is A+(if empty then 0 else 1),
   whereas pinning the original A-node input yields exactly 2A.
5. `pinned_not_less`: pinning that original input never decreases this peak.

All proofs induct over rev. Receipt projection is the old export recursion.
For released input the A+O sum is invariant at recursive boundaries; nonempty
steps additionally expose one transient cons. For pinned input the retained
chain stays fixed while the output grows by one each step. Its maximum is the
terminal retained+O+A, also bounding every transient. The A<=retained hypothesis
is essential to this pinned formula and is preserved on suffixes.

These equations establish a distinction missing from cumulative construction
counts: a six-node export may peak at 7 or 12 under the two retention policies,
even while both return the same payload and identical receipts. An incoming
made counter of 6 becomes 12 in both cases; it is not the peak counter.

## Seven kernel examples

`ExportLivenessValidation.lean` checks empty input/output; a singleton with peak2
under both policies; three-node export with peaks4 versus6; nonempty tail [8,9]
with nonzero read/made/work counters (peaks6 versus8 and ordered payload);
retained5 with a three-node suffix (peak8); empty suffix with retained5 and
two-node output (peak7); and six-node export with peaks7 versus12 and made12.

## Reproduction and evidence

Pin: leanprover/lean4:v4.32.1. From
`C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`:

    lake build
    lake build Nullivance.RecognitionExportLiveness
    lake env lean ExportLivenessValidation.lean
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean AccumulatorAcquisitionValidation.lean
    lake env lean AllocationTraceValidation.lean
    lake env lean AcquisitionWorkDeltaValidation.lean

All eight final commands exit 0; default build2166 jobs, explicit module2144.
The separate module requires explicit build/audit beyond the default root.
Five axiom reports use only subsets of propext, Classical.choice, Quot.sound.
Seven kernel-decided examples pass; final logs have no warning/error diagnostics.
New-source scan finds no proof holes, custom axioms, native_decide/ofReduceBool.

Development fixes: corrected indentation of an induction-hypothesis application,
normalized the cons-length hypothesis before arithmetic/rewrite, and removed
unused or redundant tactics. These were proof-script failures, not mathematical
counterexamples. No proposed formula or liveness policy was weakened to pass.

Logs: `output/dr0186-export-liveness-2026-11-21/`, containing build.log,
module.log, audit.log, ResearchValidation.log, RecognitionValidation.log,
AccumulatorAcquisitionValidation.log, AllocationTraceValidation.log,
AcquisitionWorkDeltaValidation.log.

SHA-256:

- module: `728c390b307cd8037af2ac5ba8447f2064871824af2a599b25c79eef14cc537a`
- audit: `f667fece60359dff1a73638513960c97f28e506b4255c69c5a8614242ae4c982`

The 239 prior tracked Lean/config files match byte-for-byte C/F. Tests run in C,
not a fresh independent F rebuild. New module/audit/report and eight logs are
copied to F with byte-hash verification; only those three new files are committed.
Preexisting dirty work, core axioms/semantics, operational callers and publication
artifacts are unchanged. No plugin call, push, publication or purchase.

## Remaining obligations

This closes only the export-phase abstract retention-policy calculation and
its receipt correspondence. It does NOT prove a complete acquisition/restoration
peak, the actual runtime's retention policy, an advantage over DR-0182's stack,
or RAM/GC behavior. Next: connect the profile through acquisition, mismatch
discard and status drain, then separately justify ownership/alias assumptions
if making any machine-memory claim. Byte authenticity, feasible recognition
histories and unrestricted infinite recognition remain distinct open boundaries.
