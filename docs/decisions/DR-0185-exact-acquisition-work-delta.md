# DR-0185 — Exact work difference for accumulator acquisition

21 November 2026 (Asia/Saigon). Parent: DR-0184, commit 1ab6657.
Separate proof/specification module, no algorithm or core semantic change.
Scoped local Lean verification; not a fresh full publication release gate.

## Claim card

Question: does DR-0183's accumulator implementation ever reduce the declared
work counter relative to DR-0182, and what is their exact input-dependent gap?

Model: the existing immutable candidate ByteArray, fixed total source of indexed
byte/EOF/pending/failure events, byte budget B and downstream N,D validation caps.
No empirical source honesty, compiler behavior or machine timing is assumed.
Observation and acceptance semantics are unchanged. This is cost analysis of
two already result-equivalent implementations, not a new recognition principle.

Candidate statement: on non-export outcomes the two work counters are equal;
on successful acquisition of L bytes the accumulator pays exactly L+1 extra
units. The same gap survives full restoration. Test empty successful export,
matching malformed bytes, late failure and admission refusal to prevent
conflating zero length with rejection or byte agreement with checkpoint validity.

## Definition and seven checked statements

Module: `Nullivance/Nullivance/RecognitionAcquisitionWorkDelta.lean`.
Namespace: `Nullivance.Recognition.AcquisitionWorkDelta`.

`surcharge rev result` is 2*length(rev)+length(xs)+1 when result is verified(xs),
and zero on limited/different/error. It is a specification observer of the old
scanner's result, not an added runtime operation or hidden free computation.
The internal reversed prefix term accounts for its later export; public checks
start with rev=[] and all counters zero.

1. `loop_work`: for arbitrary index, budget, prefix and incoming R,M,W,
   accumulator.loop.work = W + routed.scan.work + surcharge(rev,routed.result).
2. `check_work`: accumulator.check.work = routed.check.work +
   surcharge([],routed.check.result), including candidate admission refusal.
3. `check_work_le`: routed.check.work <= accumulator.check.work for ALL inputs.
4. `verified_extra`: if acquisition verifies xs, accumulator.check.work =
   routed.check.work + length(xs)+1.
5. `no_export_equal`: if no xs is returned as verified(xs), the checker work
   counters are equal. Unlike a zero-length test, this excludes empty success.
6. `run_work`: the exact public surcharge also equals the full restoration
   work difference, for arbitrary reference/history and N,D caps.
7. `run_work_le`: routed.run.work <= accumulator.run.work for ALL inputs.

Thus, under these declared cost units, the accumulator never uses LESS work.
When it exports bytes it uses strictly more, even if downstream validation
rejects those bytes as malformed. This is not a theorem that all tail-recursive
algorithms are slower or that the machine/runtime takes longer.

## Proof argument and accounting scope

Budget induction generalizes all internal counters and reversed prefix. Terminal
error/cap branches have the same work. EOF failure has the same exhaustion test
cost. EOF success invokes DR-0183 export_exact: export contributes 2A+1 for
incoming prefix length A, whereas the old scanner returns an empty suffix.

On a matching byte, split the recursively scanned result. With no export, both
paths charge 5+byteTestWork and the induction gap is zero. With export, the new
matching step charges 5+byteTestWork while the old attachment charges 6+testWork;
the new reversed prefix gains one byte, hence two future export units. The net
gap increases by one. On mismatch, TailDrain.loop_exact and drain_exact expose
identical status-only work; that drain never produces verified bytes.

Public admission adds identical work in both implementations or refuses both
with work 3. The existing result-equivalence theorem makes downstream branch,
payload and ByteWire.restore work identical, so composition preserves the gap.

No cost definition is changed. Units remain those of DR-0182/0183: declared
source query/fuel/event/route/test/cons/export-shape operations. Excluded are
counter arithmetic bit cost, source callback internals, real I/O, native calls,
record allocation, compiler reuse, garbage collection and physical stack/heap.
DR-0184's exact allocation statements still hold independently. Equal rejection
work does not imply equal construction counts: the eager prefix can allocate
nodes before a later rejection even when both work counters agree.

## Ten kernel checks

`AcquisitionWorkDeltaValidation.lean` checks:

- surcharge(empty success)=1 versus surcharge(different)=0, plus nonempty prefix;
- empty successful acquisition:12 versus11;
- three-byte success:51 versus47;
- three-byte late mismatch:40 versus40;
- short EOF after two matching bytes:34 versus34;
- matching byte then pending:18 versus18;
- mismatching byte then failure:18 versus18;
- admission rejection:3 versus3, and byte-cap exhaustion after match:18 versus18;
- matching byte255 but malformed downstream:full work35 versus33;
- valid six-byte checkpoint:full work165 versus158, identical accepted state.

These boundary checks complement the universally quantified proofs; they do not
establish real-world performance or authenticate external bytes.

## Reproduction

Pin: leanprover/lean4:v4.32.1. From
`C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`:

    lake build
    lake build Nullivance.RecognitionAcquisitionWorkDelta
    lake env lean AcquisitionWorkDeltaValidation.lean
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean AllocationTraceValidation.lean
    lake env lean AccumulatorAcquisitionValidation.lean
    lake env lean RoutedAcquisitionValidation.lean
    lake env lean TailDrainValidation.lean

All nine final commands exit 0. Default build:2166 jobs; explicit module:2145.
Explicit build/audit is required because the default root does not import this
separate module. Seven axiom reports contain only propext, Classical.choice,
Quot.sound. All ten kernel-decided examples pass. Final logs have no diagnostics;
new-source scan has no proof holes, custom axioms, native_decide or ofReduceBool.

Development correction: the first proof passed with a tactic-style warning.
A cleanup introduced redundant omega calls after goals had already closed;
explicit constructor branches repaired that script error. No mathematical
statement or cost definition was weakened. Only final passing runs are evidence.

Logs: `output/dr0185-acquisition-work-delta-2026-11-21/`, files build.log,
module.log, audit.log, ResearchValidation.log, RecognitionValidation.log,
AllocationTraceValidation.log, AccumulatorAcquisitionValidation.log,
RoutedAcquisitionValidation.log, TailDrainValidation.log.

SHA-256:

- module: `891da665d60a4b75ea707641f6e3286b2472954a8497adf042de911856d2862f`
- audit: `41fe8093c45faa565a3cf25112a2892503d697d15834faaf7e7c5d4e107d40ca`

The 237 prior tracked Lean/config files match byte-for-byte between C and F.
Testing was in C, not an independent F rebuild. The three new source/audit/report
files and nine logs are synchronized to F with hash checks; only those three new
files form the commit. Existing dirty work, algorithms, axioms and publication
artifacts remain untouched. No plugin invocation, push, publication or purchase.

## Remaining obligation

The exact work-difference obligation is closed for these two implementations
under their declared units. A peak-live-data model is still needed to assess
whether the accumulator has a space advantage despite its extra constructions
and work. Machine-level claims require compiler/runtime evidence. Source
authenticity, feasible history and unrestricted infinite recognition remain
separate boundaries; no claim of complete logic or cognition follows.
