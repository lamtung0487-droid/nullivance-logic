# DR-0184 — Exact allocation accounting for accumulator acquisition

20 November 2026 (Asia/Saigon). Parent: DR-0183, commit 68224a7.
Separate proof/specification module; no algorithm, axiom or core semantic change.
Scoped local Lean verification, not a new publication release gate.

## Claim card and observation boundary

Question: what exactly does the DR-0183 made counter count on each input,
including inputs rejected after constructing a matching prefix?

Model: immutable ByteArray candidate a, fixed total event source s, byte cap B.
Observation: indexed source bytes, byte comparisons, explicit EOF/pending/failure.
The theorem concerns the existing accumulator acquisition algorithm, not an
external allocator or an assumption about the honesty of the source.

Proposed identity: construction events = admitted matching prefix length +
successful exported payload length. A failed attempt has no exported payload,
but its speculative prefix construction cannot be retrospectively erased.
On success with L bytes, prove the stronger exact identity made = 2L.

Counterexample candidates: first mismatch, late mismatch, short EOF, pending,
failure after a match, zero cap, admission rejecting before the first query,
empty successful payload, and nonempty internal prefix with nonzero counters.
The tempting equation made = outputLength alone was already refuted in DR-0183;
this milestone supplies a universal replacement rather than repeating examples.

## Definitions and seven checked statements

Module: `Nullivance/Nullivance/RecognitionAllocationTrace.lean`.
Namespace: `Nullivance.Recognition.AllocationTrace`.

`matched a s b i` counts consecutive matching byte events starting at index i,
up to budget b. It stops at the first mismatching byte, EOF, pending or failure.
At zero budget it returns zero. It uses the existing byteTest, not a new notion
of byte agreement. `admittedMatches B a s` is that count at index zero if
candidate size <= B, and zero otherwise. Thus admission is accounted for.

`outputLength result` is the verified list length, and zero for every other
result. IMPORTANT: zero outputLength does NOT mean failure: verified([]) also
has length zero. It is an accounting projection, not a verdict classifier.

The definitions are executable structural recursions. They are specification
observers, not extra passes added to check/run. Evaluating them separately would
have a cost; no claim says those extra evaluations are free.

1. `matched_bound`: matched a s b i <= b for arbitrary candidate/source/index.
2. `loop_made`: with arbitrary reversed prefix rev and incoming counters R,M,W,
   loop.made = M + matched a s b i + outputLength(loop.result).
3. `check_made`: check.made = admittedMatches + outputLength(check.result).
4. `rejected_made`: if outputLength(check.result)=0, check.made=admittedMatches.
   Despite its short name, its hypothesis includes empty successful exports.
5. `verified_made`: if check returns verified(xs), made=matched a s B 0+length(xs).
6. `loop_verified_length`: if loop returns verified(xs), then
   length(xs)=length(rev)+matched a s b i.
7. `verified_twice`: if public check returns verified(xs), made=2*length(xs).

The public success hypothesis is NOT downstream checkpoint acceptance: matching
malformed bytes also satisfy this allocation statement. Existing DR-0183 semantic
equivalence, source agreement and downstream validation gates remain unchanged.

## Proof argument

Induct on remaining byte budget, generalizing source index, reversed prefix and
all counters. Pending/failure/cap branches neither construct nor export a node.
At EOF, a failed exhaustion test exports nothing; a successful test invokes
DR-0183 export_exact, adding exactly length(rev) nodes and returning rev.reverse.
On a matching byte, the implementation adds one to made and one to the reversed
prefix before recursion; matched also adds one. On mismatch the tail drain's
result is never verified, and the implementation retains the incoming made
counter. TailDrain.loop_exact justifies this branch for all later statuses.

The same induction proves the success length equation. Public initialization
has an empty reversed prefix and zero counters. Candidate admission is split
explicitly. The existing checked_payload_iff supplies admission from public
success; combining the two exact equations gives made=2L.

The general internal theorem does not authenticate caller-provided prefixes:
incoming rev may be arbitrary, and M counts only the supplied prior charge.
Only the public empty/zero initialization supports the user-facing conclusion.

## Checked boundary cases

Nine kernel-decided examples in `AllocationTraceValidation.lean` cover:

- [1,2,9,3] against [1,2,3]: matched prefix length 2, not total later matches;
- an internal budget of one truncating an otherwise three-byte matching prefix;
- public candidate admission rejecting that oversized candidate with zero count;
- three-byte success (6 nodes), short EOF (2), first mismatch (0);
- pending and failure after one matched byte (1 node each, zero output length);
- mismatch followed by failure: trace stops at mismatch, but the real checker
  still drains and reports the later failure at index 2 (3 reads,1 node,29 work);
- empty verified output with zero output length, preventing verdict conflation;
- arbitrary internal prefix [9,8] and incoming charge 7: one new match plus
  three exported nodes yields total made 11.

The trace is not a replacement source receiver: stopping it at mismatch must
not silently discard later source errors in the operational algorithm.

## Reproduction and source identity

Existing pin: leanprover/lean4:v4.32.1. Run from
`C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`:

    lake build
    lake build Nullivance.RecognitionAllocationTrace
    lake env lean AllocationTraceValidation.lean
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean AccumulatorAcquisitionValidation.lean
    lake env lean RoutedAcquisitionValidation.lean
    lake env lean TailDrainValidation.lean

All eight commands exit 0. Default build:2166 jobs; explicit module:2144 jobs.
The separate module needs its explicit build/audit in addition to default build.
Seven axiom reports contain only propext, Classical.choice and Quot.sound.
All nine kernel examples pass. New source has no proof holes, custom axioms,
native_decide or ofReduceBool. Final logs have no warning/error diagnostics.
Development only required removal of two unused simplifier arguments; no
mathematical conjecture was weakened to resolve a proof failure.

Logs retained locally under `output/dr0184-allocation-trace-2026-11-20/`:
build.log, module.log, audit.log, ResearchValidation.log,
RecognitionValidation.log, AccumulatorAcquisitionValidation.log,
RoutedAcquisitionValidation.log, TailDrainValidation.log.

SHA-256:

- module: `59a99681806d937854384a7f3081a95d143a3e67b524aad0f1640de35a1b30fb`
- audit: `0268c1616615390cf336c9c296f5baf2e9746d7ffe3427723f61598a6071e98e`

The 235 previously tracked Lean/config files match byte-for-byte between C and F.
Tests run in C; this is not an independent fresh rebuild at F. New module, audit,
report and eight logs are copied with byte-hash checks to F. Only the three new
source/audit/report files belong to this milestone commit. Preexisting work,
publication artifacts and all operational functions are untouched. No push.

## What remains open

This closes exact input-dependent construction-event accounting for DR-0183.
It does not prove peak live memory, retained bytes, physical allocations, GC,
compiled stack bounds, machine speed or a universal implementation improvement.
An exact work difference versus DR-0182 and a live-data model remain separate
obligations. The trace adds no semantic observation and cannot authenticate an
external source, repair an infeasible history or establish unlimited recognition.
