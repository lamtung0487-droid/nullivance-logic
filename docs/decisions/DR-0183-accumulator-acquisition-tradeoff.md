# DR-0183 — Accumulator acquisition with ordered export and honest allocation costs

20 November 2026 (Asia/Saigon). Parent: DR-0182, commit ccdc705.
Scoped local Lean verification; separate alternative module, no core change.

## Claim card

Question: can the live/matching path store a reversed prefix and use tail-position
recursive calls, then export bytes in the original order, while preserving all
acquisition/restoration outcomes and accounting for speculative construction?

Model: the same immutable candidate, fixed total byte-event source, byte cap B,
reference/history and validation caps N,D. An internal reversed prefix rev and
read/made/work accumulators are used. The public check starts them empty/zero;
it accepts neither a caller-supplied verified prefix nor a cached verdict.

Required observations remain actual source events and indexed byte tests. A
matching prefix is not yet a complete matching source. EOF, pending, failure
and budget exhaustion must not be collapsed. Matched malformed bytes must still
reach the old downstream validator rather than become an accepted checkpoint.

Desired claims: ordered payload/result equality and read-count equality with
DR-0182; explicit export costs; bounds including prefix cons cells discarded
on later rejection. Do NOT inherit the old zero-nodes-on-rejection invariant
or a universal work improvement merely from semantic equivalence.

Counterexample candidates: asymmetric byte order; an already stored matching
prefix followed by a mismatch/error/cap; early EOF before candidate exhaustion;
empty input; a valid checkpoint versus matching malformed raw byte; and a
truncated checkpoint. Costs must include both reverse-prefix construction and
final export, even when the output length alone would hide extra work.

## Executable alternative

Module: `Nullivance/Nullivance/RecognitionAccumulatorAcquisition.lean`.
Namespace: `Nullivance.Recognition.AccumulatorAcquisition`.

`loop` compares each byte before extending rev. On a match, it conses the byte
onto rev, increments the charged made counter, and directly tail-calls loop
with the next index and remaining budget. There is no attachment frame waiting
to prepend this byte after recursion. On mismatch it invokes the already proved
tail drain, retaining the charge for prefix nodes already constructed.

Pending/error and byte-cap refusal return without export. EOF performs the
candidate-exhaustion test; only success calls `exportBytes`. This export itself
is tail recursive and reverses rev onto an output accumulator. Its cons cells
are ALSO charged. The new public check/run preserve the original admission and
restoration gates. Existing DR-0182 functions and callers remain unchanged.

The internal loop can accept arbitrary prefix/counter arguments for induction;
that is not a trusted public import API. Its invariant explicitly carries those
arguments. The public empty-prefix initialization and checked_payload_iff are
what prevent an arbitrary prefix from being accepted as observed evidence.

## Fourteen checked statements

- `export_exact`: for ANY reversed list rev, output tail out and incoming
  counters, export returns verified(rev.reverse++out), unchanged reads,
  made+length(rev), and work+2*length(rev)+1. List induction proves order;
  arithmetic proves the independent costs. No free reversal is assumed.
- `prefix_attach`: prepending the current byte to the reference suffix is
  equivalent to storing it in the reversed prefix. Reverse-cons and append
  associativity justify the order, including nonempty accumulated prefixes.
- `prefix_drain`: carrying an arbitrary prefix cannot alter a drain status;
  the drain never returns verified bytes.
- `loop_result`: on every budget/index/prefix/counter combination, the result
  is the DR-0182 scanner's result with rev.reverse prepended ONLY to a verified
  payload. Errors and both refusal reasons remain unchanged. Budget induction
  combines the two preceding prefix lemmas and the export theorem.
- `loop_reads`: exactly incoming reads plus the old bounded receiver's reads,
  independently of prefix/made/work counters. Status drain does not skip the
  later failure/pending/EOF distinction.
- `loop_bounds`: with incoming made M, work W and prefix length A, subsequent
  made <= M+A+2B and work <= W+13B+2A+9. These bound allocation EVENTS, including
  temporary and export nodes; they are not bounds merely on the final payload.
- `check_result`: exact result equality with RoutedAcquisition.check, including
  payload order, error location/code and acquisition-refusal distinctions.
- `check_reads`: exact equality with the old public checker's source-read count.
- `checked_payload_iff`: verified(bytes) iff candidate size <= B, the supplied
  source Matches the entire candidate sequence plus EOF, and bytes is exactly
  that sequence. Internal arbitrary-prefix invariants do not weaken this contract.
- `check_bounds`: reads <= B+1, made <= 2B, work <= 13B+13.
- `run_result`: unconditional equality with DR-0182's restoration result.
- `run_bound`: composed declared work <= 23B+N(6D+14)+30.
- `restored_source_iff`: restored(out) iff candidate admission/source agreement
  holds and the existing source-based validator returns out. The source-based
  validator is a specification, not a second external read by this implementation.
- `resume`: an accepted checkpoint continues any finite suffix exactly like
  uninterrupted history++suffix processing under the original reference semantics.

These preserve the alpha/Theta recognition pipeline's existing semantic and
feasibility boundaries. A matching checkpoint can retain invalid-row status;
restored(malformed/limited/checked(None)) still does not mean acceptance.
Byte agreement does not certify source honesty or make history feasible.

## Honest cost and allocation tradeoff

The primitive units remain the declared query/fuel/event/branch/byte-test/cons
units used by the previous modules. A matching byte costs query/fuel/event (3),
route (1), prefix cons (1), plus its existing byte-test cost. A mismatch charges
query/fuel/event (3), route (1), receipt-counter update (1), byte test and the
tail drain. EOF charges query/fuel/event (3), end test and result branch (1).
Export charges list-shape inspection (1) and cons (1) per byte, plus a final
empty-list inspection (1). Counter arithmetic remains excluded as before.

The general induction requires 13 units per budgeted byte because each newly
stored byte can also add two units of later export. The incoming-prefix term
2A accounts for that same export obligation rather than hiding it in a constant.
With an empty prefix, at most B prefix nodes and B export nodes are constructed.

The new algorithm deliberately does NOT preserve the old made counter:

| Checked example | New made | DR-0182 made | New work | DR-0182 work |
|---|---:|---:|---:|---:|
| Three bytes, mismatch at first, then EOF | 0 | 0 | 24 | 24 |
| Three bytes, mismatch at last, then EOF | 2 | 0 | 40 | 40 |
| One matching byte followed by failure | 1 | 0 | 18 | 18 |
| Valid six-byte checkpoint acquisition | 12 | 6 | 90 | 83 |

The last checkpoint's total restoration work is 165 versus 158, with identical
result and seven source reads. The rejection examples are kernel-checked
counterexamples to carrying over zero-rejected-payload construction. They concern
THIS eager-prefix implementation, not an impossibility theorem for all iterative
algorithms. No universal speed or allocation improvement is claimed.

`made` counts logical list cons construction events, including discarded nodes;
it is not peak live memory, retained memory or physical allocator traffic.
Compiler in-place optimizations, record allocation, GC, native stack usage,
bit-cost arithmetic, callback internals and physical I/O are not certified.
The live recursive call and export recursive call are in tail position. That
syntactic property is not a Lean theorem about compiler lowering or a promise
of constant machine stack/heap. The mismatch path has a bounded receipt wrapper
around the separate drain, not a chain of pending live-prefix attachments.

## Kernel examples and reproduction

`AccumulatorAcquisitionValidation.lean` has eleven `decide +kernel` statements:
reverse export onto a nonempty tail with nonzero counters; ordered asymmetric
payload [1,2,3]; empty EOF versus pending; zero-read candidate-cap rejection;
first/last mismatch with discarded-node accounting; failure after a matching
prefix; pending after mismatch and cap exhaustion after a match; early EOF with
stored-prefix discard; a valid six-byte checkpoint with exact old/new values;
matching malformed byte versus invalid empty checkpoint; and truncated checkpoint
versus downstream history-cap refusal.

All seven final commands exited 0 from
`C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`, using the existing
`leanprover/lean4:v4.32.1` pin:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean RoutedAcquisitionValidation.lean
    lake env lean TailDrainValidation.lean
    lake build Nullivance.RecognitionAccumulatorAcquisition
    lake env lean AccumulatorAcquisitionValidation.lean

Default build: 2166 jobs; explicit new module: 2143 jobs. The separate module
requires its explicit build/audit in addition to the default build. Fourteen
axiom reports contain only subsets of propext, Classical.choice and Quot.sound.
The new-source scan found no proof holes, custom axioms, native_decide or
ofReduceBool. All seven final logs have no warning/error diagnostics.

Development correction: the initial helper name was a reserved Lean keyword,
causing parser failures and consequent elaborator recovery errors. Renaming it
to prependResult resolved the issue; no target claim or assumption was changed.
That failed attempt is not validation evidence. Only the successful final runs
support this milestone.

Logs: `output/dr0183-accumulator-acquisition-2026-11-20/{build,ResearchValidation,
RecognitionValidation,RoutedAcquisitionValidation,TailDrainValidation,module,audit}.log`.

SHA-256:

- module: `67bae8399a33e26c915ce2596a0b6e00884d12421f15a631e02f8fd10e38aa3b`
- audit: `1685f31c90782aab8552e2bdfebb24d0d421d6caad1559005d5cf9cff9e09f05`

The 233 previously tracked Lean/config files match byte-for-byte between C and
F. Tests ran in C, not an independently rebuilt F environment. Only this module,
its audit and this report form the milestone; seven logs are retained locally.
Existing dirty work, axioms/core semantics and publication artifacts are untouched.
This is scoped local verification, not a new full publication release gate.

## Remaining obligations

This closes the algorithmic accumulator-path obligation: correct ordering,
complete result/read correspondence, charged export and bounded speculative
construction. It does not establish a physical stack/memory benefit. A useful
next obligation is an exact input-dependent allocation/work characterization
or a peak-live-data model distinguishing prefix retention, discard and export;
the present 2B bound alone cannot answer those questions. Any runtime comparison
needs its own measured/compiled verification boundary.

Source authenticity, mutable external object identity, real EOF and unrestricted
infinite recognition remain external/open. No full cognition/completeness claim,
plugin invocation, push, publication or paid service is involved.
