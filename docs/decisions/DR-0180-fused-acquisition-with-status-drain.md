# DR-0180 — Fused byte acquisition with status-preserving drain

20 November 2026 (Asia/Saigon); heartbeat dated 19 November UTC.
Parent: DR-0179, commit 15e4a91. Scoped local Lean verification only.
Additive module; no core-definition change, release or publication.

## Claim card

Question: can receiving and comparing an external byte snapshot be fused while
retaining the existing pending/error/limit precedence, avoiding construction of
a received byte list that will ultimately be rejected?

Model: immutable candidate ByteArray a, fixed total byte-event source, byte cap
B, arbitrary finite history/reference and existing validation caps N,D. The
new public checker starts with a live comparison flag set to true internally.
It does not accept a caller-supplied successful comparison or trusted payload.

Observation/input: source events at successive positions, including explicit
EOF, pending and failure. A candidate byte mismatch does not establish that
later source events are EOF rather than an error or exhausted budget. The old
checker observes that distinction; the new implementation must preserve it.

Desired conclusion: exact checker payload/result equality with DR-0179,
unchanged source-read count, bounded work, and no output byte-list construction
on rejection. Successful restoration and continuation must remain unchanged.

Counterexample-first boundary: DR-0179's byte mismatch followed by source
failure refutes immediate mismatch rejection as an equivalent optimization.
The implementation therefore stops comparing, but DOES NOT stop observing
source statuses. An endless byte source still stops at the original cap.

## Implementation

Module: `Nullivance/Nullivance/RecognitionFusedAcquisition.lean`.
Namespace: `Nullivance.Recognition.FusedAcquisition`.

`scan a source budget i live` queries source(i). Pending/error returns the
original index and code; EOF returns a matched empty suffix only if comparison
is still live and the candidate is also exhausted. A byte with zero remaining
budget returns limited, even if a mismatch was already observed.

For a byte with positive budget, a live scanner tests the indexed candidate
byte. On mismatch it recurses with live=false. A dead comparison performs no
more candidate probes, but continues consuming source statuses within the same
budget. The byte is prepended on return ONLY if the recursive outcome is a
verified suffix. Errors and both refusal outcomes propagate without constructing
payload cons cells. Thus even a mismatch at the last byte prevents construction
of all earlier payload nodes; the recursive stack is not claimed to disappear.

`check` first applies the unchanged candidate size cap. If admitted, it runs scan
at index zero with live=true. `run` then restores only a returned verified list
through the existing ByteWire validator, with the same externally visible
GuardedRestore.Outcome. Old modules and public APIs remain intact.

The live flag is internal algorithmic state, not evidence of authenticity. The
actual result invariant binds the returned payload to the complete source and
candidate. As before, the source could be synthesized from the candidate or
misreport real EOF; this type/interface does not establish physical honesty.

## Proven statements and proof outline

Eighteen public theorems are checked in the audit:

- `same_nil`, `same_cons`: factor the old list comparator into indexed end/byte
  tests and recursive conjunction. Byte comparison is decidable; no guessing.
- `test_bounds`: end-test work <= 4 and byte-test work <= 6 using the existing
  proof-indexed buffer-probe bound.
- `scan_result`: for ANY starting index, budget and live flag, scan.result equals
  a specification that first receives the bounded source, then classifies its
  complete list with live AND the old comparator. Source stops and limited
  propagate unchanged. Induction on budget, event/status case analysis and the
  two comparator lemmas prove the result, including both mismatch directions.
- `scan_reads`: scan has exactly the old receiver's read count for the same
  source, budget and index, regardless of comparison state. Definitionally both
  query sequential positions; only the comparison work can terminate earlier.
- `scan_made`: constructed output cons cells equal the verified payload length,
  or zero for EVERY other outcome. This invariant follows by budget induction:
  only a verified recursive suffix causes a cons constructor.
- `scan_work_bound`: scan.work <= 12*budget+9, for both live and drain modes.
- `receive_made`: the old receiver constructs exactly its completed payload
  length, or zero on limited/error.
- `scan_made_le`: scan constructs no more payload nodes than the old receiver
  on the same window. It follows from the two made invariants and scan_result;
  a completed but mismatching source incurs zero nodes only in the fused version.
- `check_result`: exact equality with ReusedRestore.check's result, INCLUDING
  the returned byte list. Not just equality of a success Boolean.
- `checked_payload_iff`: verified(bytes) iff a.size <= B, the source Matches
  a.data.toList including EOF, and bytes = a.data.toList. In particular the
  payload length is bounded by B. This transports the established DR-0179 contract.
- `check_made`: the zero-or-verified-length construction invariant at the public
  size-guarded interface.
- `check_reads`: zero reads on candidate cap refusal; otherwise exactly the
  original bounded source receiver's reads, hence at most B+1.
- `drain_independent`: with live=false, the ENTIRE scan receipt is independent
  of the candidate array, for all arrays. The source/budget still determine
  the stopping reason, read count and work. This supports, but is not a hardware
  side-channel theorem about, the no-further-probes implementation branch.
- `check_bounds`: reads <= B+1, made <= B, work <= 12B+13.
- `run_result`: unconditional restoration-result equality with DR-0179. Its
  proof substitutes check_result and inspects the resulting branch; costs are
  deliberately NOT equated.
- `run_bound`: total declared work <= 22B+N(6D+14)+30.
- `resume`: an accepted checkpoint continues a finite suffix exactly as the
  existing uninterrupted history++suffix processing.

These are universal statements under the defined model, not inferred from the
finite tests. Existing feasibility/invalid-history semantics, alpha/Theta
observation constraints and factive-recognition contracts are unchanged.
Restored(malformed/limited/checked(None)) still means validation was reached,
not success or knowledge. Equality to an independent history does not prove
that history physically true or semantically feasible.

## Work and allocation interpretation

The receipt has separate reads, made and work fields. Work explicitly charges
fuel-pattern dispatch, source call and source-event dispatch (3 per scan call);
the live branch (1 where used); indexed probe and its event dispatch; byte
equality and branch when a candidate byte exists; recursive result dispatch (1);
each actual payload cons (1); and EOF's Boolean-result branch (1).

At most 12 units are charged per consumed byte and 9 at the terminal call.
The checker adds 3 for the size gate and 1 for receipt wrapping on admission.
The restoration wrapper adds the existing finite validator cost and its two
dispatches on success, or only one dispatch on refusal/error. These additions
give the proved bounds above without inferring cost from output equality.

This instrumentation is MORE explicit about scanner control flow than the old
receive-first counter. Their totals are not measurements of the same fully
instrumented machine, and no uniform total-work reduction is claimed. Further,
fusion can perform speculative byte comparison before discovering a source
error, whereas the old algorithm never compares an incomplete payload. A
checked regression has new checker work 18 versus old checker cost 6 on a
first-byte mismatch followed by failure; the two results and read counts agree.

The comparable resource improvement is specifically payload cons construction:
three complete mismatching bytes require zero nodes here versus three in the
old receiver. Every failed fused result has zero payload nodes; successful
payloads retain their entire length. This does NOT bound total heap, closures,
stack, GC, proof erasure, compiled runtime or physical buffer storage. The
scanner remains recursive and can use a stack proportional to the budget.

Reference/history materialization, arithmetic bit costs, callback internals,
physical I/O, source authentication and real mutable-file stability remain
outside these counters. The function is structurally terminating on budget;
a real blocking callback is not certified by a pure total-function model.

## Kernel examples and reproducible checks

`FusedAcquisitionValidation.lean` has ten `decide +kernel` examples covering:
empty EOF versus pending; mismatch with explicit EOF and zero payload nodes;
candidate-cap rejection with zero reads; later failure AND later pending after
an earlier mismatch; unending mismatching byte source stopped at the cap;
six-byte checkpoint payload/acceptance (7 reads, 6 nodes, checker work 84,
composed work 159); matching malformed byte and empty invalid checkpoint;
first versus last mismatch on length three (both zero nodes, work 30 versus 42);
truncated checkpoint and downstream history-cap refusal; and the non-uniform
old/new counter example above. Agreement alone still permits malformed content.

From `C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`, using the
existing `leanprover/lean4:v4.32.1` pin, all seven final commands exited 0:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean ReusedRestoreValidation.lean
    lake env lean AcquisitionCheckValidation.lean
    lake build Nullivance.RecognitionFusedAcquisition
    lake env lean FusedAcquisitionValidation.lean

Default build: 2166 jobs; explicit new module: 2140 jobs. The new module stays
separate, so its explicit build/audit is necessary in addition to the default
build. All 18 axiom reports contain only subsets of propext, Classical.choice
and Quot.sound. New-source scan found no proof holes, custom axioms,
native_decide or ofReduceBool. Final seven logs contain no warning/error.

Development corrections: a single general-budget recursion equation caused
simplifier expansion loops, so the same algorithm was expressed with separate
zero/successor equations; induction/case scripts were repaired, local lets were
expanded for arithmetic reasoning, and style warnings were removed. These were
proof/elaboration issues, not mathematical counterexamples. The final successful
runs are the verification evidence; earlier failing attempts are not passes.

Logs: `output/dr0180-fused-acquisition-2026-11-19/{build,ResearchValidation,
RecognitionValidation,ReusedRestoreValidation,AcquisitionCheckValidation,module,audit}.log`.
The directory uses the triggering heartbeat's UTC date.

SHA-256:

- module: `cbf6c54e9c2dbc2e3c35cad5d50cc58e3152ec8042c794a8a7e45a3ed3415b5d`
- audit: `0852db566862dc52156780dd5ddf986c03f28829f553c954bb09a8977f6d4f05`

The 227 previously tracked Lean/config files match byte-for-byte between C and
F. Tests ran in C, not an independent rebuild in F. The new module, its audit
and this report are the only milestone files; seven logs are retained locally.
Existing dirty work, core axioms/semantics and release packages are untouched.
This is scoped local verification, not a new full publication release gate.

## Remaining obligations

This closes DR-0179's fused receiver/comparator obligation while retaining the
old status precedence, payload contract and continuation result. It does not
establish physical acquisition authenticity or general recognition completeness.

A useful next obligation is an accumulator/tail-recursive drain or explicit
streaming state machine, with result and stopping-policy equivalence before
making stack or peak-memory claims. A fair total-work comparison also requires
instrumenting both implementations with the SAME primitive accounting. Neither
lower cons count nor a successful Lean build substitutes for those obligations.
