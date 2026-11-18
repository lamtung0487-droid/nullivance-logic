# DR-0175 — Bounded byte-event reception and checked restoration

18 November 2026. Parent: DR-0174 (05fe5f1); also uses DR-0173.
Scoped local Lean verification, not a full publication release gate.

## Claim card

Question: can the finite ASCII codec of DR-0174 be connected to a bounded
source without confusing explicit EOF, waiting, source failure, malformed
payload, or refusal under a resource policy?

Model: a fixed total indexed function `Nat -> Event`, where an event is a
`UInt8` byte, EOF, pending, or failed(code). The source need not have a finite
number of byte events. B is the reception byte budget, N and D are the prior
history/field caps. Reference and history are independently supplied finite
lists. No source honesty, eventual readiness, retry or physical I/O is assumed.

Desired result: a complete byte payload is exactly a matching sequence of
source bytes followed by explicit EOF, of length <= B. Pending/failure must
retain its source position and code. Completion allows, but does not itself
pass, ASCII decoding and historical-state validation. The byte embedding of
the existing bit source must preserve results, with costs related separately.

Counterexample candidates: byte 255 versus error code 255; a bad first byte
followed by pending/error/EOF; zero budget; a correct checkpoint followed by a
source failure; a trailing newline at and beyond the cap; nonzero starting
indices; and an unending source that never signals EOF.

## Policy and definitions

Module: `Nullivance/Nullivance/RecognitionByteSource.lean`.
Namespace: `Nullivance.Recognition.ByteSource`.

This is an additive staged receiver, NOT a live file implementation or a
refactoring of the old receiver. Its raw `Outcome` is limited or complete(bytes).
`Receipt.result` is `Except SourceStatus.Stop Outcome`; it reuses the existing
stop type with pending(index) and failed(index,code). Source stops never share
the malformed-payload constructor, and arbitrary error labels cannot collide
with byte values in the result type.

`receive` queries once at the current index. EOF completes an empty suffix;
pending/error stops immediately. A byte at zero budget gives limited. At
positive budget it recurses at the next index, constructing a byte-list cons
only if the suffix completes. Thus a partial prefix is not delivered as a
complete payload after a later failure. As in DR-0173, there are no retries or
resumable source buffers. At the boundary, one final event is queried to
distinguish EOF, pending, error and a further byte.

`restore` calls DR-0174's byte validator only after complete reception. It
returns `Except Stop ByteWire.Outcome`: source errors are outer errors, resource
refusals are ok(limited), invalid ASCII is ok(malformed), and parser/replay
outcomes are ok(checked result). Historical state acceptance still does not
assert that the row state itself is semantically valid or feasible.

This deliberately gives reception status precedence over byte validity. A
received 255 followed by pending yields pending, not malformed, because the
payload was not completed. An endless malformed byte source will be refused
at the cap rather than diagnosed malformed. This is NOT an early-invalid-byte
detector. Fail-fast refers to source stops, not to pre-EOF ASCII validation.

## Proven contracts and proof sketches

- `complete_iff`: result = ok(complete bytes) iff length(bytes) <= B and
  `Matches(source,i,bytes)`. Matches requires each exact byte and then EOF.
  Induction on budget handles every event and recursive outcome. Stop/refusal
  branches cannot satisfy the completion condition.
- `bounds`: reads <= B+1 and made <= B, by induction over the same branches.
  `made` counts output BYTE-list cons cells only.
- `stop_origin`: every returned stop matches the actual supplied source event
  at its saved index, which lies in [i,i+B]; made = 0 for that run. An error
  under byte-prefix frames is propagated unchanged, not reindexed.
- `all_bytes_limited`: if every indexed event is a byte, reception returns
  exactly limited, B+1 reads, and zero output cons, for every B and start index.
  This is an infinite-source refusal result, not infinite-domain recognition.
- `receive_lift`: encoding each bit event of any DR-0173 source as one ASCII
  byte preserves its status, saved stop, read count and cons count exactly;
  a completed payload becomes `ByteWire.encode wire`. This is proved by budget
  induction with cases on the original event and recursive result.
- `stop_bypasses` and `stop_bound`: a returned source stop yields exactly
  (error e, reads+1) in restoration, cost <= B+2. No byte codec, history gate,
  parser or replay runs on this branch.
- `malformed_iff`: the final result is ok(malformed) iff there exists a byte
  list of length <= B matching the source through explicit EOF that is not
  the ASCII encoding of any Boolean wire. It combines the two independently
  proved completion and finite-codec characterizations.
- `lift_restore_result`: restoring an ASCII-embedded DR-0173 source gives
  precisely the old final result, with outcome constructors relabeled. Pending,
  failure, cap refusal and checked success/failure are all covered. In the
  completion branch, `complete_iff` supplies the finite-codec size hypothesis.
- `lift_complete_cost`: on a completed embedded wire, the new restoration
  cost is exactly the old DR-0173 cost plus the DR-0174 byte-size-gate cost,
  the finite decoder cost, and two dispatches. Equal outputs are not used to
  claim equal costs.
- `resume`: every final ok(checked(some s)) continues a finite row suffix as
  uninterrupted history++suffix from the clock-zero state. This uses the
  existing finite-byte restoration theorem; it is not a source retry theorem.

## Declared accounting and its limits

The reception counters count source calls and completed-output byte-list cons
cells, as in DR-0173. The top-level restoration adds one receipt dispatch and,
only on completion, the full DR-0174 declared restoration charge. Source-event
dispatches, recursive-receipt dispatches, arithmetic, stack frames, Receipt/
Except allocation, callback internals and GC are not separately charged by
the receiver. It is not a complete instruction or allocation counter.

`restore_bound` proves, on all inputs and outcomes:

    cost <= 12B + N(6D+14) + 17.

Derivation: reception contributes at most (B+1)+B+1 = 2B+2; DR-0174 contributes
at most 10B+N(6D+14)+15. The latter is skipped on source stops and refusal.
For an embedded completed wire, the exact additional codec/gate charge from
`lift_complete_cost` is at most 7B+4. This arithmetic is consistent with, but
does not replace, the directly proved all-branch bound.

No wall-clock timeout follows from a bound on calls to a total mathematical
function. A real blocking read might not return. Equal cons counts for bits
and bytes do not imply equal physical memory use. Encoding the source in the
compatibility theorem is a mathematical adapter whose internals are included
in neither receiver's unit read charge. Previous history/replay model exclusions
and independent-reference trust conditions are unchanged.

## Verification and reproducibility

`ByteSourceValidation.lean` contains eight kernel-checked examples: all four
zero-budget events; raw receipt retaining 255; invalid-prefix pending/error/EOF
distinctions; nonzero error index and endless-byte refusal; exact successful
checkpoint charge 87; failure after a correct six-byte checkpoint giving error
(6,17), charge 8; trailing newline malformed versus over-cap refusal; and empty
checked failure versus nonempty zero-cap refusal. The successful embedded case
has old DR-0173 charge 43 and new charge 87, not an asserted unchanged runtime.

From `C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`, with the existing
`leanprover/lean4:v4.32.1` pin, all seven commands exited 0:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean SourceStatusValidation.lean
    lake env lean ByteWireValidation.lean
    lake build Nullivance.RecognitionByteSource
    lake env lean ByteSourceValidation.lean

Default/explicit build counts: 2166/2135. Final new-module build and audit have
no warnings or errors. Twelve public axiom audits use only subsets of propext,
Classical.choice and Quot.sound. The new-source token scan finds no proof holes,
custom axiom, native_decide or ofReduceBool. Finite tests supplement rather than
replace universally quantified theorems.

Logs: `output/dr0175-byte-source-2026-11-18/{build,ResearchValidation,
RecognitionValidation,SourceStatusValidation,ByteWireValidation,module,audit}.log`.

SHA-256:

- module: `33fabaed1131359f65bcaff8c4b434e2f824b68e8f4241c19e93331ee64df83b`
- audit: `83cfce1cab77bf2a7513fdd7bcd77dd4796ceec85969bbd958d5f503e72de216`

The 217 previously tracked Lean/config files are byte-identical between C and
F. Checks ran in C, not a newly rebuilt environment on F. Only this module,
its audit and this report form the committed milestone; logs are retained
locally. Pre-existing work remains untouched. No publication, push, plugin
call, service purchase or core axiom change is part of this work.

## Open boundary

The raw byte-event receiver and finite codec are now formally composed. A real
OS/file/socket adapter is still missing. A useful next scoped step is an indexed
`ByteArray` adapter with a proved relation to this source model and a clearly
distinguished immutable-buffer exhaustion signal. Physical EOF honesty, a live
reader's contract, evolving snapshots, retries, authentication and transport
framing require additional evidence and remain open. Do not describe a pure
Nat-indexed source as a verified physical instrument.

Following the research-method discipline, retained source status, byte validity,
historical agreement and alpha/Theta recognition remain distinct claims. This
milestone adds no new alpha/Theta separation or general cognition theorem.
