# DR-0173 — Explicit EOF, pending and source-error propagation

18 November 2026. Parent DR-0172 (90a3182).
Scoped local Lean verification; additive pure-source extension, no core change.

## Claim card

DR-0172's Option-valued source distinguished a bit from declared EOF, but
had no representation for pending responses or read failures. Its next
obligation was to prevent an external adapter from treating either as EOF.
This increment extends the pure protocol with explicit statuses and proves
the fail-fast receiver and downstream restoration preserve that distinction.
It does not implement or certify an external adapter.

Input is a fixed total indexed source with events bit(value), eof, pending,
or failed(code). code is a natural-number label; its meaning is supplied by
the adapter. The receiver retains a finite bit budget and initial source index.
Desired conclusions: complete output requires an actual eof event after the
matching prefix; pending/error stops propagate with their index/code; bounded
query and output-list construction charges still hold; ordinary old sources
retain exactly their former outputs and charges.

Counterexample candidates: pending/error at budget zero; an error after a
nonempty prefix; pending exactly where the budget runs out; a nonzero start
index; a final error just after a genuine encoded checkpoint; and confusion
between source error, resource refusal and a checked-invalid snapshot.

## Protocol and executable behavior

Module: Nullivance/Nullivance/RecognitionSourceStatus.lean.
Namespace: Nullivance.Recognition.SourceStatus.

Event and Stop are distinct inductive types. Stop records either pending(index)
or failed(index,code). Receipt contains an Except Stop BoundedReceive.Outcome
and the reads/made counters. It therefore cannot encode a source stop as a
successful complete prefix without taking a different constructor.

receive performs one source query at the current index. An explicit eof returns
complete([]). A bit at zero remaining budget returns limited; at positive
budget it recurses at index+1, budget-1. An error/pending event returns an outer
error immediately, even at budget zero, retaining its observed index and code.
On recursive error or limited outcome, the partial prefix is not returned as
complete and no output bit-list cons cell is added. Only successful complete
unwinding constructs the output wire.

This is a deliberate fail-fast policy. It does not poll pending responses,
retry failures, retain a resumable partial snapshot, or choose recovery actions.
The pure indexed source cannot change a pending answer across time. Introducing
stateful retry behavior requires a separate contract and proof.

## Main proofs

Matches(source,i,wire) requires the exact sequence of bit events followed by
an eof event. complete_iff proves:

    receive(source,B,i).result = ok(complete(wire))
      iff length(wire) <= B and Matches(source,i,wire).

The proof is induction on budget with cases for all four source events and
the recursive result. Pending/error branches cannot satisfy either completion
or Matches. A recursive stop cannot be hidden by prefixing an already-read bit.
Thus no completed checkpoint contains a pending/error event in its matched
prefix, or replaces the required eof event with such a stop.

bounds proves reads <= B+1 and made <= B on every branch. stop_origin proves
that every returned stop e has a matching actual source event at e.index,
that this index lies in [i,i+B], and that made=0 on that run. Its induction
passes the same stop through bit-prefix frames and bounds its shifted index.
This is provenance within the supplied pure source, not physical provenance.

liftSource maps an old some(bit) to bit and an old none to eof. lift_exact
proves that reception of a lifted old source returns exactly the old result
wrapped in ok and exactly the old reads/made counters. This is a conservative
implementation extension on the original interface, not a silent reinterpretation
of old none as a possibly transient error.

## Restoration composition and costs

restore now returns Except Stop InputLimits.Outcome. An outer error records
source pending/failure. ok(limited) records a reception or size-policy refusal.
ok(checked none) records an admitted snapshot failing parse/replay validation.
ok(checked(some s)) records historical-state agreement; s itself may be an
invalid row state, as in the earlier contracts. None of these cases is silently
substituted for another.

On source error/pending, stop_bypasses proves the complete returned pair is
exactly (error e, reads+1). No history gate, checkpoint parser or replay occurs.
stop_bound bounds that charge by B+2. One receipt-result dispatch is charged;
the prefix has made=0 by stop_origin. On completed reception, the old
InputLimits.restore pipeline is used unchanged. restore_bound proves the same
all-branch upper bound as DR-0172:

    charge <= 5B + N(6D+14) + 13.

This sums the bounded receiver reads/made and dispatch with the existing
bounded admission/restore charge; skipped later stages are only upper allowances
on failure branches. lift_restore proves complete result AND cost equality
with DR-0172 for lifted old sources. resume proves that any final
ok(checked(some s)) continues on a finite row suffix exactly like uninterrupted
history++suffix. Here resume concerns the restored row validator, NOT a retry
or continuation of the stopped source receiver.

## Checked failure example

The initial empty-reference checkpoint has six bits. A source supplying those
six correct bits but failed(17) at index 6 yields error(failed(6,17)), charge 8.
The old source with the same six bits followed by EOF yields checked success,
charge 43. The kernel checks both. If an adapter erases that final failure to
EOF, it selects the latter behavior and loses evidence that reception failed.
The new type and receiver retain the distinction; they do not certify that a
concrete adapter reports physical statuses honestly.

## Limits and next obligations

The source is still a pure total function, not a file descriptor or socket.
Executable behavior assumes an executable source; the cost of each source
function call itself is abstracted as one read. A bound on call count is not
a wall-clock timeout or proof a real blocking call returns. An adapter falsely
reporting eof is still outside the theorem's protection. Data after a declared
EOF remain unobserved, as in DR-0172.

made counts only output bit-list cons cells, not pending recursive frames,
Receipt/Except/Stop allocation, error-code representation, arithmetic, GC or
other existing model exclusions. Error codes are retained as supplied values;
their serialization and arbitrary numeric size are not charged. This is not
a full memory or bit-complexity guarantee. Reference/history remain separately
supplied in-memory lists, and clock-zero, EOF and independent-history conditions
from the previous restoration results remain unchanged.

Next work should define a concrete byte-oriented adapter's mapping of bytes,
EOF and errors, with verified bit conversion and explicit size limits. If
retry is desired, add an evolving-source/snapshot-consistency model first;
do not infer eventual readiness or safe prefix reuse from this fail-fast model.
No new alpha/Theta observability, empirical cognition or unrestricted infinite
recognition result is asserted by these protocol proofs.

## Verification and reproduction

SourceStatusValidation.lean contains eight kernel-checked statements: all
four source events at zero budget; pending at the exact boundary; a failure
after two bits; error indexing from a nonzero start; source pending bypassing
a malformed history; old-source success with unchanged charge 43; the
failure-versus-EOF example above; and checked-invalid versus limited outcomes.

From Nullivance/ with leanprover/lean4:v4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean BoundedReceiveValidation.lean
    lake build Nullivance.RecognitionSourceStatus
    lake env lean SourceStatusValidation.lean

All six commands exited 0. Default/explicit build counts: 2166/2133 jobs.
The final new-module build has no warnings. Nine public axiom audits use only
subsets of propext, Classical.choice and Quot.sound. The new-source scan finds
no sorry/admit, added axiom, native_decide or ofReduceBool. Initial tactic
substitution failures were corrected before final module/audit runs. These
are scoped research checks, not a publication release gate.
Logs: output/dr0173-source-status-2026-11-18/{build,ResearchValidation,
RecognitionValidation,BoundedReceiveValidation,module,audit}.log.

SHA-256 (module, audit):

    6756c7054a994b4ace8716720c5df936a7557673f002c20576909da5fb0fb2da
    235de43a0fc917c18b1d244d61e52ace14ead1ac584674f6eaf9e5470efd2d1c

The 213 previously tracked Lean/configuration files were byte-identical
between C and F. Verification ran in C; no fresh toolchain rebuild on F is
asserted. Only this module, its audit and this report form the milestone.
Unrelated changes remain intact. No push, publication, external source access
or deployment is part of this work.
