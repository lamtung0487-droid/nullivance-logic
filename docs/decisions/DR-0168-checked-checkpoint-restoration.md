# DR-0168 — Exact row-state encoding and replay-checked restoration

17 November 2026. Parent DR-0167 (06de2d5).
Scoped, locally Lean-checked extension; no core semantics or axioms changed.

## Claim card and relation to earlier work

Question: can the digit-row validator of DR-0166 resume from externally
supplied saved fields without silently losing an earlier mismatch or error?
Model: finite ContactDigitRow history, initial clock c, full Boolean reference,
and the four fields of ChunkedReference.State. Observation: a finite list of
Boolean tokens offered as a saved state. Hypotheses: c, reference and history
are independently supplied; they are not reconstructed from the untrusted
snapshot. Desired conclusion: every accepted state, continued on any finite
suffix, equals uninterrupted execution on history followed by that suffix.

This is not the project's first checkpoint result. DR-0079 handles SearchCursor
byte codecs, and DR-0109/0110 handle stopping-checkpoint validation/continuation.
Their state types and contracts differ from this digit-row state. This module
adapts the same encode/validate/resume discipline to DR-0166; it does not claim
a new general serialization principle or supersede those earlier modules.

Adversarial candidate: change an actual invalid state into the initial valid
state, preserving a syntactically correct encoding. A decoder alone must not
be credited with detecting that historical inconsistency. Also test malformed
input, trailing tokens, changed equality latch, wrong clock, and a genuinely
invalid state which must be restored as invalid rather than repaired.

## Codec and proof

Module: Nullivance/Nullivance/RecognitionRowCheckpoint.lean.
Namespace: Nullivance.Recognition.RowCheckpoint.

packList writes false for the list terminator and true followed by the data
bit for each element. read_packed proves by structural induction that parsing
packList(xs) followed by any tail returns exactly xs and that tail. encode
writes the equality latch, validity flag, encoded seed and remaining reference.
parse consumes both lists and rejects any residual tail. parse_encode follows
from read_packed and record reconstruction, preserving all four fields.

decode additionally checks that re-encoding the parsed record equals the
entire input. roundtrip proves decode(encode(s)) = some(s) for every State,
including noncanonical seeds and invalid states. decode_iff proves the exact
converse: decode(wire) = some(s) iff wire = encode(s). Injectivity follows by
applying decode to equal encodings. These are representation statements, not
history or source-validity statements.

encoded_length proves the exact token count:

    length(encode(s)) = 2 * (length(s.seed) + length(s.ref)) + 4.

The four fixed tokens are the two flags and two list terminators. This is
an abstract bit-list size, not memory allocation size or a byte-file size.

## Historical consistency and continuation

restore decodes once, computes feed(initial(c,ref),history), and compares the
whole decoded record with that computed state. Failed decoding or unequal
fields yields none. No trusted state is manufactured by parsing alone.

restore_iff characterizes acceptance exactly:

    restore(c,ref,history,wire) = some(s)
      iff wire = encode(s)
          and s = feed(initial(c,ref),history).

The forward proof splits parsing and equality branches and uses decode_iff;
the reverse uses roundtrip and the state-equality hypothesis. restore_genuine
proves that saving the actual computed state always passes this checker.
It includes genuinely invalid states: acceptance of a snapshot does not mean
acceptance of its row data as valid.

resume_state substitutes that accepted-state equality and applies DR-0166's
feed_append theorem. Thus for every finite suffix:

    feed(s,suffix) = feed(initial(c,ref),history ++ suffix).

This is equality of the complete state, not just the final verdict. Applying
DR-0166.matched_iff yields resume_matched_iff: finishing the resumed run says
matched exactly when history ++ suffix = encodeContactBlock(c,ref).
The caller must still establish end of input before treating finish as final.

## Refutation and boundary cases

forged_validity is a kernel-checked counterexample to trusting decoding alone.
At clock zero with an empty reference, the malformed row ([],[],[]) produces
an invalid state. Encoding the initial valid state instead still decodes
successfully and that forged state finishes as matched; replay restoration
against the malformed history rejects it. Thus a valid representation can
hide an earlier error if the history check is omitted.

RowCheckpointValidation.lean contains seven additional kernel examples:
truncated representations; an appended extra token; the six-token initial
encoding; successful restore-and-resume across two valid rows; restoration
of a genuinely invalid state; a changed equality latch; and a wrong clock
seed. These examples supplement the universally quantified proofs.

## Computability, trust and limits

All new definitions are executable finite-list algorithms. readList recurses
on a strictly smaller list and replay is the existing finite fold. No search
over an infinite observation stream, termination of recognition on that
stream, or unrestricted completeness follows.

The format is not yet a ByteArray/disk adapter or a versioned wire protocol.
The checker proves consistency with supplied c/ref/history, not that those
inputs came from a physical source. If both snapshot and history are replaced,
there is no cryptographic protection. Different histories may reach the same
state (notably after absorbing invalidity); acceptance does not reconstruct
or uniquely identify a past history. It does preserve exactly the state
needed for the modeled future transition.

Replaying the full history is deliberately not free. DR-0167's row-cost bound
does not account for parsing, re-encoding, state equality, initialization or
I/O here and is not a total restoration-cost bound. No runtime, stack or
constant-memory claim is made. Next obligation: an instrumented implementation
with erasure proof and explicit parser, representation-comparison, state-
comparison and replay charges, including rejected and oversized snapshots.
A later bounded byte adapter and external-source authentication remain separate.

## Verification and reproduction

From Nullivance/ with leanprover/lean4:v4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean ChunkedCostValidation.lean
    lake build Nullivance.RecognitionRowCheckpoint
    lake env lean RowCheckpointValidation.lean

The new extension is checked explicitly as well as the existing default library.
All six commands exited 0. Default/explicit build counts: 2166/2128 jobs.
The new-module build has no warnings. Eleven public theorem axiom audits
contain only subsets of propext, Classical.choice and Quot.sound. All seven
additional examples and the forged-validity counterexample use kernel decisions.
The new-source token scan found no sorry, admit, added axiom, native_decide
or ofReduceBool. These are scoped research checks, not a publication release gate.
Logs: output/dr0168-checkpoint-2026-11-17/ (build.log,
ResearchValidation.log, RecognitionValidation.log, ChunkedCostValidation.log,
module.log, audit.log).

An initial naming collision with RecognitionCheckpoint.lean was detected by
the default build. The old module was restored byte-for-byte to its Git blob
0c82990f5a79f31dd9c09840d8b6ad2cea06c4a6, also identical to the official F copy;
the new module and namespace now have distinct RowCheckpoint names. Initial
tactic-script errors were corrected before the final verification run. No
old checkpoint theorem or import is removed by this milestone.

Source SHA-256 (new module, audit):

    94655581f8de4e6591f13c4b070b9bd4c44c1c62b85dac077c5f2a18c164db65
    bd9ddbf718b149a2e77703548f83e8da83832a994b34e32d7e48ba8ad30df1b5

The C execution checkout's 203 tracked Lean/configuration files were compared
byte-for-byte with the official F repository: zero differences before adding
this extension. Checks are performed in C, not a fresh toolchain rebuild on F.
Only this module, its audit and this record belong to the milestone. No push
or publication is authorized or performed.
