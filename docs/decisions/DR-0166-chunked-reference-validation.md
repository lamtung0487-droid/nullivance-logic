# DR-0166 — Chunked reference validation with exact resumption semantics

16 November 2026. Parent DR-0165 (e1bce99).
Locally Lean-checked additive extension; no existing semantic definitions changed.

## Obligation, model and interface

DR-0165 left a genuinely resumable chunked validator with state invariants open.
This milestone handles arbitrary finite chunks of rows and gives a whole-state
composition law plus equivalence to the previously checked verdict semantics.
It is an in-memory functional interface, not a disk/network resume protocol.

The full reference list is supplied at initialization. Only incoming rows are
chunked; asynchronous chunks of reference data are outside this contract.
State stores the current binary seed, unconsumed reference suffix, an equality
latch, and a validity flag. initial c ref fixes seed=(c+1).bits.
advance reuses the existing SeededImport.step. If valid, it validates a row,
advances the seed and consumes a reference head when present. A mismatch latches
false but never suppresses later row validation. An invalid state is absorbing.

feed folds advance over one chunk; it returns a state, not a final verdict.
feedChunks repeats this for any finite list of chunks. finish interprets the
state only when the caller declares the row input complete. The implementation
cannot authenticate that external end-of-input declaration.

## Theorems and proof

feed_append proves whole-state equality:

    feed(s, xs ++ ys) = feed(feed(s, xs), ys).

feed_nil is the identity law. chunks_flatten proves that any chunking, including
empty chunks, gives exactly the state of feeding its flattened row list.
These are not restricted to successful inputs.

Composition alone would also hold for an incorrect state machine. Semantic
correctness is established separately: an auxiliary meaning interprets a state
against any future suffix as the old fused verifier, with the accumulated
equality and validity flags. The one-row lemma meaning_advance proves this
interpretation is preserved under advance. It uses the conjunction law for
FusedReference.combine and its invalid-over-mismatch priority. Induction gives
meaning_feed for an arbitrary processed prefix and future suffix.

At a canonical initial state, batch_equiv then proves that finish after feed
returns the exact verdict of ReferenceImport.check (DR-0164).
matched_iff characterizes matched iff all rows equal the full encoding of ref
at clock c; invalid_iff characterizes invalid iff DR-0161 rejects the format.
chunks_matched_iff combines correctness and chunk independence.

invalid_absorbing proves that additional rows cannot repair a state already
marked invalid. This is retention of a detected error, not a claim that a
mismatch alone proves invalidity.

## Adversarial cases and boundary of recognition

premature_finish is a kernel-checked counterexample: a matching singleton
prefix finishes as matched, but extending its saved state with an invalid row
finishes as invalid. A chunk boundary is therefore insufficient evidence
that the complete input matches. A matched prefix is not a theorem about
unseen rows, and this interface does not decide an infinite input.

Seven additional kernel regressions cover arbitrary empty chunks; valid
mixed marks across chunks; early mismatch followed by invalidity in the next
chunk; missing and extra rows; a mismatch latch that cannot reset; and a
nonzero clock crossing a binary carry.

Correctness assumes the state returned by feed is retained unchanged, the
initial clock is the intended clock, and the reference is supplied in full.
No authentication of a caller-supplied reference or serialized saved state,
crash recovery, concurrency, byte parser, or reliable EOF protocol is proved.
The result is equality to the specified finite reference, not an empirical
claim about sensors or general cognition.

## Cost limits and next obligations

No DR-0165 cost bound is transferred solely from verdict equivalence. This
fold still traverses list spines after invalidity, although advance then
returns the unchanged state and skips further row checks. The equality latch
also changes comparison control flow. Precise counters and chunk-additive
cost proofs for this implementation remain open.

State has four fields, but that is NOT a constant-bit-memory theorem: the seed
can grow and the remaining reference is a list. No machine-stack, heap,
serialization-size or wall-clock claim is made. Full-state composition is a
mathematical resume guarantee, not a claim of persisted storage integrity.

## Reproduction and evidence

From Nullivance/ with leanprover/lean4:v4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean FusedReferenceValidation.lean
    lake build Nullivance.RecognitionChunkedReference
    lake env lean ChunkedReferenceValidation.lean

All six commands exited 0. Default and explicit builds report 2166/2126 jobs.
The explicit build checks this standalone extension (not imported by the
default root). Nine public axiom reports contain only subsets of propext,
Classical.choice and Quot.sound. The counterexample and seven audit examples
use kernel decisions. The new-source scan found no proof placeholders, added
axioms or native decision shortcuts.
Logs: output/dr0166-chunked-reference-2026-11-16/.

SHA-256 (module, audit):

    447e1748671851c5baaa20ddb0da73b487b364a5ab7059c14b6772259f11fece
    9d4e800373cf7d61c6d09ea6d11fd87e66ed391b78f6630ed5335dc6ea40f851
