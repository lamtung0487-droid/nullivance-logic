# DR-0172 — Bounded pull reception before snapshot-list materialization

18 November 2026. Parent DR-0171 (45f24b7).
Scoped local Lean verification; additive pure model, not a deployed I/O adapter.

## Claim card and explicit scope reduction

DR-0171 assumes a fully materialized wire list. Its next external-adapter
obligation requires limits before materializing a potentially oversized source.
This increment proves the pure receiving algorithm and its composition first;
it does not implement a file, socket or ByteArray protocol.

Source is Nat -> Option Bool, a fixed, total pull-source interface. some b
returns a bit at an index; none declares EOF. The receiver is parameterized
by a bit budget B and starting index i. Desired conclusion: complete output
is exactly the consecutive source prefix followed by a declared EOF, within B;
resource exhaustion never masquerades as successful truncation; queries and
output bit-list construction have budget-only bounds.

Adversarial candidates: budget zero; EOF exactly at the limit; one extra bit;
an always-present (infinite) source; starting at a nonzero index; a source
declaring EOF but having later data; and a well-formed forged checkpoint that
must still fail historical validation after reception.

## Receiver and contracts

Module: Nullivance/Nullivance/RecognitionBoundedReceive.lean.
Namespace: Nullivance.Recognition.BoundedReceive.

Outcome is complete(wire) or limited. Receipt carries that result plus reads
and made counters. Each recursive call queries source at the current index.
If none, it returns complete([]), one read and zero output list cells. If
some bit at zero remaining budget, it returns limited at one read and zero
output list cells. Otherwise it recurses at index+1 with budget-1. A complete
recursive result is prefixed by the bit, incrementing made; a limited result
propagates without constructing a wire cons cell.

The recursion is on the finite budget, not on source termination. It does
not enumerate or materialize the full source in advance. Every query remains
an abstract call to a supplied total function, not an actual blocking read.

Matches(source,i,wire) is defined recursively: an empty wire requires EOF at i;
a nonempty wire requires the corresponding bit at i and Matches at i+1 for
the tail. Thus EOF appears after every supplied bit, not before the last one.
complete_iff proves the exact equivalence:

    receive(source,B,i).result = complete(wire)
      iff length(wire) <= B and Matches(source,i,wire).

The proof is budget induction, splitting the current source answer and the
recursive outcome. The exhausted-budget/some-bit case cannot complete. In the
successful recursive case, the induction hypothesis supplies both the remaining
length bound and the exact suffix matching condition.

## Counts, the extra query, and observation limits

reads_bound proves reads <= B+1 for every source and offset. made_bound proves
made <= B. complete_cost proves exact values on complete(wire):

    reads = length(wire)+1; made = length(wire).

limited_cost proves exact values on limited:

    reads = B+1; made = 0.

The extra query is necessary in this interface to distinguish EOF immediately
after B bits from an available (B+1)-st bit. That extra bit is not returned as
a completed checkpoint. made=0 on refusal counts only output bit-list cons
construction: pending recursive frames may retain already-read bits.

always_present proves that if every source query returns some bit, every
finite-budget receiver call returns limited. This is a termination/result
theorem about the bounded receiver, not a decision procedure for whether the
source is infinite. A longer finite source can produce the same outcome.

window_congr proves that agreement on indices i through i+B makes the entire
Receipt equal, including counters. The proof shifts the induction window
by one after a present bit. Nothing beyond this finite observation window
can be inferred from the receipt. This is consistent with DR-0027's explicit
observability discipline; it does not expose new alpha/Theta information.

## Integration with the existing restore workflow

restore receives only the snapshot from Source, starting at zero; reference
and row history are still already materialized lists. A limited receiver result
returns InputLimits.limited without parsing, history gating or replay. A complete
wire is passed to DR-0171.restore, preserving its separate resource-refusal
versus checked-result distinction. The existing wire gate is intentionally
retained (a bounded redundant scan), not silently removed from the cost model.

received_result proves equality of the outcome with the old list-based gate
and restore pipeline for a completed receipt. admitted_result combines
complete_iff with DR-0171.admitted_result: given Matches and admitted sizes,
the result is checked with exactly DR-0168.restore's result. resume proves
every final checked(some s) continues on any finite suffix exactly like the
original uninterrupted history++suffix, including preservation of invalidity.

The composition charges reads, made and one receipt-outcome dispatch, in
addition to all DR-0171 charges. restore_bound proves for arbitrary sources:

    charge <= 5B + N(6D+14) + 13.

Proof: reception contributes at most (B+1)+B+1 = 2B+2; the admitted branch
adds DR-0171's 3B+N(6D+14)+11. The limited branch skips that later cost, so
the same nonnegative upper allowance covers it. On successful receipt of L
bits, its reception-plus-dispatch contribution is exactly 2L+2.

## Trust, computation and space boundaries

The Source contract treats none as a declared EOF, not as timeout, pending,
exception or read failure. No physical EOF authentication is proved. A checked
counterexample has source(0)=none but source(1)=some false: the receiver
correctly returns the empty declared prefix and never sees the later bit.
A concrete adapter must not map a transient error or timeout to this EOF value.
Stability/purity of indexed source answers is also assumed by this model.

An executable receiver requires an executable source implementation. A bounded
number of calls to a pure source does not bound the time, memory or I/O cost
inside those calls, and cannot guarantee a real blocking operation returns.
Each source invocation weighs one in this model regardless of its implementation.

made counts just reception's output bit-list cons cells, not Receipt/Outcome
objects, recursive frames, parser-created lists, references, history, GC,
counter arithmetic or total allocation. It is not a peak-memory or stack
bound. This construction avoids full source-list materialization in the model;
it does not prove bounded memory for a real network/file receiver. Existing
DR-0171 resource-model exclusions and independent-history trust assumptions
remain. This remains clock-zero restoration with finite histories.

Next obligations: model EOF separately from source errors/pending responses,
then refine a concrete byte-oriented reader to this pure protocol, with a
verified bit/byte conversion and error behavior. Real allocation/stack bounds,
time limits for source calls and bounded history reception remain separate.

## Regression evidence and reproduction

BoundedReceiveValidation.lean has eight kernel-checked statements: zero budget
with immediate EOF versus a bit; exact two-bit reception versus one-bit budget;
an always-present source; EOF hiding a later bit; nonzero starting offset;
genuine checkpoint reception at the exact limit versus one less; empty received
wire rejected by validation; and an admitted but historically forged checkpoint.
Counts include (reads=3,made=2) on the two-bit complete input, (2,0) on its
one-bit-budget refusal, and (6,0) for budget five against an always-present source.
Composed restoration charges are 43 for the genuine initial checkpoint, 7 for
its budget-five refusal, 9 for empty-wire rejection and 54 for the forgery.

From Nullivance/ with leanprover/lean4:v4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean InputLimitsValidation.lean
    lake build Nullivance.RecognitionBoundedReceive
    lake env lean BoundedReceiveValidation.lean

All six commands exited 0. Default/explicit build counts: 2166/2132 jobs.
The final new-module build has no warnings. Eleven public theorem dependency
audits contain only subsets of propext, Classical.choice and Quot.sound.
The new-source token scan finds no sorry/admit, custom axiom, native_decide or
ofReduceBool. Initial proof-script failures were corrected before final module
and audit runs. These scoped checks are not a publication release gate.
Logs: output/dr0172-bounded-receive-2026-11-18/{build,ResearchValidation,
RecognitionValidation,InputLimitsValidation,module,audit}.log.

SHA-256 (module, audit):

    03f3203553034022946271dda4fa60271e5f7f4ada56e4ea4859d4191f15b3fd
    4a761b5f804dcf2e5774af0a0db78d0795c8ee08e8220855af490d4843ade861

Before adding this extension, 211 tracked Lean/configuration files were
byte-identical between C and F. Verification ran in C, not a fresh toolchain
rebuild on F. Only the new module, audit and this record form the milestone.
Unrelated changes are preserved; no push, publication, submission or deployed
external I/O adapter is part of this work.
