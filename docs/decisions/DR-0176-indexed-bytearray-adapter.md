# DR-0176 — Indexed immutable ByteArray adapter with counted access

19 November 2026 (Asia/Saigon). Parent: DR-0175, commit 7e3762c.
Scoped local Lean-checked increment; no core change or publication release.

## Claim card

Question: does an executable indexed ByteArray adapter reproduce the bounded
byte-source model without first traversing the entire array, and what does
its explicit access accounting add to restoration cost?

Model: one immutable Lean `ByteArray`, already materialized, with natural byte
budget B and the existing history/field caps N,D. The reference and history
are separately supplied finite lists. A source event is generated directly
from a bounds test and a proof-indexed array access. Array exhaustion is NOT
a certificate that an external file/socket has reached physical EOF.

Desired conclusion: exactly the original array bytes are received if size <= B;
otherwise reception refuses at the cap. The final outcome agrees with the
DR-0174 finite-byte validator on admitted buffers. Instrumented adapter cost
must be proved independently of the outcome equivalence.

Counterexample candidates: stored zero versus exhaustion; empty array and
zero budget; exact cap versus one byte too many; nonzero/out-of-range starting
index; invalid byte 255; and a truncated external payload whose omitted suffix
would change the validator outcome.

## Implementation and correspondence

Module: `Nullivance/Nullivance/RecognitionByteArray.lean`.
Namespace: `Nullivance.Recognition.ByteBuffer`.

`source a i` checks `i < a.size`. Only the true branch uses `a[i]`, with the
required bound proved to Lean; the false branch returns the model's eof event.
`eof_iff` proves this happens iff size <= i. This includes starting beyond the
end, which intentionally yields an empty suffix. No default zero or panic-based
out-of-range lookup is used. The executable source/probe/receiver do not convert
the entire ByteArray to a list before reception. The receiver still constructs
a bounded byte list on successful completion, for the existing downstream codec.

`listSource` is a specification helper. `source_eq_list` proves function equality
with the optional indexed lookup of `a.data.toList`, using the pinned Lean
ByteArray/Array lemmas. The latter list occurs in specifications and proofs,
not as an executed whole-buffer conversion in the adapter.

`receive_suffix` proves a general reference-receipt formula: given pointwise
agreement of a source suffix with a finite byte list, bounded reception either
returns that entire list with length+1 reads and length output cons, or returns
limited with B+1 reads and zero output cons. The proof inducts on budget, splits
the suffix into empty/cons cases, and shifts the pointwise hypothesis for the
recursive call. `receive_exact` specializes it to the ByteArray source at index 0:

    size <= B: complete(a.data.toList), reads=size+1, made=size
    size > B:  limited, reads=B+1, made=0.

`probe` produces the same event paired with explicit adapter charge. The new
`receive` threads these charges through the recursive receiver. `probe_erases`
and `receive_erases` prove removal of the additional counter yields exactly
the DR-0175 source event and full receipt, including its old counters. Although
the generic event-match syntax contains pending/error branches, this adapter
cannot produce those events: the exact finite receipt rules them out.

`restore_result` proves the instrumented adapter gives the same final outcome
as DR-0175. `finite_result` reduces it further to ok(DR-0174 result) on size <= B,
and ok(limited) otherwise. This distinguishes malformed ASCII, admitted checked
failure, accepted historical state and resource refusal exactly as before.
An accepted state may itself record invalid row observations; acceptance is
historical agreement, not an unconditional assertion of semantic feasibility.

`resume` reuses DR-0175's theorem: an accepted state continues any finite row
suffix as uninterrupted history++suffix from the clock-zero initial state.
This is not a resumable file read or a changing-array theorem.

## Exact access and composed charge

For each `probe`, charge one size access, one index comparison, and one byte
fetch only if the index is in bounds: 3 for a byte, 2 for exhaustion. There is
no separately charged abstract read on top of those operations. `probe_bound`
and `access_bound` prove the total adapter charge <= 3(B+1), including arbitrary
starting indices.

`endCredit` is a specification function, not executed by the receiver: it is
one for a complete receipt and zero otherwise. `access_accounting` proves

    adapter_charge + endCredit(result) = 3 * receipt.reads.

An in-bounds recursive frame contributes exactly three; the final exhaustion
probe contributes two and the one-credit term. The proof follows the receiver
recursion and the in-bounds test. `access_exact`, combined with `receive_exact`,
gives at start index 0:

    size <= B: adapter_charge = 3*size+2
    size > B:  adapter_charge = 3*(B+1).

The instrumented `restore` adds output BYTE-list cons count, one receipt dispatch,
and the existing DR-0174 charge only when reception completes. `restore_exact`
proves equality of its ENTIRE output/cost pair with:

    size <= B:
      (ok(ByteWire.restore(..., a.data.toList).result),
       4*size+3+ByteWire.restore(..., a.data.toList).cost)
    size > B:
      (ok(limited), 3*B+4).

`restore_bound` therefore has an independently proved all-branch bound

    charge <= 14B + N(6D+14) + 19.

Its direct proof combines <=3(B+1) adapter operations, <=B byte cons, one receipt
dispatch, and <=10B+N(6D+14)+15 downstream charge. It does not transfer a cost
bound merely from output equality.

This remains a declared operation model. It does not charge initial buffer
materialization, array allocation, proof-erased bookkeeping, receiver event/
recursive-result dispatches, natural-number arithmetic, stack/record allocation,
or GC. Existing downstream exclusions still apply. No machine-level constant
time, bit complexity, memory bound or wall-clock timeout is claimed. Lean's
ByteArray primitives have external runtime implementations; these proofs concern
their logical specifications, not a separate verification of the C runtime.

## Tests and verification

`ByteArrayValidation.lean` contains eight `decide +kernel` statements covering
zero byte versus exhaustion; zero budget; exact/insufficient cap with exact
access counts; suffix and beyond-end starts; malformed byte versus refusal;
successful initial checkpoint at exact charge 100; the truncation example;
and an empty buffer reaching checked failure rather than source failure.

The truncation example checks both outcomes: the six-byte initial checkpoint
alone is accepted; the same bytes plus a newline are malformed at budget 7.
An external acquisition step that drops that newline and supplies only the
short buffer would alter the verdict. The adapter cannot recover omitted
external evidence from buffer exhaustion. This refutes that stronger inference,
not the buffer correspondence theorem.

From `C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`, using the pinned
`leanprover/lean4:v4.32.1`, all seven commands exited 0:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean ByteSourceValidation.lean
    lake env lean ByteWireValidation.lean
    lake build Nullivance.RecognitionByteArray
    lake env lean ByteArrayValidation.lean

Default/explicit build counts: 2166/2136. Fifteen public axiom audits use only
subsets of propext, Classical.choice and Quot.sound; probe_erases uses none.
The final module and audit have no warnings/errors. The new-source scan finds
no proof holes, custom axiom, native_decide or ofReduceBool. Initial tactic
errors (an already-solved goal and splitting a match instead of its size test)
were repaired; they were proof-script failures, not mathematical refutations.

Logs: `output/dr0176-byte-array-2026-11-19/{build,ResearchValidation,
RecognitionValidation,ByteSourceValidation,ByteWireValidation,module,audit}.log`.

SHA-256:

- module: `76af03cf20b0c1e337dc0841cd0abbc9b040bd0654f33239d4d62569f20d6e8c`
- audit: `8dafa526996b900f806b879b1810993cdd80bd9e60071aa3fcaf758a1b23f301`

The 219 previously tracked Lean/config files match byte-for-byte between C and
F. Checks ran in C; no separate fresh F build is asserted. Only the new module,
audit and this report belong to this milestone; seven logs are retained locally.
Unrelated work is preserved. No push, publication or plugin call was made.

## Remaining boundary

The immutable in-memory adapter obligation is closed at this scope. External
acquisition completeness, source identity/authentication, physical EOF, live
read failures and changing snapshots remain open. Before claiming verified
file import, specify and prove an acquisition-to-buffer contract that distinguishes
a complete object from a truncated/chunked buffer; do not infer it from `.size`.
The research-method boundary remains: buffer integrity, source completeness,
historical agreement and alpha/Theta recognition are different claims. No new
alpha/Theta separation or unrestricted infinite recognition theorem follows.
