# DR-0177 — Bounded source-to-buffer acquisition agreement checker

19 November 2026 (Asia/Saigon). Parent: DR-0176, commit 9f09a4c.
Scoped local Lean verification; no core axiom/semantic change or publication.

## Claim card

DR-0176 proved that a ByteArray adapter reads its supplied buffer correctly,
but not that acquisition preserved a complete external object. Its truncation
example motivated a separate agreement check rather than inferring completeness
from buffer exhaustion.

Question: given a candidate buffer and a separately supplied source, can a
bounded executable check certify byte-for-byte agreement through the source's
explicit EOF, while preserving waiting/failure/refusal distinctions?

Model: an immutable ByteArray candidate, a fixed total `ByteSource.Source`, and
budget B. Source callbacks are abstract unit-cost observations. The source is
supplied separately to the function; independence, authenticity and physical
honesty are NOT properties established by its type. The model is fixed across
queries and does not express a source changing between acquisition and checking.

Desired conclusion: verified iff buffer.size <= B and the source has exactly
the buffer's byte sequence followed by explicit EOF. A mismatch should be
reported only after complete reception, not on pending/failure/over-budget data.
After verification, restoring the buffer should give the same outcome as
restoring the supplied source. Costs must be bounded independently.

Counterexamples tested: equal lengths with different bytes; a missing/extra
suffix; a correct checkpoint prefix of a longer object; a mismatch followed
by source failure; unlimited byte sources; matching malformed bytes; and the
circular procedure of checking a buffer against a source constructed from itself.

## Executable algorithm and policy

Module: `Nullivance/Nullivance/RecognitionAcquisitionCheck.lean`.
Namespace: `Nullivance.Recognition.AcquisitionCheck`.

`same a bytes i` compares a received list with the indexed suffix of a buffer.
It uses DR-0176's proof-indexed buffer probe, not a prior conversion of the
whole buffer to a list. Both matching bytes and simultaneous list/buffer
exhaustion are required. It short-circuits at the first difference.

`verify B a source` first tests the candidate's size against B. Oversized
candidates return ok(limited) without querying the source. Otherwise it uses
DR-0175's bounded receiver. Source pending/failure remains an outer error with
the original position/code; receiver refusal remains ok(limited). Only a
complete source payload is compared with the candidate, producing ok(verified)
or ok(different). No partial source payload is certified or diagnosed different.

The receiver constructs a bounded list; this is a two-stage, not fused, checker.
It re-observes the supplied source; it does not acquire a new ByteArray, retry
pending responses, authenticate senders or automatically run restoration.
Callers must require verified before using its agreement guarantee. The old
restoration functions remain unchanged and do not implicitly perform this check.

## Proven statements

`same_matches` proves equivalence with DR-0175's Matches relation for the
buffer source, at any starting index. Its proof inducts over the received list
and splits buffer events and byte equality. `same_spec` at index zero proves

    same(a,bytes,0).result = true iff bytes = a.data.toList.

For its forward direction, Matches implies a complete reference receipt by
DR-0175; DR-0176's exact receipt formula forces the returned list to be the
whole array. The reverse direction uses that exact receipt to obtain Matches.

`verified_iff` proves

    verify(B,a,source).result = ok(verified)
      iff a.size <= B and Matches(source,0,a.data.toList).

The forward proof eliminates size refusal and every non-complete reception
branch, applies `same_spec`, then the receiver's complete characterization.
Conversely, the size and Matches hypotheses reconstruct complete reception
and exact comparison success. This rules out missing bytes, additional bytes
BEFORE the observed EOF, or altered bytes relative to this supplied source.

`different_iff` proves

    result = ok(different)
      iff a.size <= B and there exists bytes with length <= B,
          Matches(source,0,bytes), and bytes != a.data.toList.

Thus this result is a witnessed completed mismatch, not a claim that a waiting
or capped source is corrupt. `stop_preserved` proves that on a source stop,
when the size gate passes, the entire output pair is exactly
`(error e, sourceReceipt.reads + 4)`. The stop's origin/index guarantees are
inherited from DR-0175. An oversized candidate deliberately takes precedence.

`restoration_agrees` proves that verified implies equality of the final outcomes
of `ByteBuffer.restore` and `ByteSource.restore` with the same caps, reference
and history. It combines the source completion with DR-0176's finite-result
formula. It relates outcomes, NOT their different cost models, and does not
assert that an agreed payload is a valid checkpoint or a feasible observation.

`self_verified` proves

    verify(B,a,ByteBuffer.source a).result = ok(verified) iff a.size <= B.

This exposes circular checking explicitly: agreement with a source synthesized
from the candidate demonstrates only self-consistency. External acquisition
claims require independent evidence that the supplied source represents the
intended full object. The checker cannot create that evidence from the buffer.

## Declared costs

`same` charges one list-shape inspection, the buffer probe (size access,
comparison, optional fetch), and one event dispatch per call. When comparing
two bytes, it adds one equality test and one equality branch; on equality it
recurses. It allocates no compared-output list. `same_bound` proves

    comparator_charge <= 7 * received_list.length + 5.

The gate charges 3 (size access, comparison, branch). The source receiver uses
its previous reads/made counters. One receipt dispatch is charged, plus the
comparator and its one decision branch only on completion. `verify_bound`
proves on EVERY outcome and input size:

    verification_charge <= 9B + 11.

On completion this is 3 + (B+1) + B + 1 + (7B+5) + 1. The completed list's
length <= B is obtained from the receiver proof, not assumed from buffer size.
Other branches skip comparison and fit the same bound. No restoration charge
is included because verify does not run restoration.

This remains instrumented accounting, not wall time, heap usage, machine-code
verification or cryptographic complexity. Callback internals, underlying I/O,
buffer acquisition/materialization, arithmetic, receiver's uncharged internal
dispatches, allocation/stack/GC, and previous model exclusions remain outside
the bound. A bounded number of callbacks does not make a blocking OS call total.

## Tests and reproduction

`AcquisitionCheckValidation.lean` contains eight kernel-checked statements:
empty/EOF and immediate pending/error; equal versus altered one-byte payloads
with costs 19/15; equal-size mismatch; shorter/longer candidate mismatches;
source failure after a mismatching byte; candidate/source caps; the genuine
checkpoint prefix versus a longer source ending in newline (and successful
agreement cost 64); and verified byte 255 followed by malformed restoration.
These supplement, not replace, the general iff theorems.

From `C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`, with the existing
`leanprover/lean4:v4.32.1` pin, all seven commands exited 0:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean ByteSourceValidation.lean
    lake env lean ByteArrayValidation.lean
    lake build Nullivance.RecognitionAcquisitionCheck
    lake env lean AcquisitionCheckValidation.lean

Default/explicit build counts: 2166/2137. Nine public axiom audits use only
subsets of propext, Classical.choice and Quot.sound. Final module/audit runs
have no warnings/errors. The new-source scan finds no proof holes, custom
axiom, native_decide or ofReduceBool. One initial tactic left an elementary
addition equality; it was closed with omega before final verification. It was
not a counterexample to the statement.

Logs: `output/dr0177-acquisition-check-2026-11-19/{build,ResearchValidation,
RecognitionValidation,ByteSourceValidation,ByteArrayValidation,module,audit}.log`.

SHA-256:

- module: `e1ce6ef8dccf4bcf55ea59aab59adb938c6e32db829086ba45693d0d9da93f31`
- audit: `fd43f7518f2da1394496a2f896e51b16c5e82246b0833372a3d442fce7b7e0c4`

The 221 previously tracked Lean/config files are byte-identical between C and
F. Verification ran in C; no separate fresh F build is claimed. Only this
module, audit and report form the milestone; seven logs are retained locally.
Existing work is preserved. No push, publication, plugin or service purchase.

## Open boundary

Agreement is now executable and characterized against a fixed supplied source.
It is not a proof that an OS acquisition was complete. A dishonest adapter
could report EOF early; observations after an EOF are not checked. A source
changed between acquisition and rechecking describes a different snapshot.
Independence of the source, stable object identity, authoritative EOF, physical
I/O behavior and authentication still need an external acquisition contract.

A next bounded implementation step is a guarded restore entrypoint that cannot
proceed without successful agreement and has a combined cost theorem. It must
retain these external trust conditions rather than imply that a new wrapper
authenticates data. Following the research-method skill, byte agreement, source
completeness, checkpoint validity and alpha/Theta recognition remain distinct.
No new general cognition or unrestricted infinite completeness claim is made.
