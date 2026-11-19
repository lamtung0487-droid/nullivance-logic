# DR-0179 — Reuse the verified byte payload for guarded restoration

19 November 2026 (Asia/Saigon). Parent: DR-0178, commit f7ba893.
Scoped local Lean verification; additive module, no core change or publication.

## Claim card

Question: can the payload already received and compared in DR-0177/0178 be
passed directly to the finite byte-wire validator, avoiding a second traversal
and list construction from the candidate ByteArray, without weakening the gate?

Model and hypotheses: the same immutable candidate ByteArray a; fixed total
byte-event source; byte cap B, history cap N, field cap D; existing reference,
row history and restoration semantics. The new run takes these ordinary inputs,
NOT a caller-supplied success flag or a caller-supplied verified payload.

Observation: raw byte sequence followed by the source's explicit EOF. Successful
comparison must bind the retained payload to the entire candidate. Source
honesty, independence, stable external object identity and real I/O behavior
are not inferred from this observation. Neither old nor new gate authenticates
the supplied source or certifies that the independent row history is feasible.

Desired conclusion: the new entrypoint has exactly the old result for ALL
inputs, with separately proved branch-dependent costs. Rejection and source
errors retain their exact results and costs; successful comparison saves the
candidate re-reception cost even when subsequent checkpoint validation fails.

Counterexample candidates: forged cached success; mismatching payloads;
correct checkpoint prefix versus a longer source; matching malformed raw byte;
empty input; zero cap; source without EOF; downstream history cap; and a source
error after a visibly mismatching prefix. These are not interchangeable errors.

## Executable interface and proof statements

Module: `Nullivance/Nullivance/RecognitionReusedRestore.lean`.
Namespace: `Nullivance.Recognition.ReusedRestore`.

`check` follows the existing size gate, bounded ByteSource.receive and indexed
AcquisitionCheck.same comparison. Its successful verdict carries the received
list itself. It neither converts a to a list nor receives the source twice.
This is reuse of an immutable list value in the functional implementation, not
a proof about physical heap pointer identity or the compiled allocator.

`run` calls check internally. It propagates pending/error and both refusal
reasons. On success only, it passes that list to ByteWire.restore and returns
the same GuardedRestore.Outcome type. Old APIs remain unchanged. The Verdict
constructors are ordinary data, not cryptographic credentials; run does not
accept an externally constructed Verdict, which is the relevant API boundary.

Eleven public statements are audited:

- `check_exact`: complete result-and-cost normalization against the original
  AcquisitionCheck.verify. Only the successful verdict gains the candidate's
  byte sequence. This uses case analysis of size, receiver status and comparison;
  the successful comparison's `same_spec` supplies byte equality. The occurrence
  of a.data.toList in the theorem is a specification, not executable conversion.
- `checked_payload_iff`: check returns verified(bytes) iff a.size <= B, the
  source Matches a.data.toList including EOF, AND bytes = a.data.toList. Thus the
  returned bytes have length <= B as well; arbitrary payload substitution cannot
  satisfy this statement. It combines check_exact and the old verified_iff.
- `check_cost`: the new checker and the old checker have equal declared costs
  on every branch. Retaining the list reference incurs no additional traversal
  in this counter model; no unproved result-to-cost inference is used.
- `verified_exact`: on verified agreement, run returns the finite ByteWire
  restoration outcome, with exact cost verify + ByteWire.restore + 2.
- `rejected_exact`: whenever verification is not successful, the ENTIRE pair
  returned by run equals the old GuardedRestore.run pair.
- `result_eq`: unconditional output equality with GuardedRestore.run. In the
  positive branch, agreement supplies the size bound needed by the finite-buffer
  restoration theorem; the negative branch uses rejected_exact.
- `saved_cost`: on verified agreement, new cost + (4*a.size+3) = old cost.
  This uses ByteBuffer.restore_exact independently of result_eq.
- `cost_le`: new cost is no larger than old cost for any input. Positive gates
  are strictly cheaper since 4*a.size+3 > 0, including the empty candidate;
  rejected gates have equal cost.
- `cost_bound`: unconditional bound 19B + N(6D+14) + 28.
- `restored_source_iff`: the new result is restored(out) exactly when candidate
  size is within B, the supplied source Matches all candidate bytes plus EOF,
  and the old source-based restoration result is ok(out). This is transported
  through result_eq, not a second execution of the source reader.
- `resume`: an accepted checkpoint continues any finite row suffix just like
  uninterrupted processing of history++suffix from the existing initial state.

As before, restored means the validation stage was reached, NOT necessarily
that a checkpoint was accepted. Restored malformed, limited or checked(None)
are retained. An accepted checkpoint can still retain an invalid-row status
from the old reference-processing semantics. No alpha/Theta observability or
factive-recognition assumption is changed by this optimization.

## Cost interpretation and computability

The successful old path paid for candidate re-reception: 3L+2 adapter operations,
L list-node constructions and one receiver-result dispatch, where L=a.size.
Their sum is 4L+3. The new path removes that stage and keeps both wrapper
dispatch charges. All receive/compare/decode/history-validation costs remain.

Adding the independent bounds gives:

    check <= 9B+11
    finite byte-wire validation <= 10B+N(6D+14)+15
    new run <= 19B+N(6D+14)+28

The previous bound was 23B+N(6D+14)+32. Rejected runs retain the old 9B+12 bound
by rejected_exact and DR-0178. Exact savings depend on actual candidate length,
not solely on the configured maximum B. A six-byte accepted checkpoint goes
from 166 to 139 declared units; matching malformed byte 255 goes from 36 to 29;
empty matching input returning checked(None) goes from 26 to 23.

These are the existing abstract operation counters, not timings, instructions,
bit complexity or a full memory bound. List-reference carriage, runtime
allocation/GC, arithmetic, callback internals, source acquisition, physical I/O,
authentication and reference/history materialization are not newly accounted
for. Actual pointer sharing and C-runtime behavior are not Lean-certified here.
The code is structurally bounded and uses decidable byte comparison; it has no
classical-choice computation or unbounded search. Termination of a real callback
is not established by modeling it as a pure total function.

## Kernel regressions and reproducibility

`ReusedRestoreValidation.lean` contains eleven `decide +kernel` statements:

1. Matching raw byte 255 returns verified([255]) with checker cost 19.
2. Immediate pending/error remain cost 6; empty EOF gives checked(None), cost 23.
3. Byte mismatch with empty or malformed history remains refusal, cost 16.
4. Candidate over zero cap is refused before querying an erroring source, cost 4.
5. Six-byte checkpoint is accepted with new cost 139 and old cost 166.
6. A locally valid truncated checkpoint is refused against a longer source.
7. Matching byte 255 reaches malformed, cost 29; agreement is not syntax validity.
8. Successful acquisition followed by history-cap refusal keeps restored(limited).
9. A source failure at index 6 after correct payload remains error, cost 12.
10. Endless byte source with B=1 is limited, cost 7, even if the prefix matches.
11. First byte mismatch followed by failure at index 1 returns the failure,
    cost 7, NOT different. This preserves the existing receive-before-compare
    policy and refutes naive result-equivalence for immediate mismatch rejection.

From `C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`, using the
existing `leanprover/lean4:v4.32.1` pin, all seven final commands exited 0:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean GuardedRestoreValidation.lean
    lake env lean AcquisitionCheckValidation.lean
    lake build Nullivance.RecognitionReusedRestore
    lake env lean ReusedRestoreValidation.lean

Default build: 2166 jobs; explicit new module: 2139 jobs. The new module remains
separate, so its explicit build and audit are necessary in addition to the
default build. Eleven axiom reports contain only propext, Classical.choice and
Quot.sound. Source scan found no proof holes, custom axioms, native_decide or
ofReduceBool. Final seven logs have no warning/error diagnostics.

During development, one log-path setup error prevented an initial command
invocation; the output directory was corrected. The first actual Lean build
found two tactic issues (substitution ordering and an unclosed propositional
goal). They were corrected without changing statements or definitions. Only
the final successful runs are the verification evidence, not those attempts.

Logs: `output/dr0179-reused-restore-2026-11-19/{build,ResearchValidation,
RecognitionValidation,GuardedRestoreValidation,AcquisitionCheckValidation,module,audit}.log`.

SHA-256:

- module: `98c93b802d757eed8dc60611f14b3fb21e3dfa98f769cd496983769561fb2e0a`
- audit: `ea15579cb8a81fe5b1f26d646cf40a9c314a0af59a6204bc15e2834c83e4e479`

The 225 previously tracked Lean/config files match byte-for-byte between C and
F. Tests ran in C, not as an independent rebuild in F. Only the new module,
audit and this report belong to this milestone; seven logs are retained locally.
No old file, axiom, core definition, publication package or existing dirty work
is changed. This is scoped local verification, not a new full-release-gate run.

## Remaining obligations

This closes DR-0178's verified-payload reuse obligation in its fixed-source,
immutable-buffer model. It does not establish authentic external acquisition,
real mutable-file stability, finite-memory bounds or physical reader behavior.

A useful further obligation is a fused receiver/comparator. Regression 11
shows that immediate mismatch rejection is NOT output-equivalent to the current
policy when a later pending/error is observable. Such an optimization must
either continue observing statuses within the old budget to preserve precedence,
or specify a deliberately different API policy rather than claim equivalence.
Its termination, returned payload invariant and actual counters need separate
proofs. No claim of full cognition or unrestricted infinite completeness is made.
