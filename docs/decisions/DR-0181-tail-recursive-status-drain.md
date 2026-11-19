# DR-0181 — Tail-recursive status drain after a mismatch

20 November 2026 (Asia/Saigon). Parent: DR-0180, commit 760ad01.
Scoped local Lean verification; additive module, no core change or publication.

## Claim card

Question: can the dead-comparison branch of DR-0180 be implemented with a
tail-position recursive call and accumulators, preserving the observed stop
reason and exact read count while eliminating its unnecessary branch charges?

Model: fixed total byte-event source; remaining byte budget B and starting
index i. The comparison has ALREADY failed. This module does not decide whether
it failed and must not replace the acquisition verifier. The existing immutable
candidate enters the comparison theorem, not the drain implementation itself.

Observations: the same sequential source events, including an EOF/pending/error
at the current position even when the byte budget is zero. An unending sequence
of bytes must still return limited after B+1 queries. A previous mismatch must
not mask a later error or turn budget exhaustion into completed disagreement.

Desired conclusion: status/read equivalence with FusedAcquisition.scan(...,
live=false), zero payload nodes, bounded work and an exact cost comparison on
the SAME declared primitive accounting. Prove the arbitrary-accumulator invariant,
not just the zero-counter entrypoint. Preserve source error indices/codes.

Counterexample candidates: zero budget with EOF versus a byte; immediate error
(no work saving); source failure after an earlier mismatch; starting indices
other than zero; arbitrary incoming counters; endless source; and misuse of
the drain on a valid matching checkpoint. The last case should demonstrate why
the drain is not an independent verifier.

## Executable construction and scope

Module: `Nullivance/Nullivance/RecognitionTailDrain.lean`.
Namespace: `Nullivance.Recognition.TailDrain`.

`loop source budget index reads work` has two accumulator counters. On a byte
with positive remaining budget, its result is DIRECTLY the recursive call with
budget-1, index+1, reads+1 and work+3. There is no payload constructor, recursive
result dispatch, or counter update waiting after that call. Terminal events
return the appropriate status with reads+1, work+3 and made=0.

`drain` initializes both counters to zero. EOF yields different because this
component is used only AFTER an established mismatch. Pending/error keep the
observed location/code; a byte at zero budget yields limited. No ByteArray or
buffer probe is used. `status` is a specification mapping the old receiver's
completed payload to different, leaving errors/limited unchanged.

This is a separately checked replacement primitive for the dead branch. The
existing full FusedAcquisition.check/run entrypoints are NOT changed in this
milestone. No end-to-end speed improvement of those unchanged entrypoints is
claimed. A handoff theorem connects this primitive to a genuinely observed
failed byte comparison, rather than treating a caller's Boolean as evidence.

## Fourteen checked statements

- `loop_exact`: for arbitrary incoming reads r and work w, the entire receipt
  equals (status of original receiver, r+receiver.reads, 0, w+3*receiver.reads).
  Budget induction and event/status case analysis prove the invariant; the
  recursive byte case is closed by exact accumulator arithmetic.
- `drain_exact`: specializes that invariant to zero counters, returning the
  entire receipt, not only a verdict.
- `result_eq`: for any candidate array, drain.result equals the old dead
  scanner result. It combines drain_exact with DR-0180's scan_result.
- `reads_eq`: exact equality with the old scanner's source-read count on the
  same window. Both implementations advance the same sequential indices.
- `mismatch_handoff`: if source(i) is byte x and the existing indexed byte
  comparison actually returns false, the old live scanner's result at budget
  b+1 equals drain's result at remaining budget b and index i+1. The consumed
  mismatch byte is outside the latter's read and work counters. This is a
  result contract, not a whole-wrapper cost or integration theorem.
- `no_payload`: made=0 and the drain can NEVER return verified(bytes), for
  any bytes. It cannot grant permission to restore a candidate.
- `work_exact`: work=3*reads, an exact accounting equation.
- `reads_positive`: at least one source event is observed, even at zero budget.
- `bounds`: reads <= B+1 and work <= 3*(B+1).
- `old_work`: old dead scanner work+2 equals 5*receiver.reads plus eofCredit,
  where eofCredit=2 on completed disagreement and 0 on limited/error.
  This is proved by independent induction over the original implementation.
- `saved_work`: old work = new work + 2*(reads-1) + eofCredit(result).
  It uses old_work, drain_exact and positivity to justify natural subtraction.
- `work_le`: new declared work is never larger than that same dead branch.
- `stop_origin`: any error has a matching actual source event at the returned
  stop index in [i,i+B]. This transports ByteSource.stop_origin through status.
- `all_bytes_limited`: for a source returning a byte at every index, the exact
  receipt is limited, B+1 reads, zero nodes and 3*(B+1) work.

These statements are about finite-budget execution, not completion of an
unrestricted infinite stream. They leave alpha/Theta observability, semantic
recognition, feasibility and checkpoint correctness unchanged.

## Cost and resource boundaries

Both the old dead branch and the new loop use the DR-0180 primitive units:
one fuel dispatch, one source call and one source-event dispatch per query.
The specialized loop omits the old live-flag branch and tail-result dispatch
on every consumed byte; on EOF it also omits the dead live/Boolean branches.
It performs no byte comparison, payload cons or array probe.

For R queries, the new work is exactly 3R. The old work is 5R at EOF and 5R-2
on error/pending/cap refusal. Hence the exact saving is 2(R-1)+2 at EOF, and
2(R-1) otherwise. Immediate errors have equal cost 3; immediate EOF changes
5 to 3. Three bytes followed by EOF use four queries and change 20 to 12.
Three bytes followed by failure use four queries and change 18 to 12.

Unlike comparing DR-0179 and DR-0180's differently detailed scanner counters,
this comparison uses the SAME charged primitive meanings for the old dead
branch and this specialized replacement. It remains abstract operation counting,
NOT elapsed time or machine instructions. Arithmetic on natural-number counters,
function-call/runtime machinery, source-callback internals, record allocation,
GC and physical I/O are excluded as before. Counter values can grow and their
bit sizes are not claimed constant.

The recursive call is syntactically in tail position. This is NOT a theorem
about compiler tail-call lowering, native stack depth, peak heap or constant
memory on the executing machine. No external compiler/runtime correctness
assumption is silently added. A real blocking callback is not shown terminating
by representing it as a total pure function.

## Counterexamples and reproducible verification

`TailDrainValidation.lean` contains eleven `decide +kernel` statements:

1. Zero-budget EOF versus byte at starting index 7.
2. Zero-budget pending and failure preserving index 7 and error code 23.
3. Three-byte completed source: new receipt work 12, old work 20, same four reads.
4. The same source with budget two: limited, work 9 versus 13, same three reads.
5. Start index 4, failure at 7: correct location, work 12 versus 18.
6. Two bytes followed by pending: pending at 2, three reads, work 9.
7. Actual first-byte mismatch followed by failure: old live result and drain
   suffix both preserve failure at 1, not different.
8. Incoming counters reads=7, work=11 plus two bytes and EOF: reads=10, work=20.
9. Endless byte source with budget 100: limited, 101 reads, work 303.
10. A valid six-byte checkpoint is verified by the full checker, but direct
    drain returns different. This checked misuse counterexample establishes
    why the drain must not be used as an acquisition-check entrypoint.
11. Immediate failure saves zero work; immediate EOF saves two units.

Using the existing `leanprover/lean4:v4.32.1` pin, all seven final commands exited
0 from `C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean FusedAcquisitionValidation.lean
    lake env lean ReusedRestoreValidation.lean
    lake build Nullivance.RecognitionTailDrain
    lake env lean TailDrainValidation.lean

Default build: 2166 jobs; explicit new module: 2141 jobs. The separate module
requires the explicit build/audit in addition to the default build. Fourteen
axiom audits contain only subsets of propext, Classical.choice and Quot.sound.
The new-source scan found no proof holes, custom axioms, native_decide or
ofReduceBool. All seven final logs have no warning/error diagnostics.

Logs: `output/dr0181-tail-drain-2026-11-20/{build,ResearchValidation,
RecognitionValidation,FusedAcquisitionValidation,ReusedRestoreValidation,module,audit}.log`.

SHA-256:

- module: `36374e68de63cf207e4234bdb8fd6bb22c58bfca56f881f4c5cb432f56b4eee9`
- audit: `0759a489c3bc13837450fab7572150392d334c38682d12f3857f07a9b16ad19b`

The 229 previously tracked Lean/config files match byte-for-byte between C and
F. Tests ran in C, not an independently rebuilt F environment. Only this module,
its audit and this report belong to the milestone; seven logs remain local.
Existing dirty work, axioms, core semantics and publication packages are untouched.
This is scoped local verification, not a fresh full publication release gate.

## Remaining obligations

This closes the standalone tail-recursive status-drain obligation with exact
result, read and cost correspondence. Integrating it into the live fused scanner
still requires a separate end-to-end accounting proof, including the routing
branch and the prefix already consumed before handoff. The success path remains
recursive and no whole-checker constant-stack claim has been established.

A later explicit streaming state machine or measured compiled implementation
would need its own stack/memory model and verification boundary. Source honesty,
mutable external object identity, physical EOF and general cognition remain
outside these results. No push, publication, plugin call or service purchase.
