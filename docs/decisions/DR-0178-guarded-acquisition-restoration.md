# DR-0178 — Guarded acquisition-to-restoration entrypoint

19 November 2026 (Asia/Saigon). Parent: DR-0177, commit 5fe2918.
Scoped local Lean verification; additive module, no core change or publication.

## Claim card

DR-0177 characterized an executable agreement checker but left callers free
to ignore it and invoke the old restoration functions. This increment adds
a single entrypoint that gates restoration on verified source-buffer agreement.

Model: the SAME immutable ByteArray is supplied to both stages; a fixed total
byte-event source is supplied separately. Byte cap B, history cap N, field cap
D, reference and row history retain their existing meanings. Source identity,
honesty, independence and physical EOF remain external trust conditions.

Question: can any unsuccessful agreement result reach restoration? Can the
combined result be characterized against the existing source-based validator,
and can its actual branch-dependent declared cost be bounded?

Desired conclusions: all failed gates stop before restoration and preserve
their reasons; a returned restoration-stage result is equivalent to successful
agreement plus the corresponding old restoration result; accepted state
continuation remains identical to uninterrupted history processing. Equality
of outputs must not be used to infer equality of stage costs.

Counterexamples: a locally restorable checkpoint prefix that disagrees with a
longer source; agreement on malformed byte 255; matching empty input that is
not a valid checkpoint; a source failure immediately after a correct payload;
and a history-cap refusal after agreement versus a cap refusal before it.

## API and execution policy

Module: `Nullivance/Nullivance/RecognitionGuardedRestore.lean`.
Namespace: `Nullivance.Recognition.GuardedRestore`.

`run` invokes `AcquisitionCheck.verify` once. Its outer result is Except Stop
Outcome. Outcome is either refused(reason), where reason is limited/different,
or restored(ByteWire.Outcome). An acquisition pending/error is propagated as
the outer error. Gate refusal gives refused with no call to ByteBuffer.restore.
Only verified takes the branch that calls ByteBuffer.restore on the same `a`.
That call does not re-query the external source; the original source-based
restorer appears in the specification for comparison, not as a second execution.

The restored tag means the restoration STAGE was reached, not that a state was
successfully recovered. It preserves malformed, limited and checked(None/Some)
from ByteWire. In particular, refused(limited) and restored(limited) identify
different stages and are not merged. The old public APIs are unchanged: this
entrypoint enforces its own order, not a repository-wide prohibition on callers
using lower-level functions directly.

## Proven statements and proof sketches

- `refusal_exact`: given either non-verified gate verdict, the entire result
  pair equals (refused reason, gate cost + 1), independently of the reference,
  history and restoration parameters N,D. It follows by reducing the selected
  branch. No restoration charge is hidden in this branch.
- `stop_exact`: similarly, an acquisition stop is returned unchanged with
  gate cost + 1. Saved position/code are not relabeled.
- `verified_exact`: on verified agreement, the entire pair is the wrapped
  ByteBuffer restoration outcome with EXACT cost gate + buffer restore + 2.
  This accounts for the gate dispatch and the restoration-outcome wrap dispatch.
- `restored_buffer_iff`: run returns restored(out) iff verification returns
  verified AND ByteBuffer.restore returns ok(out). Case analysis of the gate
  and the downstream Except result proves both implications.
- `restored_source_iff`: equivalently, a.size <= B and the source matches all
  array bytes followed by explicit EOF, AND ByteSource.restore returns ok(out).
  This combines the preceding iff with DR-0177's verified characterization and
  restoration-agreement theorem. It covers failure/refusal outputs as well as
  accepted checkpoints; it is not an unconditional promise of success.
- `refusal_iff`: each refused reason occurs exactly when the agreement gate
  returns the corresponding non-verified verdict. Downstream outcomes cannot
  masquerade as acquisition refusals.
- `error_iff`: an outer error occurs exactly when verification returns that
  same error. DR-0176's finite-buffer result rules out an additional source error
  from ByteBuffer.restore, whose raw type still includes the generic error case.
- `resume`: an accepted restored state continues any finite row suffix exactly
  as uninterrupted history++suffix from the clock-zero initial state. It uses
  `restored_buffer_iff` and DR-0176's continuation theorem.

Acceptance still means equality with the independently supplied history's
state, not unconditional feasibility of its observations. A restored state can
retain the earlier invalid-row status. No alpha/Theta theorem gains assumptions
about physical provenance or recognition merely from passing this gate.

## Declared cost and limits

`cost_bound` proves on all inputs/outcomes:

    run cost <= 23B + N(6D+14) + 32.

The successful-gate branch adds the independently proved bounds 9B+11
(DR-0177 verification), 14B+N(6D+14)+19 (DR-0176 buffer restoration), and two
dispatches. Other branches add only one dispatch to verification cost.
`rejected_cost_bound` proves, whenever the gate does not return verified:

    run cost <= 9B+12.

These are operation counters with the original stages' declared units and
exclusions. Callback internals, source acquisition, materialization of input
reference/history, uncharged receiver dispatches, arithmetic, runtime allocation,
stack, GC, physical I/O and authentication are not newly charged by this wrapper.
There is no wall-clock, full memory, C-runtime, or machine-instruction guarantee.
The agreement check and buffer restoration use different access accounting;
their actual declared costs are added, not equated through output correspondence.

## Kernel regressions and reproducibility

`GuardedRestoreValidation.lean` has eight `decide +kernel` statements covering:
immediate pending/error (cost 6) versus checked-invalid empty input (cost 26);
mismatch with empty versus malformed history (both cost 16); candidate cap
refusal (cost 4); correct six-byte checkpoint acceptance (cost 166); a valid
short checkpoint blocked against a longer newline-terminated source; agreement
on 255 reaching malformed (cost 36); downstream history-cap refusal with its
distinct tag; and error at index 6 after correct payload (cost 12).

The truncation regression checks both facts: the old unguarded buffer restorer
accepts the short checkpoint, while run refuses it when the supplied full source
contains the extra byte. This does not protect against a dishonest source that
itself suppresses that byte and reports EOF early.

From `C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance` with the existing
`leanprover/lean4:v4.32.1` pin, all seven commands exited 0:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean AcquisitionCheckValidation.lean
    lake env lean ByteArrayValidation.lean
    lake build Nullivance.RecognitionGuardedRestore
    lake env lean GuardedRestoreValidation.lean

Default/explicit build counts: 2166/2138. Ten public axiom audits use only
subsets of propext, Classical.choice and Quot.sound. Final module/audit runs
have no warnings/errors. New-source scan finds no proof holes, custom axiom,
native_decide or ofReduceBool. An initial tactic left a simple addition equality
in the exact-cost proof; omega closed it before final verification. This was a
proof-script correction, not a mathematical counterexample.

Logs: `output/dr0178-guarded-restore-2026-11-19/{build,ResearchValidation,
RecognitionValidation,AcquisitionCheckValidation,ByteArrayValidation,module,audit}.log`.

SHA-256:

- module: `363f553e231a8791ba4d188eb499348d9ffd490e16d5a36562926391ef9a751e`
- audit: `59b8318fbf00dcbfcf1a60aa28806bed048c05f9c1df046d2a425bc5201190ca`

The 223 previously tracked Lean/config files are byte-identical between C and
F. Verification ran in C, not an independently rebuilt F environment. Only
this module, its audit and this report form the milestone; seven logs are
retained locally. Existing changes are untouched. No push, publication, plugin
call, purchase, new axiom or change to core semantics.

## Remaining obligations

This closes the guarded-composition obligation within the fixed-source,
immutable-buffer model. It does not establish authentic acquisition, stable
physical object identity or OS/file-reader behavior. The source could be
constructed from the candidate itself (DR-0177's self_verified theorem), lie
about EOF, or fail to model a changing real object. Those trust conditions
remain explicit, not silently supplied by the wrapper.

A further implementation obligation is to reuse the already compared payload
instead of rematerializing the candidate during restoration, with independent
proofs of result equivalence and cost savings. This must retain the successful
agreement condition, not replace it with a cached Boolean of unknown origin.
Following the research-method discipline, agreement, checkpoint correctness,
feasibility and semantic recognition stay separate. No complete cognition or
unrestricted infinite completeness claim is made.
