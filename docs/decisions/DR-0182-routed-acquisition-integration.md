# DR-0182 — Integrate the tail drain into guarded acquisition

20 November 2026 (Asia/Saigon). Parent: DR-0181, commit ef7431d.
Scoped local Lean verification; additive module, no core change or publication.

## Claim card

Question: can the DR-0181 drain replace the dead-comparison execution inside a
complete acquisition/restoration entrypoint, with end-to-end result, read,
payload-construction and work guarantees including routing and the consumed prefix?

Model: the same immutable ByteArray, fixed total byte-event source, byte cap B,
reference/history, history cap N and field cap D as DR-0180. The new entrypoint
does not accept an externally supplied live flag or cached verification verdict.
Only an actual indexed byte comparison can route into the status-only drain.

Required distinctions: mismatch is not a completed source; EOF is not a byte;
budget exhaustion is not successful acquisition; matched bytes can still be a
malformed checkpoint; checkpoint agreement does not establish history feasibility
or physical source honesty. Pending/error must preserve position and code even
when a byte mismatch was observed before it.

Desired conclusions: exact outputs, read counts and payload-node counts equal
DR-0180; declared work never increases on ANY input; accepted checkpoint
continuation and the source-agreement condition remain unchanged. A cheaper
suffix alone is insufficient: the routing branch and pre-handoff work must be
included in the proof.

Counterexample candidates: first versus last byte mismatch; source shorter or
longer than candidate; immediate failure after mismatch (may tie in cost);
zero cap; matching malformed raw byte; empty invalid checkpoint; and a valid
checkpoint wrongly rejected by an unconditional call to the standalone drain.

## Executable integration

Module: `Nullivance/Nullivance/RecognitionRoutedAcquisition.lean`.
Namespace: `Nullivance.Recognition.RoutedAcquisition`.

`scan` is a live scanner without a live Boolean parameter. Each observed byte
with positive remaining budget is compared using the existing byteTest. A true
test recurses into the live scanner; a false test calls TailDrain.drain on the
remaining budget and next index. The head byte and its comparison have already
been consumed and are charged by `attach`, which handles the returned status.
Only a verified suffix receives a prepended payload byte. The drain cannot
produce such a suffix. The candidate is still checked for exhaustion at EOF.

`check` retains the candidate-size admission gate and starts scanning at zero.
`run` gates the existing ByteWire.restore on successful verification, returning
the same GuardedRestore.Outcome. Errors, acquisition limited/different, and
downstream malformed/limited/checked(None/Some) remain distinct.

This provides a complete NEW callable entrypoint; it does not replace or edit
the old functions or change downstream callers automatically. Their availability
allows direct regression comparisons and leaves existing work untouched.

## Seventeen checked statements and proof structure

`Refines` is a specification conjunction: equality of result, reads and made,
plus a separate work inequality. It is not a Boolean trust flag or a definition
that assumes the desired refinement. The implementation is proved to satisfy it.

- `attach_refines`: prefix attachment preserves this relation when the same
  byte/test cost is applied. This accounts for the prefix's dispatch and cons
  costs even when the recursive route differs.
- `drain_refines`: DR-0181's result/read equalities and work inequality, together
  with the old dead branch's zero-payload invariant, supply the handoff relation.
- `old_byte`: exact rewriting of the old live scanner's byte branch as attach
  applied to its recursive receipt. It is proved by status case analysis.
- `scan_refines`: budget induction proves the full four-part relation. At an
  observed byte, a true test uses the live induction hypothesis; a false test
  uses drain_refines. Attach transports the relation through the consumed head.
  EOF removes one now-unneeded live-flag branch; immediate errors/cap refusals
  retain the old receipt and cost.
- `scan_result`: unconditional result equality with the old live scanner,
  including the exact verified payload, status, error index and code.
- `scan_reads`: equality to ByteSource.receive's read count on the same window.
- `scan_made`: made equals verified payload length, or zero on other outcomes.
- `scan_work_le`: declared scanner work never exceeds the old live scanner's.
- `check_refines`: the unchanged size gate and receipt wrapping preserve all
  four components, including zero reads when the candidate exceeds its cap.
- `checked_payload_iff`: verified(bytes) iff candidate size <= B, the source
  Matches all candidate bytes including EOF, and bytes equals the candidate's
  full sequence. This implies the returned payload length is at most B.
- `check_made`: the same zero-or-verified-length property for the public checker.
- `check_bounds`: reads <= B+1, made <= B, work <= 12B+13, obtained by refinement
  and the established DR-0180 bounds, not by unproved cost transfer.
- `run_result`: the whole restoration entrypoint returns exactly DR-0180's result.
- `run_work_le`: the whole entrypoint's declared work never increases. Result
  equality routes both versions to the same finite byte-wire validation, while
  check_refines compares their acquisition costs. The refusal/error cases are
  included; this is not restricted to successful checkpoints.
- `restored_source_iff`: restored(out) occurs exactly with size admission,
  source/candidate agreement including EOF, and the existing source-based
  restoration outcome out. The source-based validator is a specification here,
  not an extra source execution by the implementation.
- `run_bound`: total declared work <= 22B+N(6D+14)+30.
- `resume`: successful restoration continues any finite suffix exactly as
  uninterrupted processing of the supplied history followed by that suffix.

These preserve the existing recognition pipeline's contracts without changing
alpha/Theta semantics, feasibility tests or factive-knowledge assumptions.
A validly restored state may retain invalid-row status as before. Neither byte
agreement nor state agreement makes an infeasible history into knowledge.

## Cost model and concrete limits

The comparison uses the SAME primitive meanings as DR-0180/0181. At each
consumed live byte, the new implementation charges source/fuel/event (3), its
explicit routing branch (1), returned-status dispatch (1), the existing indexed
byte test, and a cons (1) only on a verified suffix. The old implementation's
live-flag branch (1) is absent, but the routing branch is present; it is not
silently free. At EOF, the new live scanner charges source/fuel/event (3), end
test and Boolean-result dispatch (1), without the old extra live-flag branch.

The drain uses its proved 3 units per query; its saved work is propagated through
all preceding live frames, the public checker and the restoration wrapper. The
generic upper bounds are conservative inherited bounds, not tight worst-case
formulas or promises that every run is strictly cheaper.

Kernel-checked examples, including size-gate and wrapping costs:

| Input | New checker work | DR-0180 checker work |
|---|---:|---:|
| Three bytes, mismatch at first, then EOF | 24 | 30 |
| Three bytes, mismatch at last, then EOF | 40 | 42 |
| One mismatching byte then immediate failure | 18 | 18 |
| Valid six-byte checkpoint | 83 | 84 |

The six-byte checkpoint's entire restoration cost is 158 versus 159. Its
outcome, seven source reads and six payload nodes are identical. The equality
case above refutes a blanket claim of strict improvement on every input.

Counters exclude arithmetic bit costs, callback internals, physical I/O,
record allocation/GC and runtime machinery as before. The false route uses a
tail-position drain, but live prefixes still have pending attachment frames;
the success path remains recursive. No whole-checker constant-stack/constant-
memory theorem, compiler tail-call guarantee or wall-clock claim follows.
The fixed pure source model still does not certify authentication, source
independence, mutable-file identity, physical EOF honesty or callback termination.

## Reproducibility and adversarial examples

`RoutedAcquisitionValidation.lean` contains ten `decide +kernel` statements:
empty EOF versus pending; early and late mismatch cost comparisons; oversized
candidate with zero reads; mismatch followed by failure with equal old/new work;
mismatch followed by pending versus an endless byte source stopped at the cap;
valid six-byte checkpoint with exact payload/read/node/cost values; matching
malformed byte versus invalid empty checkpoint; truncated checkpoint versus
downstream history-cap refusal; and a source shorter than the candidate.

All seven final commands exited 0 from
`C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`, using the existing
`leanprover/lean4:v4.32.1` pin:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean FusedAcquisitionValidation.lean
    lake env lean TailDrainValidation.lean
    lake build Nullivance.RecognitionRoutedAcquisition
    lake env lean RoutedAcquisitionValidation.lean

Default build: 2166 jobs; explicit module: 2142 jobs. The separate new module
requires its explicit build/audit in addition to the default build. Seventeen
axiom reports contain only subsets of propext, Classical.choice and Quot.sound.
The new-source scan found no proof holes, custom axioms, native_decide or
ofReduceBool. All seven final logs have no warning/error diagnostics.

Development note: direct simplification did not identify the old scanner's
nested result match with the attachment helper. The explicit old_byte lemma,
proved by case analysis, closed that proof-script mismatch without changing
the algorithms or target claims. Earlier failed build attempts are not counted
as passes; the final successful builds/audits are the verification evidence.

Logs: `output/dr0182-routed-acquisition-2026-11-20/{build,ResearchValidation,
RecognitionValidation,FusedAcquisitionValidation,TailDrainValidation,module,audit}.log`.

SHA-256:

- module: `5860c2981d16abcf9e6e5cfb17fef4abb537c61928916ea26a2db2c7c2661e9c`
- audit: `d2338eedc53674695bb1bde297c435985b4cd4fcadea61fc71711e515d27916e`

The 231 previously tracked Lean/config files match byte-for-byte between C and
F. Tests ran in C, not an independently rebuilt F environment. Only this module,
its audit and this report belong to the milestone; seven logs remain local.
Existing dirty work, core axioms/semantics and publication artifacts are untouched.
This is scoped local verification, not a new full publication release gate.

## Remaining obligations

This closes DR-0181's integration obligation, including routing, consumed prefix
and whole-entrypoint work comparison. It does not close the live/success-path
stack question. A fully iterative or accumulator-based success path would need
to account for payload ordering, any reversal/export work, and temporary nodes
that might be constructed before a later rejection. It must not inherit the
zero-rejected-payload construction invariant without a new proof or a clearly
different allocation model. Physical-memory and runtime validation remain separate.
No complete cognition or unrestricted infinite completeness claim is made.
