# DR-0171 — Bounded input admission with distinct resource refusal

18 November 2026. Parent DR-0170 (4722f37).
Scoped local Lean verification; additive module, original definitions unchanged.

## Claim card

DR-0170 bounds restore cost in terms of actual input sizes but supplies no
fixed admission policy. DR-0169 already refutes an input-independent constant
parser bound without such restrictions. Here the caller supplies three finite
caps: B Boolean tokens in the snapshot, N rows in the history, and D Boolean
tokens in EACH of the three fields of EACH row. No input well-formedness or
historical correctness is assumed by the gates.

Question: can oversized input be refused without first measuring its complete
length, while preserving the original result for every input within the caps?
Desired evidence: exact admission characterization, bounded gate work, semantic
preservation on admission, and a budget-only bound on the combined workflow.
Counterexample candidates: zero budgets, exact boundary equality, an enormous
field beyond an exhausted row budget, malformed but short data, a short forged
state, and a genuine checkpoint rejected only because its size exceeds B.

Resource refusal must not be interpreted as a proof that a snapshot or the
underlying observation is false. This is a finite computation-policy extension,
not a new alpha/Theta observation or a general cognition theorem.

## Executable gates

Module: Nullivance/Nullivance/RecognitionInputLimits.lean.
Namespace: Nullivance.Recognition.InputLimits.

fits(n,xs) traverses list shapes only, with a decreasing budget. On an empty
list it succeeds at charge one. At budget zero and a nonempty list it refuses
at charge one, without looking into that element. Otherwise it consumes one
outer cell and recurses with budget n-1, adding one shape-inspection charge.
The algorithm does not call List.length. fits_spec proves acceptance iff
length(xs) <= n, by induction on the budget and cases on the list shape.
fits_bound proves charge <= n+1 for EVERY finite list, including oversized
ones. Length is used only in specifications and proofs, not in gate execution.

row(d,x) applies fits to all three bit lists and charges two Boolean AND gates.
It is eager: a failure in one field does not remove the other two gate charges.
RowFits states that all three lengths are <= d. row_spec proves exact agreement
with that predicate; row_bound proves charge <= 3d+5.

history(d,n,xs) consumes at most n rows. It charges one outer-shape inspection
per call and one decision branch per row inspected. At zero remaining rows,
a nonempty suffix is refused without looking at its fields. At positive
budget it applies row; a row failure stops immediately, while success recurses
on the remaining rows. history_spec proves acceptance iff the row count is
<= n and all rows satisfy RowFits. history_bound proves charge <= n(3d+7)+1,
using row_bound and induction over the remaining row budget, on both branches.

width_bound proves that rows satisfying RowFits have total incoming width
W <= 3d * numberOfRows. Its proof is induction over rows and addition of the
three field-length inequalities. This links the caps to DR-0170's replay bound.

## Results must distinguish policy from validation

Outcome has two constructors:

    limited
    checked (result : Option State)

restore first runs the wire gate. Only if it passes does it run the history
gate. Only if both pass does it invoke DR-0170.restoreZero. Each gate decision
adds one dispatch charge. There is no separate full-length pre-scan and no
replay after either gate refuses the input.

Admitted(B,N,D,history,wire) means exactly that the wire length is <= B,
the row count is <= N, and every row's three field lengths are <= D.
limited_iff proves the result is limited iff this predicate fails. It does
NOT claim that the ungated restoration would reject: a genuine six-token
snapshot is a checked success at B=6 but limited at B=5.

admitted_result proves that under Admitted, the result is checked with exactly
the original DR-0168.restore result at clock zero. checked_iff proves the
converse as well, characterizing each checked result by admission and the
original result. resume then inherits complete-state continuation equivalence
for checked(some s), for every finite suffix, by DR-0168.resume_state.

checked none means the admitted snapshot failed parsing or historical-state
validation. checked(some s) means it matched the replay state, which itself
may be invalid as row data. As before, a genuinely invalid saved state is
restored as invalid rather than silently repaired. Size admission certifies
neither source authenticity nor validity of row contents.

## Uniform combined charge

restore_bound proves for EVERY wire, history and supplied full reference:

    restore(B,N,D,ref,history,wire).charge <= 3B + N(6D+14) + 11.

On admitted inputs, the wire gate costs at most B+1 and the history gate at
most N(3D+7)+1. The two dispatches cost two. DR-0170 gives restoration charge
at most 2L+W+7n+7; admission gives L<=B, n<=N and W<=3Dn<=3DN. Summing these
quantities gives the displayed bound. On either refusal branch, skipped later
stages are not charged; their nonnegative upper allowances still bound the
shorter execution. Thus the bound does not require successful restoration
or depend on how far beyond the caps an input extends.

## What is and is not bounded

The new gate charges list-shape inspections, two AND gates per row gate and
the stated decision dispatches. It composes with DR-0170's declared parser,
replay, comparator and fixed clock-zero initialization charges. This remains
an instrumented source-level cost model, not a proof about all machine work.
Budget arithmetic, counter representation, allocation, recursive stack,
garbage collection and other previously excluded work are not separately
counted. Very large configured budgets are still expensive; the theorem
does not select operationally safe values for the caller.

The snapshot, history and reference already exist as in-memory finite lists.
Their construction, file/network reception and storage are outside the gate.
No byte-stream allocation limit, stack bound, OS timeout or infinite-stream
parser is claimed. The full reference is supplied independently and shared;
this module does not bound its acquisition/storage. DR-0170 bounds actual
reference accesses through replay and the imported-left-state comparator.
There is no cryptographic authentication and the EOF and independent-history
assumptions remain. The only initialized entry point here uses clock zero.

Next obligations: a bounded external byte/file adapter enforcing limits before
materialization, and construction/space/stack accounting if machine-resource
safety is desired. A row-level resumable gate could be studied separately;
the present gate is a finite-list admission pass, not streaming I/O.

## Verification and reproduction

InputLimitsValidation.lean has eight kernel-checked regression statements:
zero/exact/oversized list caps; genuine snapshot on both sides of the wire
boundary; malformed short input as checked none; zero row cap ignoring a
large field; per-field overflow; admitted forged validity rejected; admitted
genuine invalid state preserved; and a genuine one-row successful restore.
Concrete combined charges include 29 for the empty-history genuine snapshot,
7 for its size-only refusal at B=5, 7 for a short malformed snapshot, 10 for
row-count refusal, 16 for field-width refusal, and 40 for a checked forgery.

From Nullivance/ with leanprover/lean4:v4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean RowRestoreCostValidation.lean
    lake build Nullivance.RecognitionInputLimits
    lake env lean InputLimitsValidation.lean

All six commands exited 0. Default/explicit build counts: 2166/2131 jobs.
The final new-module build has no warnings. Twelve public theorem dependency
audits show only propext, Classical.choice and Quot.sound. No sorry/admit,
custom axiom, native_decide or ofReduceBool occurs in the new-source token
scan. Initial tactic simplification/arithmetic failures were corrected before
the final module/audit runs. These checks are not a publication release gate.
Logs: output/dr0171-input-limits-2026-11-18/{build,ResearchValidation,
RecognitionValidation,RowRestoreCostValidation,module,audit}.log.

SHA-256 (module, audit):

    2eca814801b5f69bdf0cccc43aac38e8870c54288d013c3cf6dff05eaa1c2a5f
    5afc31f3b8a902a9b5729aaf925a32ebd2d91375caf1ee0f4ded31266d2c9d34

The 209 previously tracked Lean/configuration files matched byte-for-byte
between C and F before this extension. Verification ran in C; no fresh
toolchain rebuild on F is asserted. The new module, its audit and this record
alone form this milestone. Unrelated changes are preserved. No push,
publication, submission or external service call is performed.
