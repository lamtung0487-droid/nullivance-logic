# DR-0170 — Counted parsing, replay and whole-state restoration

17 November 2026. Parent DR-0169 (f5c290f).
Scoped local Lean verification; additive module, unchanged original semantics.

## Claim card

DR-0169 left the full restoration entry point's replay and state-comparison
charges open. Input: an arbitrary finite Boolean snapshot wire, a separately
supplied finite row history, and a starting state. Desired conclusion: a
counted implementation has exactly the original restoration result when the
starting state is canonical, and its modeled charge includes parsing, replay,
all four field comparisons and decision dispatches, including rejected input.

Adversarial candidates: malformed wire with a long history; syntactically
valid empty seed; a forged validity flag; unequal list lengths; early list
mismatch; or a flag mismatch whose cost must not hide expensive list checks.
Genuine invalid states must still restore as invalid, not be repaired.
These are finite-state consistency and algorithmic-cost claims, not new
observability or infinite-recognition results for alpha/Theta.

## Comparison algorithm and proof

Module: Nullivance/Nullivance/RecognitionRowRestoreCost.lean.
Namespace: Nullivance.Recognition.RowRestoreCost.

listEq compares Boolean lists recursively, stopping at a differing head or
length. It charges one list-shape-pair inspection per call and one Boolean-
head equality when both heads exist. It never treats whole-list equality
as one constant-time primitive. listEq_correct proves its Boolean result
equals decidable list equality by induction and explicit head-equality cases.
listEq_bound proves charge <= 2*length(left)+1, independently of the right
length. listEq_self proves the exact pair (true,2*length(list)+1).

compare evaluates and charges both seed and remaining-reference comparisons,
two Boolean flag comparisons and three AND gates. Thus its charge is
seedComparison + referenceComparison + 5. It is an eager four-field comparator:
even an unequal validity or equality flag does not cancel the list charges.
compare_correct proves that its result is true iff the complete records equal,
using listEq_correct, Boolean conjunction and record constructor injectivity.
compare_bound proves charge <= 2*(seed.length+ref.length)+7 for the imported
left-hand state. compare_self attains this bound exactly on equal states.

## Counted restore and exact output equivalence

run receives a preinitialized start state. It invokes DR-0169.parseCounted
once and charges one Option dispatch. On decode failure it returns none with
parser charge + 1; rejected_parse proves this exact equation for any history.
It performs no replay or whole-state comparison on that branch.

On decoded state s, it calls DR-0167.ChunkedCost.run once on the supplied
history and start, compares s to that result once, and charges one final
decision branch. Its charge is parser + 1 + replay + comparison + 1,
whether or not the final comparison accepts. The returned state is the decoded
s only after the comparison succeeds. Neither proof evaluation nor a second
reference replay is part of this executable entry point.

erases proves the returned option equals DR-0168.restore(c,ref,history,wire)
whenever start = initial(c,ref). It uses the parser equivalence of DR-0169,
the replay erasure of DR-0167 and compare_correct. No cost bound is transferred
solely from this semantic equality.

## Composition bounds

Let L = wire.length and R = the DR-0167 replay charge from the supplied start.
decoded_charge proves that after successful decoding the charge is exactly
L+3+R+comparison, using the parser's successful-input exact cost L+1.
Canonical parsing also implies L = 2*(s.seed.length+s.ref.length)+4. Hence
compare_bound yields comparison <= L+3. The all-input theorem bound is:

    run(start,history,wire).charge <= 2L + R + 6.

The malformed-input branch satisfies the same inequality from parser_bound,
although R is then only an unused upper allowance, not executed work.
The historically forged but well-formed branch does execute replay/comparison
and is covered without assuming acceptance.

genuine_exact proves a stronger, sharp statement for every start and history.
For s = feed(start,history), wire = encode(s):

    run(start,history,wire) = (some(s), 2L + R + 6).

Proof: encoded_cost fixes the parser result/charge; replay erasure fixes the
compared state; compare_self fixes the comparison charge; encoded_length
converts field lengths to L. This applies even when s is genuinely invalid.

restoreZero adds one fixed seed-digit construction charge to run(initial(0,ref),...).
The reference is supplied in full and shared, not copied or acquired in this
model. The zero clock has the fixed seed [true]. This wrapper does not charge
arbitrary-clock seed generation as constant work. Its zero_bound combines
the preceding bound with DR-0167.zero_bound:

    restoreZero(ref,history,wire).charge <= 2L + W + 7n + 7,

where n = history.length and W is the sum of all three incoming bit-list
lengths over those rows (DigitImportCost.width). zero_erases gives equality
with DR-0168.restore at clock zero. resume proves that every accepted state
continues on any finite suffix exactly like uninterrupted history++suffix.

## Cost and trust boundaries

The cost is a unit-weight sum of the already specified parser and replay
primitives, the explicit comparator primitives, one parser-result dispatch,
one comparison-result branch when decoded, and one fixed seed digit for
restoreZero. The final branch and fixed seed charge are counted even if an
optimizer could erase them; this is a reference instrumented program, not a
compiler cost correspondence theorem.

This accounts for the declared stages, not every machine instruction.
Parser result-list construction, intermediate Option handling, record/tuple
allocation, pointer operations, most control tests, arithmetic on unbounded
cost counters, stack, garbage collection and I/O are not separately charged.
The earlier replay exclusions remain. No wall-time, bit-complexity or memory
bound follows. General-clock semantics hold for run with a preinitialized
canonical state; its initialization cost is not included. Only the zero-clock
wrapper provides the stated fixed initialization charge and W+7n specialization.

Consistency is relative to independently supplied reference/history. Replacing
both snapshot and history is not prevented. End-of-input must still be supplied
by the caller. There is no cryptographic authentication, byte-level adapter,
version migration, unlimited cognition or termination result on infinite streams.

Next obligations: bound admitted wire/history resources (including a parser
budget and explicit rejection semantics), account for output construction and
stack/space if machine-level resource safety is desired, and supply a separately
proved arbitrary-clock initializer if needed. A linear bound alone is not a
fixed resource cap, as DR-0169.unbounded already demonstrates.

## Verification

Eight kernel examples check: early head/length mismatch charges; eager flag-
mismatch comparison charge 13; genuine empty-history restore 19; malformed
wire skipping a nonempty malformed history at charge 3; empty forged seed
rejected at 15; forged valid state rejected at 23; genuine invalid state
accepted as invalid at 23; and a genuine one-row state accepted at 35.
These supplement the all-input proofs, including failures and exact genuine cost.

Run from Nullivance/ with leanprover/lean4:v4.32.1:

    lake build Nullivance.RecognitionRowRestoreCost
    lake env lean RowRestoreCostValidation.lean
    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean RowCheckpointCostValidation.lean
    lake env lean ChunkedCostValidation.lean

All seven commands exited 0. Explicit/default build counts: 2130/2166 jobs.
The new-module build has no warnings. Fourteen public theorem dependency
audits contain only subsets of propext, Classical.choice and Quot.sound.
The new-source scan finds no sorry/admit, added axiom, native_decide or
ofReduceBool. These are scoped research checks, not a publication release gate.
Logs: output/dr0170-restore-cost-2026-11-17/ (module.log, audit.log, build.log,
ResearchValidation.log, RecognitionValidation.log, RowCheckpointCostValidation.log,
ChunkedCostValidation.log).

SHA-256 (new module, audit):

    a2f2333a338d2819b7927bd6274f33ff5ca48de2ac7177622c1b9faa2024d486
    51ca865e8757dc089f83257d6abf028846feecf98d14255aa78790dcc0399f5d

Before adding this extension, 207 tracked Lean/configuration files were
byte-identical between C and F. Verification ran in C, not a fresh environment
rebuild on F. Only the new module, audit and this report belong to this milestone;
unrelated changes are preserved. No push, publication or submission performed.
