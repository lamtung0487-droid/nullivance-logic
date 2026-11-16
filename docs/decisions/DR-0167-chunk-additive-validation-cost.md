# DR-0167 — Chunk-additive validation costs, including invalid tails and empty chunks

17 November 2026. Parent DR-0166 (7e81373).
Locally Lean-checked additive research extension. Existing modules unchanged.

## Obligation and executable model

DR-0166 proved state and verdict equivalence but deliberately left its cost
accounting open. Its fold traverses rows even after invalidity, and its
equality latch short-circuits comparisons after mismatch. Neither cost can
be inferred from output equivalence alone.

ChunkedCost.step mirrors the actual transition with an explicit comparison
branch. It charges one outer-row visit, the SeededImport.step variable-digit
constructors and incoming-digit reads while valid, and one Boolean-pair
comparison only when the row validates, a reference head exists, and the
equality latch is true. If already invalid, it returns the same state at cost
one and does not evaluate the row validator. A newly invalid row still charges
its generation/reading work. step_erases proves exact state equality with
DR-0166.advance, including the short-circuit latch branches.

ChunkedCost.run threads the actual counted transition through a finite list
of rows and adds costs. erases proves its state equals DR-0166.feed.
ChunkedCost.chunks adds one dispatch charge per supplied chunk, including
empty chunks, while carrying the state between chunks. The full reference
is supplied initially, as in DR-0166; it is not independently chunked.

## Exact composition and bounds

append proves that processing concatenated row lists equals sequential
processing with the returned state and the sum of both charges.
chunks_flatten proves, for any starting state and finite chunk list:

    final state = run(start, flatten(chunks)).state
    total charge = run(start, flatten(chunks)).charge + number of chunks.

Thus the data-processing charge is independent of chunking, but total charge
includes the explicitly counted dispatch overhead. Inserting empty chunks
preserves the state and increases total charge. A bound independent of chunk
count would be false even when there are no rows.

invalid_exact proves that an already-invalid state costs exactly n for n
further rows and remains unchanged. outer_lower proves that every run charges
at least n outer visits. These address the previously excluded traversal tail.

For an initially valid state (not necessarily a canonical seed), fused_upper
proves that the counted run costs at most the DR-0165 fused charge plus n.
This is a new cost induction, not a transfer from verdict equivalence:
the invalid-head branch uses invalid_exact for the entire remaining list;
the valid branch relates successor seed/reference/latch states, with zero or
one mark comparison. The latch may save comparisons; it does not skip format
validation while the state remains valid.

With initial clock zero, DR-0165's proved bound then yields:

    row-run charge <= W + 7n
    chunked charge <= W + 7n + k,

where n is the total number of input rows, W sums all three incoming bit-list
lengths over those rows, and k is the number of chunks. zero_bound and
chunks_bound state these results. chunks_matched_iff proves exact encoding
equality with the supplied reference, including order, length and format,
for the counted implementation initialized at any supplied clock c.

## Verification cases and interpretation limits

Seven kernel examples check three empty chunks (charge 3), a valid singleton
(charge 12), its one-chunk form (13), an invalid state fed two more rows (2),
an invalid first row followed by a valid row (5), savings of one comparison
after a mismatch, and a later malformed row overriding mismatch across chunks.

The unit-weight sum combines unlike primitives deliberately: a digit
constructor, an incoming-digit inspection, a Boolean-pair comparison, a row
visit, and a chunk dispatch each weigh one. It is not complete runtime or
bit complexity. The model does not count initializing a seed, fixed half
digits, list-tag tests separately, allocation/garbage collection, machine
integer counter costs, reference acquisition, finalization, serialization,
or network/storage operations. No machine-space claim or elapsed-time
speedup is proved. The instrumented recursion is a reference cost program;
no compiler-level equivalence to fold implementation costs is claimed.

The W+7n+k bound is for clock-zero initialization only. Semantic correctness
has a general clock parameter, but that does not remove the initial-seed
potential needed for a general-clock generation cost bound.
Resume assumes the exact returned state and reference are retained. EOF and
reference authenticity caveats of DR-0166 remain. State authentication after
external serialization, full runtime/space costs and external-source acquisition
remain open; no new core axiom or claim of general cognition is introduced.

## Reproduction

From Nullivance/ with pinned leanprover/lean4:v4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean ChunkedReferenceValidation.lean
    lake build Nullivance.RecognitionChunkedCost
    lake env lean ChunkedCostValidation.lean

All six commands exited 0. Default/explicit build counts: 2166/2127 jobs.
The explicit build checks this standalone module outside the default root.
Ten public axiom audits contain only subsets of propext, Classical.choice,
Quot.sound. Seven examples use kernel decisions. Final new-module build has
no warnings. New-source scan: no sorry/admit, added axiom or native decision
shortcut. Logs: output/dr0167-chunk-cost-2026-11-17/.

SHA-256 (module, audit):

    9e6e802a95d222fe3febea82c16e81a44e9fd778d0306eeb6e3f3b26323440fd
    48fa5bbd0d70ced8f6e1b61f91c4785012215295893b4185bf55c40d8e958d28
