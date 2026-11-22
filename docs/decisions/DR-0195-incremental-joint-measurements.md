# DR-0195 — Incremental intersection with stable packet witnesses

## Question and contract

Can we add one measurement of the same hidden state without reading the old rows,
but obtain the same intersection and the same deterministic conflict as a full
replay (DR-0194)? Yes, for fixed-width closed interval measurements.

Fix n atoms, d = 2n coordinates (truth and falsity per atom), and a packet
of 2d bytes: d lower endpoints followed by d upper endpoints. Each pair must
satisfy 0 ≤ lower ≤ upper ≤ 100 on the existing hundredths scale. The hidden
coordinates are real, not restricted to the grid. The comparison concerns the
same state and hard constraints throughout, not noisy observations of a drifting
state. Bad lengths or invalid intervals are rejected without consuming a row
number. Valid rows are numbered in acceptance order from zero, including those
which make an already contradictory history tighter. Empty history denotes the
ambient box. Closed intervals meeting at a single point remain feasible.

## Construction and proof

The running state is a count and a materialized vector of d records. Each record
holds the largest lower endpoint, smallest upper endpoint, and the first accepted
row attaining each. The first row seeds both witnesses; a later equal endpoint
does not replace its source. Reporting scans coordinates in the DR-0194 order.
It emits the closed intersection or the first contradictory coordinate. The
update signature takes just the cache and the new packet. No older packet,
serialized batch or replay callback is an argument.

| Obligation | Kernel-checked declarations (namespace Recognition.JointAppend) |
|---|---|
| After one append the entire cache equals replay, including ties | append_eq, update_rebuild |
| At every prefix, including rejected attempts, the state equals a rebuild on exactly the accepted rows | replay_state, current_eq, retained_good, update_reject |
| Same result as DR-0194, not just the same success flag | pack_cells, diagnose_eq, run_eq, updated_eq_batch |
| Feasible means precisely all common real states, and some such state exists | feasible_source |
| The conflict identifies two distinct accepted rows, the atom, channel, exact in-bounds byte offsets, values and strict inequality | conflict_source |
| Both old byte references survive appends and still refute feasibility, even if the new report cites another row | evidence_persists, evidence_refutes, live_clash |
| Unit charges on success, rejection, merge and output | check_spec, merge_cost, report_cost, update_ok, update_reject |

The batch comparison encodes the accepted history as a DR-0194 two-plane file
and translates only the two offsets in a conflict. The row identities, selected
coordinate, endpoints and complete feasible box compare literally. For R accepted
rows, coordinate c, lower row i and upper row j, the legacy addresses are
3+i*d+c and 3+(R+j)*d+c. The packet addresses are (i,c) and (j,d+c).
The end-to-end theorem for the legacy byte reader assumes n,R < 256 (one-byte
headers); the explicit-dimension diagnostic, per-prefix state, real semantics
and packet-provenance proofs have no such cap. The packing witness uses threshold
byte zero; thresholding plays no role in this geometric check. We do not claim
equivalence to silently including a rejected packet in the batch.

Example (n=1): append [20,0,40,100] then [60,0,80,100]. The truth coordinate
would have to be at least 60 and at most 40. The lower source is row 1 byte 0;
the upper source is row 0 byte 2. Duplicating the second row keeps the same
certificate. In the rewritten batch the upper byte moves from 7 to 9; in the
original packet it is still 2. A later lower endpoint 70 can become the new
witness, without invalidating the older 60 > 40 certificate.

## Cost per attempted packet

| Outcome | Exact tariff |
|---|---:|
| Wrong byte length | 2 |
| Right length, invalid interval | 2 + 4d |
| First accepted packet | 1 + 7d + W |
| Later accepted packet | 1 + 9d + W |

W is 1+2d output words for a feasible box and 9 for a conflict. The accepted
path charges one length check, 4d for checking both endpoints and both
comparisons, 2d (first) or 4d (later) for reading the new endpoints again and
merging, then d comparisons to report and W to export. A rejection charges one
error word. This is the instrumented logical tariff, not elapsed time or an
instruction count. In particular it does not separately charge vector/list
allocation and traversal overhead, formatting, OS reads, or variable-width
integer operations. The CLI reads the new file before checking its length, so
rejecting an oversized file is not constant-time file I/O. With fixed scalar
word costs, a valid update is linear in width, independent of previous row
count. Retained state is one count and 4d scalar fields; unbounded row indices
are not fixed-size in bits. Independently re-reading old witnesses requires an
external archive of the original packets and their accepted order. Paths and
files are not authenticated by the model. Restoring an arbitrary external
cache, persistence across restart, and moving-state data are not proved here.

## Reproduction

From the repository root:

    python -B scripts/Test-LeanResearchGate.py
    python -B scripts/Verify-LeanResearch.py --jobs 6
    python -B scripts/Test-JointAppend.py

From Nullivance/: `lake env lean --run ReadJointStream.lean ATOMS [ROW_FILE ...]`.
The CLI prints the accepted row ID and path, local byte offsets and cost.
Exit 2 if any input is rejected, otherwise 1 for a final conflict, else 0;
OS exceptions are not logical conflicts. The Python test reads the cited
bytes, independently recomputes each prefix, and compares the final result
of each stream against the previous batch CLI on independently packed bytes.

Verified locally on 22 November 2026 against DR-0194 (a06b1ed): Lean 4.32.1,
9 gate controls, 215/215 library modules in the build (3214 jobs), 55/55
top-level Lean checks, 57/57 commands passed, 276 gate inputs unchanged.
The new audit contains 14 executable guards and 16 dependency reports; each
reported dependency is in {propext, Classical.choice, Quot.sound}. Two real
file sequences covered 9 attempts (7 accepted, 2 rejected). The gate receipt
is output/lean-research/20261122T122120Z-ffc9e2c1/receipt.json, SHA-256
785a2dfea0e37b40f33a0d31b4c8483c0f0885413d51882b584db65349d03f7e;
the separate append-file-smoke.log in that directory has SHA-256
197d369cbe78bc007c5ac5ab1410bbc4ac357f13f00a1afd5bb049229215a5d4.
