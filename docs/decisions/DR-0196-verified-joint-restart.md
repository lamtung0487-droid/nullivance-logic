# DR-0196 — Restart from a snapshot checked against original measurement packets

Parent: DR-0195 (490c03d). No change to the original logic, interval semantics,
measurement or append protocol. This is strict **state correspondence**, not a
claim about the identity or authenticity of archived bytes.

## Claim and boundary

Given the fixed schema n, independently retained accepted original packets in
order, and untrusted snapshot bytes, decide whether every archived packet is
well formed and the bytes encode exactly the state obtained by replay. If so,
subsequent updates should be indistinguishable from uninterrupted execution,
including which occurrence supplied a tied extremum. An invalid packet in the
archive is a hard failure: it is not a rejected live attempt to silently skip.
An archived prefix may itself be contradictory and still be valid to restore.

## Construction

NJ version 1, octets 78,74,1; then n, accepted row count, and, coordinate
by coordinate, lower, upper, first lower row, first upper row. Each natural
is encoded as little-endian base-256 digits: write 1 then its payload byte for
each digit, then 0 at the end of the field; zero has no digits. No machine-word
limit on the encoded counters. The declared width is supplied independently.
The reader does not allocate a state from a claimed count in an untrusted
snapshot. It scans the originals, constructs the canonical encoding of the
verified state and compares bytes exactly, including the end marker. It
returns the recomputed state only on equality. This is equivalent to
restoring the encoded state, by injectivity; it is not a shortcut around replay.

| Question | Lean evidence (Recognition.JointSnapshot) |
|---|---|
| Can two states of the same width serialize identically? | unframe_frame, body_inj, save_inj |
| Does replay verify the originals, including earliest occurrences, without exporting every old result? | scan_cons_ok, scan_cons_bad, scan_spec (uses DR-0195 append_eq) |
| Exactly which inputs are accepted? | restore_iff; restore_saved_iff and forged_rejected for an arbitrary serialized candidate |
| What if the next attempted packet is malformed or the selected conflict changes? | resume_state, restore_resume: equality of the whole DR-0195 update after any finite suffix, valid or invalid |
| Do the resumed row and byte references actually refute feasibility? | resume_evidence: two distinct accepted rows, atom/channel/offsets and strict contradiction on the original accepted history, using DR-0195 live_clash |
| How much work is performed? | scan_cost, restore_work, cmp_bound, restore_exact_cost |

Proof outline: a strict merge is the reference extrema calculation with one
additional row (DR-0195); induction yields replay on every valid prefix.
One byte comparison per position, including termination, tests equality of
the two complete byte lists. Decoding an individual framed word followed by
any tail recovers both word and tail. Induction on fields plus the four-field
decomposition makes serialization injective. A successful restore therefore
equals the continuous state. Deterministic fold and update preserve that
equality, including evidence fields and the next accepted row number.

## Attempted counterexamples

* If two packets tie at 60, changing the lower witness from the first to the
  second is rejected even if both cited bytes are in bounds and both equal 60.
* Changing a redundant measurement can preserve **all** extrema and first
  witnesses. In one truth coordinate, [20,40], [60,80], [60,80] and
  [20,40], [60,80], [50,70] produce the same state (other coordinate
  always [0,100]). Consequently the snapshot cannot identify which history
  was measured. Its source of truth is the separately supplied ordered archive.
* Shape errors, reversed bounds, stale count, trailing byte, truncation,
  empty history, empty schema, and a 256-row counter are regression cases.
  New rejected attempts leave the count unchanged as in DR-0195.

## Cost

Let R be the number of good archived rows, d=2n the number of channels, B the
length of the expected canonical snapshot. Successful restore costs exactly

    R*(1+6d) + 2d*max(R-1,0) + 2B + 1.

Each row pays a length check and 4d units of validation, then 2d units of
merge on the first row or 4d thereafter. No old verdicts are constructed.
Generating the expected wire is charged B output-byte units; comparison
charges one unit for each pair of positions (including the final end test).
On snapshot mismatch, replace B+1 comparisons by the number of visited
positions up to and including the first difference (at most B+1). On an
invalid archive only the valid prefix is processed, then 1 for a wrong-length
packet or 1+4d for invalid values at the proper length. No snapshot bytes
are compared in that branch. R=0 incurs just the canonical-wire work.

The tariff measures specified source-byte reads, comparisons and emitted wire
bytes, not bit complexity, memory allocation, list traversals, integer
arithmetic, physical disk I/O or elapsed time. This implementation is a replay
baseline, not a sublinear verification result. The CLI materializes files in
memory; neither constant-memory file I/O nor crash-atomic writes/fsync are
proved. An interrupted/truncated snapshot cannot pass exact comparison with a
complete expected wire. A snapshot is not a signed archive manifest.

## Reproduce

From the root:

    python -B scripts/Test-LeanResearchGate.py
    python -B scripts/Verify-LeanResearch.py --jobs 6
    python -B scripts/Test-JointSnapshot.py

In Nullivance/, for pre-existing immutable packet files a.bin, b.bin, c.bin:

    lake env lean --run ReadJointSnapshot.lean save 1 new.nj a.bin b.bin
    lake env lean --run ReadJointSnapshot.lean resume 1 new.nj 2 a.bin b.bin c.bin

The save command creates a new file exclusively. The resume argument after the
snapshot is the number of archived paths, not a value taken on faith from the
snapshot. Exit 3 is failed verification; after successful restore the CLI uses
0 (feasible), 1 (conflict), or 2 (invalid new attempt/usage). File access errors
are not mathematical verdicts. The Python test invokes separate save, resume
and uninterrupted processes, independently encodes the expected fixture and
compares all three post-restart output lines including row IDs, offsets and costs.

Local verification, 22 November 2026: Lean 4.32.1; 9/9 gate controls;
217 library modules covered; lake build passed (3216 jobs), 57/57 top-level
checks including ResearchValidation and RecognitionValidation, 59/59 commands
passed; 280 gate inputs stayed unchanged. The new audit has 13 executable
guards and 10 dependency reports restricted to propext, Classical.choice
and Quot.sound. The file fixture restored 3 packets (d=2, B=25) in 98
logical units. The later-tie forgery was rejected at 89, trailing byte at 98,
invalid archived length at 31, and an outdated count at 63.

Receipt: output/lean-research/20261122T131011Z-34c94006/receipt.json,
SHA-256 2bc5fd509bf7789c39cadfd30d8ce328f89ac2b5332c27d5c56aab3244b5f013.
Supplementary snapshot-file-smoke.log in the same directory:
8586224130635be7891c5f814540b162d2cbead724651cdf07b31311e30d2d98.
Further obligation if the archive itself is untrusted: bind the ordered
original bytes to a separately trusted record; state comparison alone cannot
supply that premise.
