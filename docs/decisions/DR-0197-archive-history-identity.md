# DR-0197 — What an intersection snapshot forgets; checking exact ordered histories

Parent: DR-0196 and the post-0196 review (`29bcd80`). No change to the logic,
snapshot format, native-dependency exceptions, or original measurement semantics.

## Claim and counterexamples

The hidden object is the ordered list of packet arrays, not the intersection.
Observe the DR-0196 bytes `save (Current 1 h)` at known width one, restricting
the domain to individually accepted packets. The two three-row archives in
DR-0196's regression test differ in the last row, yet have the same state and
snapshot. DR-0197 promotes this fixture to a theorem. Applying the DR-0027
indistinguishability lemma to “is this the left history?” rules out even a
Prop-valued recognizer; in particular no function of the snapshot alone
recovers every original history. This does not contradict injectivity of
`save` **on states** or the restart theorem with independently supplied packets.

This loss is not due to inconsistent measurements. A second pair shares the
first packet `[40,0,60,100]`; the second packet starts with either 30 or 35
and otherwise contains `[0,80,100]`. Both histories admit a common real
valuation and yield the same wire. Width, row count, tight bounds and their
source indices therefore cannot resolve the distinction.

## Checker and contract

Call `compareRows reference candidate` on two already framed, finite, ordered
lists of byte arrays. Compare complete rows in order, and within a row compare
bytes in increasing offset. Return equality or the earliest difference, never
skip an insertion to find a better alignment. A byte report contains the
zero-based row, offset and both actual cells (`none` means end-of-row, not
byte zero). Missing/extra **whole** rows carry the first absent row index;
there is no meaningful byte offset in an absent row, which may itself have
been empty. Row boundaries, duplicates, order and malformed packets are
significant. Byte identity does not assert packet validity.

Lean namespace `Nullivance.Recognition.ArchiveHistory`:

| Declaration | Independently stated property |
|---|---|
| `collision`, `feasible_collision`, `history_identity_not_recognizable`, `no_decoder` | Distinct accepted histories with the same observation, including a jointly feasible pair; impossibility of general recovery. |
| `probe_spec`, `byte_spec` | At a byte difference every preceding byte in the visited interval agrees; both reported cells are original lookups and are unequal. A successful row comparison implies array equality. |
| `history_spec` | For any unequal result the two **original lists** split into the same complete prefix followed by the reported first-row event; its index is the prefix length. The same theorem gives the exact cost on every path. |
| `accepted_iff` | For any two histories, including empty or unvalidated input, the checker accepts if and only if the ordered arrays are equal. |

For exact cost, charge one paired row/end inspection, and one paired
byte/end inspection (or the final exhausted-fuel check) at each visited byte
position. Let `P = sum(length(row)+2)` over the complete matching rows
*before* the event. Then:

| Outcome | Charged work |
|---|---:|
| All rows equal | P + 1, with P taken over every row |
| Missing/extra whole row | P + 1 |
| First unequal byte/end at offset j in a paired row | P + j + 2 |

For the original DR-0196 collision, two matching four-byte rows contribute
12 units; row 2 offset 0 reports expected 60, actual 50, total 14.
These are logical comparisons/control units, not elapsed time, individual
CPU loads, constant-stack bounds or bit complexity. The checker uses indexed
array cells and does not first convert rows to lists or flatten the archive.
The thin CLI *does* materialize all named files before calling the checker:
in a successful read phase that is one file read per supplied path and the
sum of all file payload lengths, **in addition** to the comparison tariff.
File access errors do not certify a mismatch. Independent custody, immutable
input and the correct reference are external premises. Comparing two equally
altered copies cannot authenticate their origin.

## Reproduce

From the root:

    python -B scripts/Test-LeanResearchGate.py
    python -B scripts/Verify-LeanResearch.py --jobs 5
    python -B scripts/Test-ArchiveHistory.py

From `Nullivance/`, for example with two reference files and two candidate files:

    lake env lean --run ReadArchiveHistory.lean 2 ref0.bin ref1.bin got0.bin got1.bin

The count is the number of reference paths, not a value imported from a
snapshot. Exit 0 denotes equality; 1 with a structured verdict denotes a
difference; 2 denotes invalid usage. Inspect diagnostics for OS/runtime
errors. The Python control uses a separate oracle and independently created
real files. The next proposed mathematical question is realization of fixed-
threshold bit patterns under explicit cross-channel constraints, not another
snapshot codec or cryptographic authentication claim.

Verified 7 December 2026 (Asia/Saigon), Lean 4.32.1: 218 modules reachable,
60/60 top-level checks and 62/62 commands passed, including the 3217-job
default build, ResearchValidation and RecognitionValidation. All 285 gate
inputs were unchanged. LibraryTrustValidation inspected 9681 declarations;
the published baseline of 93 native-dependency pairs was unchanged. The new
audit has 11 kernel-checked examples and 7 dependency reports, all restricted
to subsets of propext, Classical.choice and Quot.sound. Gate controls: 11/11;
independent on-disk comparison fixtures: 10/10, including a difference in row
boundaries with identical concatenated payload.

Receipt: `output/lean-research/20261206T182218Z-717ed51d/receipt.json`,
SHA-256 `e72ea0f8ff3baf6d8e54d217afaa184e5cfcef42c5e65119f1ca03d23157981f`. Beside it,
`archive-files.log` SHA-256 `fe009022729ac7fb94bf7cc5f21af1744e3df0efa6f76db7e29ac96e974ffefe`;
`gate-controls.log` SHA-256 `d206ba5c08002d94855d519e47c4125b900059c38c38e0e77680a909525b2273`.
The independent oracle script SHA-256 is
`6cb789043a7a99bd3ba27eba20a0e975f7654f6a90dcd34871cc6a2fe293537a`.
