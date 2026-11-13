# DR-0161 — Exact validation of imported contact digit rows

14 November 2026. Parent: DR-0160 (`25a77bd`). This is a local research
extension covering the untrusted-row contract, not a change to the encoder.

## Question and acceptance criterion

The low-digit reader of DR-0159 is correct for canonical rows, but an arbitrary
rational observation may give it a false positive. Given an independently
specified absolute clock i and a finite row of three untrusted binary lists,
can we decide exactly whether that row belongs to this encoding at i, and
recover the unique compatible mark? The checked interface contains only the
allowance denominator and the magnitude of the numerator and denominator of
the first coordinate. It is not a checker for fields omitted from that
interface, or a parser for arbitrary files.

`checkContactRow` first uses the low-digit reader to nominate a Boolean b.
From i and b it regenerates the complete canonical triple (including the
allowance field) using DR-0158, then tests structural equality of all three
lists. A mismatch returns none, distinct from some false (a valid unmarked
row). Equality is of the supplied digits, not just rational value up to
rescaling. The proof uses that the expected row is the actual encoder output
and the low-digit reader is its left inverse. Thus for each candidate b:

    check(i, row) = some b  iff  row = expected(i, b).

In particular, valid rows are never rejected, passing rows are canonical,
and two different marks cannot both be returned for one row at the given
clock. The program requires no hidden-state oracle or witness search.

## Ordered blocks and relation to an original source

`checkContactBlock` traverses a finite block at consecutive clocks. It fails
on the first invalid row; successful decoding requires every row to pass,
even after the first contact. Induction on the input proves that it returns
exactly a given mark list iff the input is precisely that list's encoding
from the stated clock. The empty block is accepted as an empty list, not as
evidence about any untested sample.

For a specified source bits and interval [c,c+t), `checkContactBlock_source`
proves that matching the returned marks against the source marks is equivalent
to exact equality with every original digit row, in order and including length.
At clock zero, under that comparison, the bounded digit scan returns the same
first-hit offset or finite miss as the rational reference scanner.

Passing the format check *alone* cannot authenticate a source: at every clock
a canonical true row passes while differing from the corresponding row of an
all-false source (`validRow_not_provenance`). A trusted starting clock and an
independent reference sequence are required for the source-comparison claim.
No identity, authorship, physical sensor validity or general cognition follows.

## Adversarial cases and cost boundary

At clock 1 the triple encoding allowance denominator 4 and coordinate 1/3
would trigger the old low-bit reader, but the new checker rejects it. If
preceded by a valid positive row at clock 0, the old first-hit scan returns
offset zero while full-block validation still rejects. Moving a valid clock-0
row to clock 1 is also rejected. Kernel checks cover those cases, a valid
mixed block, and the empty block. The general results are separate proofs.
The checker is executable on finite lists and natural clocks. Unlike the
old promise decoder it compares full lists; the two-digit bound does not
transfer. Operation bounds for validation and costs of original-source
acquisition remain open.

## Reproduction

From `Nullivance/`, pinned Lean 4.32.1:

```text
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean DigitContactTestValidation.lean
lake env lean FusedDigitsValidation.lean
lake env lean Nullivance/RecognitionDigitRowContract.lean
lake build Nullivance.RecognitionDigitRowContract
lake env lean DigitRowContractValidation.lean
```

All eight commands exited 0. Default/module builds reported 2166/2121 jobs.
All ten public theorem audits contain only subsets of propext, Classical.choice
and Quot.sound. The new-source scan found no proof placeholders, custom axioms
or native decision shortcuts. Logs: `output/dr0161-row-contract-2026-11-14/`.
Verified source SHA-256:

- `Nullivance/RecognitionDigitRowContract.lean`: `ee4bc34b896442ebd8a673e9db9a80e7c92c0731b0111e5e213855dbc723c317`.
- `DigitRowContractValidation.lean`: `6467e6bd524362f46945c0c391908f9c6409fb7992f23e45c05a8dbd1d7d0cd1`.

The 363 published inputs match the DR0149-r3 receipt in both checkouts.
The 33 research files from DR-0150 through DR-0160 are byte-identical
between checkouts. No previous module or publication was revised.
