# DR-0174 — Bounded ASCII-byte decoding for checkpoint restoration

18 November 2026. Parent: DR-0173, commit 7e99804.
Scoped Lean-checked increment, not a publication release or core change.

## Claim card and scope choice

Question: when a finite byte payload is supplied to the checkpoint validator,
can an encoding ambiguity silently change the recovered Boolean wire? What
does validation cost under a byte cap?

DR-0173 leaves a concrete byte adapter open. This increment proves its finite
codec prerequisite, NOT a live file adapter: one ASCII byte 48 (`0`) encodes
false, one byte 49 (`1`) encodes true. Every other byte is invalid. This is an
optional transport format; it does not replace any core semantic definition,
existing checkpoint encoding, or already published artifact format.

Model: an already materialized `List UInt8`, independently supplied reference
and row history, and natural-number bounds B, N, D. Input is externally declared
complete. The decoder neither infers physical EOF nor receives source statuses.
Its results concern the supplied finite list, not authenticity of its origin.

Desired statement: `decode(bytes).result = some(bits)` iff `bytes = encode(bits)`.
Then compose bounded byte admission and decoding with the unchanged historical
state checker, retaining resource refusal, malformed byte input, and checked
snapshot failure as distinct outcomes. No new observability hypothesis is added.

Counterexample candidates: byte zero versus ASCII zero; newline, 255 and 50;
invalid byte between valid bytes; an empty payload; zero cap; a correct snapshot
with a trailing newline; a correct payload longer than the cap. The decoder
must not silently strip, replace, or treat invalid bytes as end markers.

## Definitions and proofs

Module: `Nullivance/Nullivance/RecognitionByteWire.lean`.
Namespace: `Nullivance.Recognition.ByteWire`.

- `byte` maps a Boolean to its ASCII byte; `encode` maps it over a list.
- `digit` first compares against 48, then (only if needed) against 49.
  Its result is `Option Bool`, paired with the selected equality-test count.
- `decode` recursively parses a list, fails on the first invalid byte, and
  constructs a Boolean cons only when the suffix has successfully decoded.
  It returns no partially successful wire on failure.

`digit_spec` proves the single-byte equivalence; `digit_bound` bounds comparisons
by two. `decode_spec` proves the whole-list equivalence by induction on the input.
For an invalid head, the single-byte equivalence rules out all encodings of that
head. For a failed tail, the induction hypothesis rules out every encoding of
that tail. For successful head and tail, list-constructor injectivity and the
two component equivalences prove both implications. `roundtrip` follows by
reflexivity on the right of `decode_spec`. `encode_length` proves no length
expansion in this ONE-BYTE-PER-BIT format (not packed bits).

`restore` first uses DR-0171's `fits B bytes`. This inspects at most B+1 list
shapes without computing the full input length. Oversized inputs return
`limited` before decoding ANY byte, including a malformed first byte. If the
gate passes, decoding failure returns `malformed`; successful decoding calls
`InputLimits.restore` unchanged and wraps its outcome.

`malformed_iff` proves exactly:

    result = malformed
      iff bytes.length <= B and there is no wire with bytes = encode(wire).

An over-cap payload is therefore not asserted malformed, valid, or invalid: it
is untested under this policy. A well-formed byte payload can still yield a
history resource refusal, a checked parser/replay failure (`checked none`), or
`checked (some s)`. As before, acceptance of the historical state does not mean
the observations describe a feasible/valid row state; `s` retains that status.

`restore_encoded` gives exact equality of the entire output/cost pair for an
encoded wire of length <= B: the old output is wrapped without change and the
byte gate, decoding, and two dispatch charges are added explicitly. Output
equivalence alone is NOT used to infer cost equivalence.

`resume` proves every accepted state continues on any finite row suffix exactly
like uninterrupted processing of history++suffix from the clock-zero initial
state. It applies DR-0171's continuation theorem after eliminating byte-gate
and decoding failure branches. It is not resumable byte I/O.

## Declared cost model

For decoding, charge:

1. one list-shape inspection per recursive call (including empty);
2. the one or two equality tests performed by `digit`;
3. one digit-result dispatch;
4. one tail-result dispatch when recursion occurs;
5. one Boolean output cons on success only.

The empty list costs one. An invalid head costs four (shape + two comparisons +
digit-result dispatch). A successful false/true head adds five/six to the tail
cost. A valid head preceding a failed tail adds four/five, without an output
cons. `decode_bound` proves `decode(bytes).cost <= 6*length(bytes)+1` by induction.

The bounded entrypoint charges byte-gate cost, one gate branch, decoding cost,
one decode-result dispatch, and the existing restore cost if reached. The
`wrap` relabeling and function-call/return bookkeeping are not separately charged.
Combining the byte gate <= B+1, admitted decoder <= 6B+1, and DR-0171 restore
<= 3B+N(6D+14)+11 gives `restore_bound`, on EVERY input size and outcome:

    cost <= 10B + N(6D+14) + 15.

This is a declared primitive-operation counter, not machine instructions, time,
space, or full bit complexity. It excludes input materialization, byte-to-list
conversion, I/O, natural-number arithmetic, stack/record/Option allocation, GC,
and the exclusions already documented for the downstream restore model. The
upfront shape scan deliberately makes two passes on admitted byte inputs.
The ungated `decode` function has a length-dependent bound; callers needing a
cap must use `restore` or separately prove an input-size bound.

## Kernel tests and verification

`ByteWireValidation.lean` has eight `decide +kernel` statements, including an
exhaustive enumeration of all 256 byte values; empty/mixed valid decoding;
invalid-middle, zero, newline and 255 rejection; limit-before-malformed policy;
checked-invalid empty input; successful checkpoint restoration; trailing newline
rejection and undersized-cap refusal; exact charge 73 for the six-byte initial
empty-reference checkpoint. These finite tests supplement the universal proofs.

From `C:/Users/lamtu/.codex/worktrees/d8b4/NPL SIMUNL/Nullivance`, using the existing
`leanprover/lean4:v4.32.1` pin, all six commands exited 0:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean SourceStatusValidation.lean
    lake build Nullivance.RecognitionByteWire
    lake env lean ByteWireValidation.lean

Default/explicit build counts: 2166/2132. Ten public theorem axiom audits contain
only subsets of `propext`, `Classical.choice`, `Quot.sound`. New source has no
proof holes, custom axiom, `native_decide`, or `ofReduceBool`. Initial proof-script
failures rewriting negated equalities were repaired; they were not mathematical
counterexamples. The final module and audit runs have no warnings or errors.

Logs: `output/dr0174-byte-wire-2026-11-18/{build,ResearchValidation,
RecognitionValidation,SourceStatusValidation,module,audit}.log`.

SHA-256:

- module: `49e6335fd2e5c00774404fd7b65092dc4042015cfb1a165d590428d626c7f386`
- audit: `57296e650ce4ed69d25d02398c6552686be410a66b8a5b028efe344cdb9f0f34`

The 215 previously tracked Lean/config files match byte-for-byte between C and
F. Verification ran in C; no independent fresh build in F is asserted. The
milestone consists only of this module, its audit and this report; six logs
are retained locally. It does not regenerate or revise publication claims.

## Remaining obligation and recognition boundary

The next step is a bounded BYTE-event receiver, preserving explicit EOF,
pending, source-error and malformed-byte distinctions before this restoration
pipeline. It needs a proven relation to DR-0173's bit-event receiver and a
separate accounting of source reads. Do not treat finite-list exhaustion here
as evidence that a physical reader reached EOF, or collapse a read failure to
an empty suffix. Real file/socket adapters and evolving-source retries remain
unproved. Packed bytes, Unicode normalization, whitespace tolerance, metadata
framing and authentication are outside this format.

The research-method distinction is concrete: byte validity, source completeness,
historical-state agreement and semantic recognition are separate checks. This
codec proves only the first and its finite downstream composition. No general
cognition, new alpha/Theta separation, or unrestricted infinite completeness
claim follows. No push, publication, external service, or plugin call is included.
