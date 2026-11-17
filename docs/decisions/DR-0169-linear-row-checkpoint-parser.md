# DR-0169 — Linear charged parsing without redundant re-encoding

17 November 2026. Parent DR-0168 (9946bc9).
Scoped local Lean verification; separate additive module, unchanged core.

## Claim card and scope

DR-0168 left parsing, representation checking, replay and state-comparison
costs open. This increment closes the parsing/representation stage only.
Input is an arbitrary finite list of Boolean tokens, not assumed well formed.
The question is whether the row-state parser already enforces the canonical
representation, and whether a counted implementation has an input-linear
charge even on rejected input. If so, the re-encode-and-compare guard may be
omitted in a new entry point, without changing what the decoder accepts.

Candidate failures: missing flag or list terminator; extra trailing data;
a very large input; an empty/noncanonical clock seed; or a forged valid flag.
The last two must remain distinct from syntax errors. A canonical encoding
of a historically impossible state is still supposed to parse successfully.
Historical consistency remains the responsibility of the replay validator.

This is an implementation theorem for the finite digit-row representation
used by the recognition pipeline, not a new alpha/Theta recognizability result.
It neither strengthens the observation interface of DR-0027 nor removes its
indistinguishability limits. Older SearchCursor byte-codec results concern
different state types and are not replaced.

## Counted reader and invariant

New module: Nullivance/Nullivance/RecognitionRowCheckpointCost.lean.
Namespace: Nullivance.Recognition.RowCheckpointCost.

read returns the parsed list/remainder option and an accumulated natural
charge. It follows the existing readList recursion: false terminates a list;
true introduces a following Boolean data token. The charge is one for each
consumed token and one for a failed read at EOF. Thus [] fails at charge 1,
[true] fails at 2, false::tail succeeds at 1, and true::b::tail adds 2 to
the recursive charge. The recursive return constructs the parsed list.

read_erases proves the returned option equals the original readList result.
read_bound proves its charge is at most input.length + 1 for all inputs.
Both proofs use induction over the actual reader recursion, including failure
branches; the bound is not inferred from output equivalence.

The stronger read_success invariant says that if read(wire) returns (bs,rest):

    wire = packList(bs) ++ rest,
    read(wire).charge + rest.length = wire.length.

Proof: the terminator case reconstructs the empty encoding and consumes one
token. In the true/data case, the induction hypothesis reconstructs the tail;
prefixing the two tokens reconstructs packList and increases both lengths by
two. An unsuccessful recursive parse cannot produce successful output.

## Counted parser, canonicality and elimination of the guard

parseCounted reads two flags, then calls the counted reader twice, passing
the first remainder to the second reader. It charges one final remainder-
emptiness test after both lists succeed. It rejects extra data without
traversing that extra suffix. Missing flags cost the number consumed plus
one failed EOF read. No re-encoding or representation-equality pass runs.

parse_erases proves its option equals DR-0168.parse, by the reader-erasure
lemma and explicit case analysis on both parser outcomes. parse_success uses
both successful-reader reconstruction equations and the empty final remainder
to establish wire = encode(state). This is stronger than roundtrip alone:
every successful parse, not merely every generated encoding, is canonical.

decode_erases then proves, on every input including rejected ones:

    parseCounted(wire).result = DR-0168.decode(wire).

For failure, both return none. For success, parse_success supplies exactly
the condition checked by the old re-encoding guard, and DR-0168.decode_iff
gives the same decoded state. accepted_iff restates the exact image contract.
The old decoder and all its callers remain unchanged; this module introduces
an alternative implementation with a proof of equality.

restoreFast uses the new parser result followed by the original whole-state
replay check. restoreFast_eq proves equality with DR-0168.restore for every
clock, reference, finite history and wire. It does not charge that full
entry point and does not eliminate the replay/history check. Existing
restoration and continuation contracts therefore still apply via equality.

## Exact and upper charges

parse_bound proves, for any wire of length L:

    parseCounted(wire).charge <= L + 1.

If the first list fails, the reader bound plus two consumed flags suffices.
If it succeeds and the second fails, read_success accounts for the already
consumed prefix, leaving only the second remainder's length in the bound.
If both succeed, the two exact consumption identities telescope; the final
emptiness test adds one. These arguments also cover malformed/oversized input.

parse_success additionally proves equality with L+1 whenever the parser
succeeds. Combining this with DR-0168.encoded_length gives encoded_cost:

    parseCounted(encode(s)) =
      (some(s), 2 * (length(s.seed) + length(s.ref)) + 5).

unbounded refutes any input-independent constant charge cap: for every
budget B, a state whose seed is B false bits gives a wire costing 2B+5 > B.
This is a syntactically accepted state family; it need not be reachable from
a valid clock. A hostile caller can submit such inputs to the parser.
An input-linear bound is not a fixed resource limit. The new parser has no
fuel limit, byte-size gate or stack-safety guarantee.

## Cost interpretation and remaining work

The counted units are consumed Boolean tokens, failed EOF reads, and the final
tail-emptiness test. This is an instrumented source-level model. Successful
list-tag tests, Option dispatch, recursive returns, result cons construction,
arithmetic on counters, allocation/GC, stack depth and I/O are not separately
charged. This is not a proof of elapsed time or full bit/memory complexity.
In particular it is not a cost theorem about the old guarded decoder: it is
a bound on the new implementation whose output is proved equal to the old one.

Replay and state-equality costs remain open. DR-0167's row-cost model cannot
be silently relabeled as the total restoreFast cost. The next obligation is
to instrument that whole restoration entry point, relate the instrumented
output to restoreFast, and compose the parser charge with the explicitly
counted replay and all-field comparison, including decode failures and
well-formed-but-forged states. Initialization costs must be specified rather
than hidden in a constant when the initial clock is unbounded.

No cryptographic/source authentication, disk format/version migration,
constant-space bound, infinite-stream recognition or general cognition is
claimed. The independent-history and EOF assumptions of DR-0168 remain.

## Regression evidence

RowCheckpointCostValidation.lean has seven kernel-checked examples:

- Empty, one-flag, two-flag and incomplete-list inputs fail at charges 1/2/3/4.
- The initial clock-zero empty-reference state parses at charge 7.
- Adding 32 trailing true tokens to that wire rejects at the same charge 7.
- A missing second-list terminator rejects at charge 6.
- An empty seed parses canonically at charge 5 but fails history validation.
- The DR-0168 forged-validity state parses at 7 but still fails replay.
- A genuine processed row state is accepted by restoreFast.

These examples complement the universal proofs. They do not substitute for
the all-input bound or the equivalence theorem.

## Reproduction

From Nullivance/ with the pinned leanprover/lean4:v4.32.1:

    lake build
    lake env lean ResearchValidation.lean
    lake env lean RecognitionValidation.lean
    lake env lean RowCheckpointValidation.lean
    lake build Nullivance.RecognitionRowCheckpointCost
    lake env lean RowCheckpointCostValidation.lean

All six commands exited 0. Default build: 2166 jobs; explicit extension build:
2129 jobs. The final new-module build has no warnings. Eleven public axiom
audits show only subsets of propext, Classical.choice and Quot.sound (the
read_erases proof uses no axioms). Seven regressions use kernel decisions.
The new-source scan finds no sorry/admit, custom axiom, native_decide or
ofReduceBool. Initial tactic-script failures were corrected before the final
new-module and audit runs. These checks are not a publication release gate.

Logs: output/dr0169-checkpoint-parser-2026-11-17/{build,ResearchValidation,
RecognitionValidation,RowCheckpointValidation,module,audit}.log.

SHA-256 of the new module and audit, respectively:

    afcc3f30de51e160981807af08ffbb2328d5e6af32593d99938e857a198382e5
    5043af6cb004e80f8dcbf85e04061d1b417c10f80fb0a942810f6a11fcd5f919

Before adding the new files, 205 tracked Lean/configuration files matched
byte-for-byte between the C execution worktree and the official F repository.
Verification ran in C; no fresh toolchain rebuild on F is asserted. Only
the new module, its audit and this record form this milestone. Preserve
unrelated working changes. No push, publication or submission is performed.
