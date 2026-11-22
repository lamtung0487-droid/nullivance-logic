# DR-0190 — Two threshold patterns characterize exact box certification

22 November 2026 (Asia/Saigon). Parent: DR-0189 / 18ab49e.
This is about the propositional language of the project, not a change to it.

## First repair: research audit policy

Verify-LeanResearch now rejects explicit axiom declarations after removing comments
and strings (and allowing the Lean axiom-print command). For every reported dependency
list, including multiline output, it checks names individually. Only propext,
Classical.choice, Quot.sound and the two *exact* previously reviewed generated names
of DR-0188 are accepted. The receipt records the dependency names per log. A mixed
list containing a reviewed native name and any other unapproved name is rejected.
Nine policy/control tests pass. This is source lint plus validation of the reports
actually emitted; it is not a kernel-wide audit of all declarations, generated code
or a hostile compiler. No core semantics, proof or axiom was changed.

## Reproducible negative control for the whole-corner conjecture

TwoStateValidation.lean checks exact_pair for all formulas, signs and real thresholds:
all atoms of each state are interpreted alike, at (0,1) or (1/4,3/4). Neither
(0,3/4) nor (1/4,1) is one of these two states. On these constant valuations and
their corners, truth never exceeds falsity. For each formula each output consequently
selects the same one of the two input channels; induction checks negation, both
lattice connectives and consensus. Extremal channel *values* are witnessed even
though neither whole corner is. This counterexample concerns static states; it
is not a claim about time evolution.

## The structural result

For a finite list A of observed atoms, a fixed real threshold τ, a nonempty set
C of valuations enclosed by box b, mark each truth and falsity coordinate by
whether it is **at least** τ. Equality belongs to the high side. Then:

    Every signed formula using only A is certified by C iff by b
      (pointwise equivalence for every formula and sign)
    ⇔ C realizes both endpoint bit patterns on A.

The two witnesses need not coincide. C need not be finite, closed, independent,
or a box; b need not be minimal. The quantifiers matter: different thresholds
can have different witnesses. No claim quantifies over infinite formulas or
adds truth constants, quantifiers, or arithmetic connectives to the syntax.

Lean: Nullivance.Recognition.ThresholdPatterns.exact_iff_patterns.
For sufficiency, induction transfers channel threshold tests through swaps,
min and max; compare the resulting signed test with the existing box endpoint
theorem. For necessity, represent a truth coordinate by its atom and a falsity
coordinate by the negated atom. Take the disjunction of the literals low at the
lower corner. If no row simultaneously keeps all those literals low, T+ of
that disjunction is forced by C but fails at the corner. Dually, conjoin the
literals high at the upper corner and use T- when no row keeps all of them high.
Containment fixes the remaining bits automatically. For an empty list of
required literals, feasibility supplies a witness without introducing a truth
constant. This last case explains why nonempty C is an explicit hypothesis.

## Executable decision and cost

RecognitionPatternChecker.run takes a rational threshold, a finite atom list A,
two rational corner rows and a list of rational rows. A row is a coordinate
accessor; only columns in A are read. The theorem assumes these endpoints denote
a valid enclosing box and every row fits it. The routine does not compute the hull
or validate arbitrary imported box metadata. Any known enclosing box, including
the coordinatewise hull when supplied, is covered. Real semantics enters only
the proofs: the executable uses rational comparisons.

The routine returns infeasible for an empty table, two zero-based occurrence
indices if both patterns are present, or an explicit signed separating formula.
It prefers the lower failure when both patterns are absent. Theorem run_exact_iff
equates acceptance with semantic exactness on nonempty tables; run_valid certifies
the *returned* indices or separator, including formula support, universal truth
of the signed assertion on the rows, and failure of box certification. scan_spec
relates the indices to first matches in the original list (duplicates allowed).

Cost model: one unit = one scalar read and comparison against τ via sideBit.
Let n be the length of A (counting repetitions), R the number of rows, kL the
number of lower-corner low coordinates, and kU the number of upper-corner high
coordinates, both among the 2n literal occurrences. The initial two filters
visit 4n coordinates in total. Two full passes inspect just their selected
coordinates on every row. The returned counter satisfies exactly

    4n + R (kL + kU) ≤ 4n (R + 1).

Lean: prepare_spec, probe_spec, scan_spec, run_cost and run_cost_bound. This is
a count for the specified full-scan reference implementation, not an optimality
claim. List traversal/allocation, building the separating syntax tree, obtaining
the enclosing box, accessor internals, rational operand bit lengths and wall
time are not charged. In particular n=0 yields zero comparisons, not zero time.

## Reproduction

From the repository root:

    python -B scripts/Test-LeanResearchGate.py
    python -B scripts/Verify-LeanResearch.py --jobs 6

The default root imports both new mathematical modules. TwoStateValidation and
ThresholdPatternValidation are independent auto-discovered audits. In addition to
axiom reports, the latter checks a threshold equality with different witnesses,
zero atoms, zero rows, lower and upper separator generation, and repeated-column
costs using kernel-checked decide/norm_num proofs. The initial full run
20261122T085448Z-06c5cb67 failed at the new audit: plain decide did not
reduce several rational divisions/comparisons. The universal theorems were
unchanged; explicit rational normalization fixes the examples without a
native-decision exception. The historical publication snapshot is unchanged.
No change is made to unrelated DAG tasks. This is not a priority claim.

Final receipt: output/lean-research/20261122T085827Z-cabc8575/receipt.json.
Lean 4.32.1: 202/202 library modules reachable, 46/46 audit files passed,
48 successful commands including version and default lake build (3201 jobs).
The receipt binds 254 inputs and all raw command logs. The two new audit logs
report only subsets of propext, Classical.choice, Quot.sound.

Next boundary: construct or verify the enclosure from an untrusted input table,
and separately count that preprocessing, before claiming an end-to-end import cost.
