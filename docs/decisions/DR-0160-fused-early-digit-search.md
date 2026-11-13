# DR-0160 — Fused early-stopping digit production and recognition

13 November 2026. Parent: DR-0159, official commit `fb015bd`.
Lean-verified for the specified rational trace encoding at threshold 1/2.

## Question, algorithm and observations

DR-0159 generates every row before consuming the list. Can generation itself
stop at the first reported contact, while keeping the same first-hit offset
and accounting separately for producer and consumer work? `fusedDigits`
builds one row with the exact DR-0158 increment, doubled seed and coordinate
selector, then passes the row to the DR-0159 digit reader. The stop branch
tests the reader output, not the original mark bit. Only a failed test recurses.
There is no intermediate list of all rows. The successful row still pays for
its increment: its successor digits can be needed to encode that very row.
No row at a later clock is generated after success.

Induction on fuel proves equality with the eager composition of both the
first-hit result and the consumer's actual digit reads. This program-to-program
identity holds even for arbitrary supplied seeds, but it implies semantic
correctness only with the original encoder contract and a synchronized seed.
Starting at clock 0 with the canonical seed 1, the result equals the bounded
rational observation scanner. A finite miss is not proof of permanent absence.

## Exact scope of work

Write v for tested rows: v is the full budget on a miss, or k+1 on a first
hit at zero-based offset k. `fusedDigits_work` proves this count, and proves
that the number of new digit heads built equals DR-0157's *actual producer
count on precisely v rows*, starting with the same seed. The proof follows
the producer recurrence on each branch, not merely the equality of verdicts.

From clock zero the producer constructs at most 3v new digit heads and
the reader inspects at most 2v heads. The bounds are simultaneously sharp:
for a silent trace with budget 2^j-1, v equals the budget, and the two
counts are exactly 3v and 2v. These are different units; neither is elapsed
time or peak memory. The model excludes mark-provider work, initialization,
clock arithmetic, control and stack, the counter instrumentation itself,
and costs of immutable-list sharing in a particular runtime.

The kernel checks zero budget, a hit at the final tested index vs. a hit just
beyond fuel, immediate success with fuel 16 (1 row, 3 heads built, 1 read),
and a resumed carry at seed 7 (1 row, 5 heads built, 2 reads). The latter
rules out a universal three-new-heads *per step* or zero-clock bound for an
arbitrary resumed seed. The decoder still does not authenticate external
observations; the counterexample in DR-0159 remains applicable.

## Reproduction

Run in `Nullivance/` with Lean 4.32.1:

```text
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean DigitContactTestValidation.lean
lake env lean Nullivance/RecognitionFusedDigits.lean
lake build Nullivance.RecognitionFusedDigits
lake env lean FusedDigitsValidation.lean
```

All seven commands exited 0. Default/module builds: 2166/2121 jobs. All five
public theorem audits use only subsets of standard propext, Classical.choice,
Quot.sound. The new Lean files passed the proof-hole/custom-axiom/native
shortcut scan. Logs: `output/dr0160-fused-digits-2026-11-13/`. Verified SHA-256:

- `Nullivance/RecognitionFusedDigits.lean`: `e4534c64966ced18967f5680fb5d234a7b481eb14d28c22cdd8b7a01ca5579c4`.
- `FusedDigitsValidation.lean`: `24362b6205605f52d4194925c4484b99f859676f3705a9c2c98bb5448d87dc15`.

All 363 published inputs match the DR0149-r3 receipt in C and F; the 30
subsequent milestone files through DR-0159 match byte for byte. This isolated
change does not alter any prior semantics or publication. Remaining work
includes a checked input contract for untrusted rows and the cost of obtaining
marks from a concrete provider; neither follows from fusion.
