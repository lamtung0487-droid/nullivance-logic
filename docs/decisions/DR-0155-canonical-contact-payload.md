# DR-0155 — Binary size of the rational contact observations

2026-11-11 (local date). Parent: DR-0154, official Git commit `287b7c9`.
Status: Lean-verified for the payload model below. The published DR0149-r3
collection, previous modules and recognition semantics are unchanged.

## Question and scope

DR-0154 counted transitions but excluded rational arithmetic. As a first
step toward bit costs, how many magnitude digits are actually present in the
five normalized rational fields of a DR-0153/0154 observation? Could a fixed
constant times the number of samples always bound this payload? Check even
a stream that always says false, the clock zero, a zero-length prefix, and a
marked coordinate that reduces to an integer. Treat a prefix as explicitly
materialized, with no shared fields, compression or implicit clock convention.
No assumption about a physical sensor is made.

## Mathematical result

Let s(x) be the number of binary magnitude digits of a natural number (s(0)=0).
For q in Lean's rational type count s(abs(q.num)) + s(q.den) **after reduction**.
For an observation P add this count for the allowance and four coordinates.
For instance, each zero coordinate is 0/1 and contributes one digit. This
definition describes fields, not a uniquely decodable serialization: sign,
field lengths, alignment, tags and runtime storage are not counted.

At clock n put D=2(n+1). The allowance is exactly 1/D in lowest terms.
The first coordinate is (n+2)/D if marked, (n+1)/D otherwise; the other three
are zero. These are identities for the original `bitContact`, not a cheaper
replacement. The first coordinate can reduce: at n=0 the marked value is 1/1,
not 2/2. Bounding the numerator and denominator *after* reduction gives

    s(D) ≤ P(n) ≤ 3s(D)+4.

Indeed the allowance contributes 1+s(D); the first coordinate contributes at
most 2s(D) since both raw magnitudes are at most D and reduction cannot increase
either. The three zero coordinates add 3. The allowance denominator alone
proves the lower bound regardless of the mark. In particular for every bit
sequence and K, P(2^K)>K. The constancy of a Boolean verdict does not imply
constant explicit rational payload.

For t consecutive samples beginning at clock c let T(c,t) be the sum of P over
those tested positions (not the next untested position). Lean proves

    T(c,t) ≤ t [3s(2(c+t))+4],
    T(0,2m) ≥ m s(2(m+1)).

The upper bound uses the largest permitted index. The lower bound uses only
the last m samples and the monotonicity of binary length. They give matching
order t log t at clock zero along even growing lengths. More explicitly, for
every fixed bit sequence and every natural C, there is a length t such that
T(0,t)>Ct: take m=2^(2C) and t=2m. This applies in particular to all-false
runs, for which the bounded scanner tests the whole budget. For a scanner
that hits early, t denotes samples actually tested, not fuel still available.

## Boundary and regressions

There is no contradiction with DR-0154's linear transition count. Counting a
transition and counting the digits of its output are different measurements.
An implicit clock, a compressed format, an implementation that never emits
the observations, or a consumer interested only in the Boolean mark need not
pay to store that explicit prefix. No lower bound on wall time, peak live
memory, GCD operations, or general recognition follows. Arithmetic execution
cost for generating, reducing and comparing rationals remains open.

The kernel checks payloads 9 (first false), 8 (first true) and 11 (true at
clock 2), as well as zero payload for zero samples at starting clock 9.
The inequalities and counterexample to a uniform linear bound are proved
for arbitrary sequences and natural indices, not inferred from tests.

## Reproduction

Pinned Lean 4.32.1; run from `Nullivance/`:

```text
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean StreamingEncodingValidation.lean
lake env lean ReplayEncodingCostValidation.lean
lake env lean Nullivance/RecognitionContactPayload.lean
lake build Nullivance.RecognitionContactPayload
lake env lean ContactPayloadValidation.lean
```

All eight commands exited 0; the default and dedicated builds completed 2166
and 2116 jobs respectively. The eight public theorem audits list only standard
`propext`, `Classical.choice`, `Quot.sound`. The new-source scan found no
proof placeholders, custom axioms or native decision bridge. Logs are under
`output/dr0155-payload-2026-11-11/`; `direct-final.log` records the successful
final direct check (no diagnostics). The earlier `direct.log` is retained as
a failed proof-script edit, not as verification evidence.

SHA-256 of the verified Lean inputs:

- `Nullivance/RecognitionContactPayload.lean`: `05b9778494d4fcf542032beed333e65edce12d5a8500a53ae10066edcc0bb07f`.
- `ContactPayloadValidation.lean`: `a66d0151d72ddf5c0336c67050010dd823991b308825c9bca943ca33958f1286`.

All 363 published inputs match the DR0149-r3 receipt in C and F; the 15 files
from DR-0150 through DR-0154 are also byte-identical across the two checkouts.
