import Nullivance.RecognitionRowCheckpointCost

namespace Nullivance.Recognition.RowRestoreCost
open ChunkedReference (State)
open RowCheckpointCost (parseCounted)

/-- One list-shape pair inspection; another unit for a Boolean-head comparison.
Stop on the first mismatch. No length scan or unit-cost list equality. -/
def listEq : List Bool → List Bool → Bool × ℕ
  | [],[] => (true,1)
  | [],_::_ => (false,1)
  | _::_,[] => (false,1)
  | a::as,b::bs =>
    if a = b then
      let r := listEq as bs
      (r.1,2+r.2)
    else (false,2)

theorem listEq_correct (xs ys : List Bool) : (listEq xs ys).1 = decide (xs=ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      by_cases h : a=b
      · simp [listEq,h,ih]
      · simp [listEq,h]

theorem listEq_bound (xs ys : List Bool) : (listEq xs ys).2 ≤ 2*xs.length+1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listEq]
  | cons a as ih =>
    cases ys with
    | nil => simp [listEq]
    | cons b bs =>
      have ht := ih bs
      by_cases h : a=b <;> simp [listEq,h] <;> omega

theorem listEq_self (xs : List Bool) : listEq xs xs = (true,2*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [listEq,ih]; omega

/-- Both list comparisons are charged even if a flag differs: an eager
four-field comparator, plus two flag comparisons and three AND gates. -/
def compare (s t : State) : Bool × ℕ :=
  let a := listEq s.seed t.seed
  let b := listEq s.ref t.ref
  (a.1 && b.1 && decide (s.equal=t.equal) && decide (s.valid=t.valid),a.2+b.2+5)

theorem compare_correct (s t : State) : (compare s t).1 = true ↔ s=t := by
  cases s
  cases t
  simp [compare,listEq_correct,Bool.and_eq_true,and_assoc]

theorem compare_bound (s t : State) :
    (compare s t).2 ≤ 2*(s.seed.length+s.ref.length)+7 := by
  have ha := listEq_bound s.seed t.seed
  have hb := listEq_bound s.ref t.ref
  simp only [compare]
  omega

theorem compare_self (s : State) :
    compare s s = (true,2*(s.seed.length+s.ref.length)+7) := by
  simp [compare,listEq_self]
  omega

/-- Preinitialized-state entry point. One decode dispatch; on decoded input,
one replay, one all-field comparison, and one decision branch. -/
def run (start : State) (history : List ContactDigitRow) (wire : List Bool) :
    Option State × ℕ :=
  let p := parseCounted wire
  match p.1 with
  | none => (none,p.2+1)
  | some s =>
    let replay := ChunkedCost.run start history
    let e := compare s replay.1
    (if e.1 then some s else none,p.2+1+replay.2+e.2+1)

theorem erases (c : ℕ) (ref : List Bool) (history : List ContactDigitRow)
    (wire : List Bool) :
    (run (ChunkedReference.initial c ref) history wire).1 =
      RowCheckpoint.restore c ref history wire := by
  rw [← RowCheckpointCost.restoreFast_eq]
  simp only [run,RowCheckpointCost.restoreFast]
  cases h : (parseCounted wire).1 with
  | none => rfl
  | some s =>
    change (if (compare s (ChunkedCost.run (ChunkedReference.initial c ref) history).1).1
      then some s else none) = _
    simp only [compare_correct,ChunkedCost.erases]
    rfl

theorem rejected_parse (start : State) (history : List ContactDigitRow) (wire : List Bool)
    (h : (parseCounted wire).1 = none) :
    run start history wire = (none,(parseCounted wire).2+1) := by simp [run,h]

theorem decoded_charge (start : State) (history : List ContactDigitRow)
    (wire : List Bool) (s : State) (h : (parseCounted wire).1 = some s) :
    (run start history wire).2 = wire.length+3+(ChunkedCost.run start history).2+
      (compare s (ChunkedCost.run start history).1).2 := by
  have hp := (RowCheckpointCost.parse_success wire s h).2
  simp only [run,h]
  omega

/-- Uniform bound includes accepted snapshots and all rejection branches.
The replay term is an upper allowance even when malformed input skips replay. -/
theorem bound (start : State) (history : List ContactDigitRow) (wire : List Bool) :
    (run start history wire).2 ≤ 2*wire.length+(ChunkedCost.run start history).2+6 := by
  have hp := RowCheckpointCost.parse_bound wire
  cases h : (parseCounted wire).1 with
  | none => simp only [run,h]; omega
  | some s =>
    have hw := (RowCheckpointCost.parse_success wire s h).1
    have hl := RowCheckpoint.encoded_length s
    have hc := compare_bound s (ChunkedCost.run start history).1
    rw [decoded_charge start history wire s h]
    have he : wire.length = 2*(s.seed.length+s.ref.length)+4 := by rw [hw,hl]
    omega

/-- On a genuine encoding the parser and both list comparisons attain their
exact charges, so the uniform bound is sharp. -/
theorem genuine_exact (start : State) (history : List ContactDigitRow) :
    let s := ChunkedReference.feed start history
    let wire := RowCheckpoint.encode s
    run start history wire = (some s,2*wire.length+(ChunkedCost.run start history).2+6) := by
  dsimp only
  have hp := RowCheckpointCost.encoded_cost (ChunkedReference.feed start history)
  simp only [run,hp,ChunkedCost.erases,compare_self,ite_true,RowCheckpoint.encoded_length]
  congr 1
  omega

/-- Clock-zero wrapper charges one fixed seed-digit construction unconditionally.
It does not generalize initialization to arbitrary clocks at constant charge. -/
def restoreZero (ref : List Bool) (history : List ContactDigitRow) (wire : List Bool) :
    Option State × ℕ :=
  let r := run (ChunkedReference.initial 0 ref) history wire
  (r.1,1+r.2)

theorem zero_erases (ref : List Bool) (history : List ContactDigitRow) (wire : List Bool) :
    (restoreZero ref history wire).1 = RowCheckpoint.restore 0 ref history wire := by
  exact erases 0 ref history wire

theorem zero_bound (ref : List Bool) (history : List ContactDigitRow) (wire : List Bool) :
    (restoreZero ref history wire).2 ≤
      2*wire.length+(history.map DigitImportCost.width).sum+7*history.length+7 := by
  have h := bound (ChunkedReference.initial 0 ref) history wire
  have hr := ChunkedCost.zero_bound ref history
  simp only [restoreZero]
  omega

theorem resume (ref : List Bool) (history suffix : List ContactDigitRow)
    (wire : List Bool) (s : State) (h : (restoreZero ref history wire).1 = some s) :
    ChunkedReference.feed s suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (history++suffix) := by
  apply RowCheckpoint.resume_state 0 ref history suffix wire s
  rwa [zero_erases] at h

end Nullivance.Recognition.RowRestoreCost
