import Nullivance.RecognitionGuardedRestore

namespace Nullivance.Recognition.ReusedRestore

inductive Verdict where
  | limited
  | different
  | verified (bytes : List UInt8)
  deriving DecidableEq, Repr

/-- Retain the actually received and compared list. No array-to-list conversion
is executed, and no caller-supplied cached verdict is accepted. Costs follow
AcquisitionCheck.verify; carrying a list reference adds no charged traversal. -/
def check (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    Except SourceStatus.Stop Verdict × ℕ :=
  if a.size ≤ b then
    let r := ByteSource.receive source b 0
    match r.result with
    | .error e => (.error e,3+r.reads+r.made+1)
    | .ok .limited => (.ok .limited,3+r.reads+r.made+1)
    | .ok (.complete bytes) =>
      let c := AcquisitionCheck.same a bytes 0
      (if c.1 then .ok (.verified bytes) else .ok .different,
        3+r.reads+r.made+1+c.2+1)
  else (.ok .limited,3)

/-- Specification bridge, not an implementation: successful comparison forces
the returned list to equal the candidate's entire byte sequence. -/
theorem check_exact (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    check b a source =
      (match (AcquisitionCheck.verify b a source).1 with
       | .error e => .error e
       | .ok .limited => .ok .limited
       | .ok .different => .ok .different
       | .ok .verified => .ok (.verified a.data.toList),
       (AcquisitionCheck.verify b a source).2) := by
  by_cases ha : a.size ≤ b
  · cases hr : (ByteSource.receive source b 0).result with
    | error e => simp [check,AcquisitionCheck.verify,ha,hr]
    | ok out => cases out with
      | limited => simp [check,AcquisitionCheck.verify,ha,hr]
      | complete bytes =>
        by_cases hc : (AcquisitionCheck.same a bytes 0).1 = true
        · have he := (AcquisitionCheck.same_spec a bytes).mp hc
          subst bytes
          simp [check,AcquisitionCheck.verify,ha,hr,hc]
        · simp [check,AcquisitionCheck.verify,ha,hr,hc]
  · simp [check,AcquisitionCheck.verify,ha]

theorem checked_payload_iff (b : ℕ) (a : ByteArray) (source : ByteSource.Source)
    (bytes : List UInt8) :
    (check b a source).1 = .ok (.verified bytes) ↔
      a.size ≤ b ∧ ByteSource.Matches source 0 a.data.toList ∧ bytes = a.data.toList := by
  rw [check_exact]
  have hs := AcquisitionCheck.verified_iff b a source
  cases h : (AcquisitionCheck.verify b a source).1 with
  | error e => simp [h] at hs; simp; tauto
  | ok out => cases out <;> simp [h] at hs <;> simp [hs,eq_comm] <;> tauto

theorem check_cost (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).2 = (AcquisitionCheck.verify b a source).2 := by
  rw [check_exact]

/-- The payload from this call's successful comparison goes directly to the
finite byte-wire validator. The original source is received only once. -/
def run (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    Except SourceStatus.Stop GuardedRestore.Outcome × ℕ :=
  let q := check b a source
  match q.1 with
  | .error e => (.error e,q.2+1)
  | .ok .limited => (.ok (.refused .limited),q.2+1)
  | .ok .different => (.ok (.refused .different),q.2+1)
  | .ok (.verified bytes) =>
    let r := ByteWire.restore b n d ref xs bytes
    (.ok (.restored r.1),q.2+1+r.2+1)

theorem verified_exact (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source)
    (h : (AcquisitionCheck.verify b a source).1 = .ok .verified) :
    run b n d ref xs a source =
      (.ok (.restored (ByteWire.restore b n d ref xs a.data.toList).1),
        (AcquisitionCheck.verify b a source).2+
          (ByteWire.restore b n d ref xs a.data.toList).2+2) := by
  simp [run,check_exact,h]
  omega

theorem rejected_exact (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source)
    (h : (AcquisitionCheck.verify b a source).1 ≠ .ok .verified) :
    run b n d ref xs a source = GuardedRestore.run b n d ref xs a source := by
  cases hq : (AcquisitionCheck.verify b a source).1 with
  | error e => simp [run,check_exact,GuardedRestore.run,hq]
  | ok out => cases out <;> simp_all [run,check_exact,GuardedRestore.run]

theorem result_eq (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).1 = (GuardedRestore.run b n d ref xs a source).1 := by
  by_cases h : (AcquisitionCheck.verify b a source).1 = .ok .verified
  · have ha := ((AcquisitionCheck.verified_iff b a source).mp h).1
    simp [verified_exact b n d ref xs a source h,
      GuardedRestore.verified_exact b n d ref xs a source h,
      ByteBuffer.finite_result,ha,GuardedRestore.wrap]
  · rw [rejected_exact b n d ref xs a source h]

/-- Exact saving for every successful gate, including malformed checkpoints
and downstream refusals. Costs, not merely results, are related separately. -/
theorem saved_cost (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source)
    (h : (AcquisitionCheck.verify b a source).1 = .ok .verified) :
    (run b n d ref xs a source).2 + (4*a.size+3) =
      (GuardedRestore.run b n d ref xs a source).2 := by
  have ha := ((AcquisitionCheck.verified_iff b a source).mp h).1
  simp [verified_exact b n d ref xs a source h,
    GuardedRestore.verified_exact b n d ref xs a source h,
    ByteBuffer.restore_exact,ha]
  omega

theorem cost_le (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).2 ≤ (GuardedRestore.run b n d ref xs a source).2 := by
  by_cases h : (AcquisitionCheck.verify b a source).1 = .ok .verified
  · have hs := saved_cost b n d ref xs a source h; omega
  · rw [rejected_exact b n d ref xs a source h]

theorem cost_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).2 ≤ 19*b+n*(6*d+14)+28 := by
  have hq := AcquisitionCheck.verify_bound b a source
  have hr := ByteWire.restore_bound b n d ref xs a.data.toList
  cases h : (AcquisitionCheck.verify b a source).1 with
  | error e => simp [run,check_exact,h]; nlinarith
  | ok out => cases out <;> simp [run,check_exact,h] <;> nlinarith

theorem restored_source_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (out : ByteWire.Outcome) :
    (run b n d ref xs a source).1 = .ok (.restored out) ↔
      (a.size ≤ b ∧ ByteSource.Matches source 0 a.data.toList) ∧
        (ByteSource.restore b n d ref xs source).1 = .ok out := by
  rw [result_eq,GuardedRestore.restored_source_iff]

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (st : ChunkedReference.State)
    (h : (run b n d ref xs a source).1 = .ok (.restored (.checked (some st)))) :
    ChunkedReference.feed st suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  rw [result_eq] at h
  exact GuardedRestore.resume b n d ref xs suffix a source st h

end Nullivance.Recognition.ReusedRestore
