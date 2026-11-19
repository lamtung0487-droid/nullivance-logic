import Nullivance.RecognitionAcquisitionCheck

namespace Nullivance.Recognition.GuardedRestore

inductive Refusal where
  | limited
  | different
  deriving DecidableEq, Repr

def Refusal.verdict : Refusal → AcquisitionCheck.Verdict
  | .limited => .limited
  | .different => .different

inductive Outcome where
  | refused (reason : Refusal)
  | restored (result : ByteWire.Outcome)
  deriving DecidableEq, Repr

def wrap : Except SourceStatus.Stop ByteWire.Outcome → Except SourceStatus.Stop Outcome
  | .error e => .error e
  | .ok out => .ok (.restored out)

/-- One immutable candidate is checked and restored. A failed gate does not
invoke restoration; its reason is not a checkpoint-validation result. -/
def run (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) : Except SourceStatus.Stop Outcome × ℕ :=
  let q := AcquisitionCheck.verify b a source
  match q.1 with
  | .error e => (.error e,q.2+1)
  | .ok .limited => (.ok (.refused .limited),q.2+1)
  | .ok .different => (.ok (.refused .different),q.2+1)
  | .ok .verified =>
    let r := ByteBuffer.restore b n d ref xs a
    (wrap r.1,q.2+1+r.2+1)

theorem refusal_exact (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (reason : Refusal)
    (h : (AcquisitionCheck.verify b a source).1 = .ok reason.verdict) :
    run b n d ref xs a source =
      (.ok (.refused reason),(AcquisitionCheck.verify b a source).2+1) := by
  cases reason <;> simp [Refusal.verdict] at h <;> simp [run,h]

theorem stop_exact (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (e : SourceStatus.Stop)
    (h : (AcquisitionCheck.verify b a source).1 = .error e) :
    run b n d ref xs a source =
      (.error e,(AcquisitionCheck.verify b a source).2+1) := by
  simp [run,h]

theorem verified_exact (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source)
    (h : (AcquisitionCheck.verify b a source).1 = .ok .verified) :
    run b n d ref xs a source =
      (wrap (ByteBuffer.restore b n d ref xs a).1,
        (AcquisitionCheck.verify b a source).2+(ByteBuffer.restore b n d ref xs a).2+2) := by
  simp [run,h]
  omega

theorem restored_buffer_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (out : ByteWire.Outcome) :
    (run b n d ref xs a source).1 = .ok (.restored out) ↔
      (AcquisitionCheck.verify b a source).1 = .ok .verified ∧
        (ByteBuffer.restore b n d ref xs a).1 = .ok out := by
  cases hq : (AcquisitionCheck.verify b a source).1 with
  | error e => simp [run,hq]
  | ok v => cases v with
    | limited => simp [run,hq]
    | different => simp [run,hq]
    | verified =>
      cases hr : (ByteBuffer.restore b n d ref xs a).1 <;> simp [run,hq,hr,wrap]

/-- Exact end-to-end condition: source agreement AND the existing source-based
restoration outcome, including malformed/refused/checked failure outcomes. -/
theorem restored_source_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (out : ByteWire.Outcome) :
    (run b n d ref xs a source).1 = .ok (.restored out) ↔
      (a.size ≤ b ∧ ByteSource.Matches source 0 a.data.toList) ∧
        (ByteSource.restore b n d ref xs source).1 = .ok out := by
  rw [restored_buffer_iff]
  constructor
  · rintro ⟨hq,hr⟩
    refine ⟨(AcquisitionCheck.verified_iff b a source).mp hq,?_⟩
    rw [← AcquisitionCheck.restoration_agrees b n d ref xs a source hq]
    exact hr
  · rintro ⟨hm,hr⟩
    have hq := (AcquisitionCheck.verified_iff b a source).mpr hm
    refine ⟨hq,?_⟩
    rw [AcquisitionCheck.restoration_agrees b n d ref xs a source hq]
    exact hr

theorem refusal_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (reason : Refusal) :
    (run b n d ref xs a source).1 = .ok (.refused reason) ↔
      (AcquisitionCheck.verify b a source).1 = .ok reason.verdict := by
  cases hq : (AcquisitionCheck.verify b a source).1 with
  | error e => simp [run,hq]
  | ok v => cases v with
    | limited => cases reason <;> simp [run,hq,Refusal.verdict]
    | different => cases reason <;> simp [run,hq,Refusal.verdict]
    | verified =>
      cases hr : (ByteBuffer.restore b n d ref xs a).1 <;>
        cases reason <;> simp [run,hq,hr,wrap,Refusal.verdict]

/-- The immutable buffer adapter cannot create a second source error. -/
theorem error_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (e : SourceStatus.Stop) :
    (run b n d ref xs a source).1 = .error e ↔
      (AcquisitionCheck.verify b a source).1 = .error e := by
  cases hq : (AcquisitionCheck.verify b a source).1 with
  | error err => simp [run,hq]
  | ok v => cases v with
    | limited => simp [run,hq]
    | different => simp [run,hq]
    | verified =>
      by_cases ha : a.size ≤ b <;> simp [run,hq,ByteBuffer.finite_result,ha,wrap]

theorem cost_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).2 ≤ 23*b+n*(6*d+14)+32 := by
  have hq := AcquisitionCheck.verify_bound b a source
  have hr := ByteBuffer.restore_bound b n d ref xs a
  cases h : (AcquisitionCheck.verify b a source).1 with
  | error e => simp [run,h]; nlinarith
  | ok v => cases v <;> simp [run,h] <;> nlinarith

theorem rejected_cost_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source)
    (h : (AcquisitionCheck.verify b a source).1 ≠ .ok .verified) :
    (run b n d ref xs a source).2 ≤ 9*b+12 := by
  have hq := AcquisitionCheck.verify_bound b a source
  cases he : (AcquisitionCheck.verify b a source).1 with
  | error e => simp [run,he]; omega
  | ok v => cases v <;> simp_all [run]

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (st : ChunkedReference.State)
    (h : (run b n d ref xs a source).1 = .ok (.restored (.checked (some st)))) :
    ChunkedReference.feed st suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  have hr := ((restored_buffer_iff b n d ref xs a source (.checked (some st))).mp h).2
  exact ByteBuffer.resume b n d ref xs suffix a st hr

end Nullivance.Recognition.GuardedRestore
