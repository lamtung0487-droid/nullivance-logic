import Nullivance.RecognitionAccumulatorAcquisition

namespace Nullivance.Recognition.AllocationTrace

open AccumulatorAcquisition

/-- Number of matching bytes before the first mismatch, terminal event or cap.
This specification stops at mismatch; it does not replace the status drain. -/
def matched (a : ByteArray) (s : ByteSource.Source) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, i => match s i with
    | .byte x => if (FusedAcquisition.byteTest a i x).1 then 1+matched a s b (i+1) else 0
    | _ => 0

def outputLength : Except SourceStatus.Stop ReusedRestore.Verdict → ℕ
  | .ok (.verified xs) => xs.length
  | _ => 0

theorem matched_bound (a : ByteArray) (s : ByteSource.Source) (b i : ℕ) :
    matched a s b i ≤ b := by
  induction b generalizing i with
  | zero => simp [matched]
  | succ b ih =>
    cases h : s i <;> simp [matched,h]
    split <;> have hi := ih (i+1) <;> omega

/-- Exact construction events: incoming charge + speculative prefix + export.
The output length includes any incoming prefix only on successful export. -/
theorem loop_made (a : ByteArray) (s : ByteSource.Source) (b i : ℕ)
    (rev : List UInt8) (reads made work : ℕ) :
    (loop a s b i rev reads made work).made = made + matched a s b i +
      outputLength (loop a s b i rev reads made work).result := by
  induction b generalizing i rev reads made work with
  | zero => cases hs : s i <;> cases ht : (FusedAcquisition.endTest a i).1 <;>
      simp [loop,matched,hs,ht,export_exact,outputLength]
  | succ b ih =>
    cases hs : s i with
    | pending => simp [loop,matched,hs,outputLength]
    | failed c => simp [loop,matched,hs,outputLength]
    | eof => cases ht : (FusedAcquisition.endTest a i).1 <;>
        simp [loop,matched,hs,ht,export_exact,outputLength]
    | byte x =>
      cases ht : (FusedAcquisition.byteTest a i x).1 with
      | true => simp only [loop,matched,hs,ht,ite_true,ih]; omega
      | false =>
        cases hr : (ByteSource.receive s b (i+1)).result with
        | error e => simp [loop,matched,hs,ht,TailDrain.loop_exact,hr,TailDrain.status,outputLength]
        | ok out => cases out <;>
            simp [loop,matched,hs,ht,TailDrain.loop_exact,hr,TailDrain.status,outputLength]

/-- Public admission may reject before reading or constructing any prefix. -/
def admittedMatches (b : ℕ) (a : ByteArray) (s : ByteSource.Source) : ℕ :=
  if a.size ≤ b then matched a s b 0 else 0

theorem check_made (b : ℕ) (a : ByteArray) (s : ByteSource.Source) :
    (check b a s).made = admittedMatches b a s + outputLength (check b a s).result := by
  by_cases h : a.size ≤ b
  · simpa [check,admittedMatches,h] using loop_made a s b 0 [] 0 0 0
  · simp [check,admittedMatches,h,outputLength]

theorem rejected_made (b : ℕ) (a : ByteArray) (s : ByteSource.Source)
    (h : outputLength (check b a s).result = 0) :
    (check b a s).made = admittedMatches b a s := by rw [check_made,h,Nat.add_zero]

theorem verified_made (b : ℕ) (a : ByteArray) (s : ByteSource.Source) (xs : List UInt8)
    (h : (check b a s).result = .ok (.verified xs)) :
    (check b a s).made = matched a s b 0 + xs.length := by
  have ha := ((checked_payload_iff b a s xs).mp h).1
  simp [check_made,admittedMatches,ha,h,outputLength]

theorem loop_verified_length (a : ByteArray) (s : ByteSource.Source) (b i : ℕ)
    (rev : List UInt8) (reads made work : ℕ) (xs : List UInt8)
    (h : (loop a s b i rev reads made work).result = .ok (.verified xs)) :
    xs.length = rev.length + matched a s b i := by
  induction b generalizing i rev reads made work with
  | zero =>
    cases hs : s i <;> cases ht : (FusedAcquisition.endTest a i).1 <;>
      simp [loop,hs,ht,export_exact] at h
    all_goals subst xs; simp [matched]
  | succ b ih =>
    cases hs : s i with
    | pending => simp [loop,hs] at h
    | failed c => simp [loop,hs] at h
    | eof =>
      cases ht : (FusedAcquisition.endTest a i).1 <;> simp [loop,hs,ht,export_exact] at h
      subst xs; simp [matched,hs]
    | byte x =>
      cases ht : (FusedAcquisition.byteTest a i x).1 with
      | true =>
        simp only [loop,hs,ht,ite_true] at h
        have hi := ih (i+1) (x::rev) (reads+1) (made+1)
          (work+5+(FusedAcquisition.byteTest a i x).2) h
        simp [matched,hs,ht] at ⊢; simp only [List.length_cons] at hi; omega
      | false =>
        cases hr : (ByteSource.receive s b (i+1)).result with
        | error e => simp [loop,hs,ht,TailDrain.loop_exact,hr,TailDrain.status] at h
        | ok out => cases out <;> simp [loop,hs,ht,TailDrain.loop_exact,hr,TailDrain.status] at h

theorem verified_twice (b : ℕ) (a : ByteArray) (s : ByteSource.Source) (xs : List UInt8)
    (h : (check b a s).result = .ok (.verified xs)) :
    (check b a s).made = 2*xs.length := by
  have ha := ((checked_payload_iff b a s xs).mp h).1
  have hl : (loop a s b 0 [] 0 0 0).result = .ok (.verified xs) := by
    simpa [check,ha] using h
  have hh := loop_verified_length a s b 0 [] 0 0 0 xs hl
  have hm := verified_made b a s xs h
  simp only [List.length_nil,Nat.zero_add] at hh
  omega

end Nullivance.Recognition.AllocationTrace
