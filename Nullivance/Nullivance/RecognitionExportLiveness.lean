import Nullivance.RecognitionAccumulatorAcquisition

namespace Nullivance.Recognition.ExportLiveness

/-- Abstract list-node liveness during export, including a transient new cons
before the old head is released. retained models a pinned original input chain
containing the current suffix. Output nodes are disjoint from that chain.
This is not a physical heap or compiler semantics. -/
def tracked (retained : ℕ) : List UInt8 → List UInt8 → ℕ → ℕ → ℕ →
    AccumulatorAcquisition.Receipt × ℕ
  | [],out,reads,made,work =>
      (⟨.ok (.verified out),reads,made,work+1⟩,retained+out.length)
  | x::rev,out,reads,made,work =>
      let r := tracked retained rev (x::out) reads (made+1) (work+2)
      (r.1,max (max retained (rev.length+1)+out.length+1) r.2)

theorem result_eq (retained : ℕ) (rev out : List UInt8) (reads made work : ℕ) :
    (tracked retained rev out reads made work).1 =
      AccumulatorAcquisition.exportBytes rev out reads made work := by
  induction rev generalizing out made work with
  | nil => rfl
  | cons x rev ih =>
      simpa [tracked,AccumulatorAcquisition.exportBytes] using ih (x::out) (made+1) (work+2)

/-- Dropping the previous input head at each tail call, without an alias pin. -/
theorem released_peak (rev out : List UInt8) (reads made work : ℕ) :
    (tracked 0 rev out reads made work).2 =
      rev.length+out.length+(if rev = [] then 0 else 1) := by
  induction rev generalizing out made work with
  | nil => simp [tracked]
  | cons x rev ih =>
      simp only [tracked,ih,List.length_cons,List.cons_ne_nil,ite_false]
      split <;> simp_all
      omega

/-- A pinned original chain keeps every suffix reachable throughout export. -/
theorem pinned_peak (retained : ℕ) (rev out : List UInt8) (reads made work : ℕ)
    (h : rev.length ≤ retained) :
    (tracked retained rev out reads made work).2 = retained+out.length+rev.length := by
  induction rev generalizing out made work with
  | nil => simp [tracked]
  | cons x rev ih =>
      simp only [List.length_cons] at h
      have ht : rev.length ≤ retained := by omega
      have hi := ih (x::out) (made+1) (work+2) ht
      simp only [tracked,hi,List.length_cons]
      rw [max_eq_left h]
      omega

theorem fresh_export (rev : List UInt8) (reads made work : ℕ) :
    (tracked 0 rev [] reads made work).2 = rev.length+(if rev = [] then 0 else 1) ∧
    (tracked rev.length rev [] reads made work).2 = 2*rev.length := by
  constructor
  · simpa using released_peak rev [] reads made work
  · have h := pinned_peak rev.length rev [] reads made work (Nat.le_refl _)
    simpa [Nat.mul_two,Nat.two_mul] using h

theorem pinned_not_less (rev out : List UInt8) (reads made work : ℕ) :
    (tracked 0 rev out reads made work).2 ≤
      (tracked rev.length rev out reads made work).2 := by
  rw [released_peak,pinned_peak _ _ _ _ _ _ (Nat.le_refl _)]
  cases rev <;> simp

end Nullivance.Recognition.ExportLiveness
