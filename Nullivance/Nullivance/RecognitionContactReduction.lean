import Nullivance.RecognitionContactPayload
import Nullivance.RecognitionCycleSetupCost

namespace Nullivance.Recognition

/-- Positive denominator required for the normalization specification.
The second return component charges only Euclidean remainder calls, not the
two final exact divisions, which are present in the reference program. -/
def reduceNatFraction (a d : ℕ) : (ℕ × ℕ) × ℕ :=
  let e := euclidCounted d a
  ((a/e.1,d/e.1),e.2)

theorem reduceNatFraction_fields (a d : ℕ) (hd : d ≠ 0) :
    (reduceNatFraction a d).1 =
      ((mkRat (a:ℤ) d).num.natAbs,(mkRat (a:ℤ) d).den) := by
  simp only [reduceNatFraction,euclidCounted_value,Rat.num_mkRat,Rat.den_mkRat,
    if_neg hd,Int.natAbs_natCast,Int.ofNat_ediv_ofNat]

/-- Two nonconstant rational fields in the raw common-denominator form of
DR-0155. The three other fields are known zeros (no reduction here). -/
def contactReduce (b : Bool) (n : ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ :=
  let d := 2*(n+1)
  let e := reduceNatFraction 1 d
  let p := reduceNatFraction (if b then n+2 else n+1) d
  ((e.1,p.1),e.2+p.2)

theorem contactReduce_fields (bits : ℕ → Bool) (n : ℕ) :
    let obs := bitContact bits n
    (contactReduce (bits n) n).1 =
      ((obs.1.num.natAbs, obs.1.den), (obs.2.1.1.num.natAbs,obs.2.1.1.den)) := by
  rw [bitContact_fraction_form]
  simp only [contactReduce,reduceNatFraction_fields _ _ (show 2*(n+1) ≠ 0 by omega),
    Nat.cast_one]

private theorem remStep (d a : ℕ) (ha : a ≠ 0) :
    (euclidCounted d a).2 = (euclidCounted a (d%a)).2 + 1 := by
  rw [euclidCounted]; simp [ha]

private theorem remZero (a : ℕ) : (euclidCounted a 0).2 = 0 := by
  rw [euclidCounted]; simp

private theorem remOne (d : ℕ) : (euclidCounted d 1).2 = 1 := by
  rw [remStep _ 1 (by decide),Nat.mod_one,remZero]

/-- Exact marked-coordinate remainder count, including the exceptional first
three clocks. For n at least three the remainder chain starts with n, then 2. -/
def markedRemainders (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n ≤ 2 then 2 else 3 + n%2

theorem euclid_marked_exact (n : ℕ) :
    (euclidCounted (2*(n+1)) (n+2)).2 = markedRemainders n := by
  by_cases hs : n ≤ 2
  · have ht : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases ht with rfl | rfl | rfl <;> decide +kernel
  · have h1 : 2*(n+1)%(n+2) = n := by
      rw [show 2*(n+1) = n+(n+2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (n+2)%n = 2 := by
      rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    rw [remStep _ (n+2) (by omega),h1,remStep _ n (by omega),h2,
      remStep _ 2 (by decide)]
    have h3 : n%2 = 0 ∨ n%2 = 1 := by omega
    rcases h3 with h | h <;> simp [markedRemainders,hs,show n ≠ 0 by omega,h,remZero,remOne]

theorem contactReduce_cost (b : Bool) (n : ℕ) :
    (contactReduce b n).2 = if b then 1 + markedRemainders n else 2 := by
  cases b with
  | true => simp [contactReduce,reduceNatFraction,remOne,euclid_marked_exact]
  | false =>
    simp only [contactReduce,reduceNatFraction,Bool.false_eq_true,ite_false,remOne]
    rw [remStep _ (n+1) (by omega)]
    simp [remZero]

theorem contactReduce_sharp_bound (b : Bool) (n : ℕ) :
    (contactReduce b n).2 ≤ 5 ∧ (contactReduce true 3).2 = 5 := by
  constructor
  · rw [contactReduce_cost]
    cases b <;> simp [markedRemainders]
    split_ifs <;> omega
  · decide +kernel

def reductionPrefixCost (bits : ℕ → Bool) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, (contactReduce (bits i) i).2

private theorem allFalseCost (bits : ℕ → Bool) (t : ℕ) (hh : ∀ i < t, bits i = false) :
    reductionPrefixCost bits t = 2*t := by
  unfold reductionPrefixCost
  calc
    _ = ∑ _i ∈ Finset.range t, 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [contactReduce_cost,hh i (Finset.mem_range.mp hi)]
    _ = _ := by simp [Nat.mul_comm]

theorem contactReduce_scan_none (bits : ℕ → Bool) (B : ℕ)
    (h : scanObservedContact (bitContact bits) (1/2) B = none) :
    reductionPrefixCost bits B = 2*B := by
  apply allFalseCost
  have hn := (scanObservedContact_none _ _ _).mp h
  intro i hi
  cases hb : bits i with
  | false => rfl
  | true => exact (hn ⟨i,hi,(bitContact_floor _ _).mpr hb⟩).elim

theorem contactReduce_scan_hit (bits : ℕ → Bool) (B k : ℕ)
    (h : scanObservedContact (bitContact bits) (1/2) B = some k) :
    reductionPrefixCost bits (k+1) = 2*k + 1 + markedRemainders k := by
  obtain ⟨_,hk,he⟩ := (scanObservedContact_some _ _ _ _).mp h
  have hf : ∀ i < k, bits i = false := by
    intro i hi
    cases hb : bits i with
    | false => rfl
    | true => exact ((he i hi) ((bitContact_floor _ _).mpr hb)).elim
  change (∑ i ∈ Finset.range (k+1), (contactReduce (bits i) i).2) = _
  rw [Finset.sum_range_succ]
  change reductionPrefixCost bits k + _ = _
  rw [allFalseCost bits k hf,contactReduce_cost,(bitContact_floor _ _).mp hk]
  simp [Nat.add_assoc]

theorem contactReduction_regression :
    (contactReduce true 0) = (((1,2),(1,1)),2) ∧
    (contactReduce true 1) = (((1,4),(3,4)),3) ∧
    (contactReduce true 2) = (((1,6),(2,3)),3) ∧
    (contactReduce true 3) = (((1,8),(5,8)),5) ∧
    (contactReduce true 4) = (((1,10),(3,5)),4) ∧
    (contactReduce false 3) = (((1,8),(1,2)),2) ∧
    reductionPrefixCost (fun i => decide (i=3)) 4 = 11 := by decide +kernel

end Nullivance.Recognition
