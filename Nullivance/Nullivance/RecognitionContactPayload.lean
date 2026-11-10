import Nullivance.RecognitionReplayEncodingCost
import Mathlib.Data.Nat.Size

namespace Nullivance.Recognition

/-- Binary magnitude digits of the reduced numerator and positive denominator.
Zero has no magnitude digits; sign, framing and allocation are not charged. -/
def ratPayload (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size

/-- Logical payload of all five unshared rational fields of one observation. -/
def probePayload (a : ProbeObservation) : ℕ :=
  ratPayload a.1 + ratPayload a.2.1.1 + ratPayload a.2.1.2 +
    ratPayload a.2.2.1 + ratPayload a.2.2.2

theorem bitContact_fraction_form (bits : ℕ → Bool) (n : ℕ) :
    bitContact bits n =
      (mkRat 1 (2*(n+1)),
        ((mkRat (↑(if bits n then n+2 else n+1) : ℤ) (2*(n+1)),0),(0,0))) := by
  have h : (n:ℚ)+1 ≠ 0 := by positivity
  cases hb : bits n <;>
    simp [bitContact, hb, deferredContact, shrinkingAllowance, Rat.mkRat_eq_div] <;>
    constructor <;> field_simp
  all_goals ring

theorem bitContact_allowance_den (bits : ℕ → Bool) (n : ℕ) :
    (bitContact bits n).1.den = 2*(n+1) := by
  rw [bitContact_fraction_form]
  simp [Rat.den_mkRat,show 2*(n+1) ≠ 0 by omega]

private theorem payload_mkRat_le (a d : ℕ) (hd : d ≠ 0) :
    ratPayload (mkRat (a : ℤ) d) ≤ a.size + d.size := by
  unfold ratPayload
  rw [Rat.num_mkRat,Rat.den_mkRat,if_neg hd,if_neg hd,Int.ofNat_ediv_ofNat]
  exact Nat.add_le_add (Nat.size_le_size (Nat.div_le_self ..))
    (Nat.size_le_size (Nat.div_le_self ..))

/-- Two-sided size bounds on the canonical fields, even when the mark never
changes. Normalization can shrink the marked coordinate; not the allowance. -/
theorem bitContact_payload_bounds (bits : ℕ → Bool) (n : ℕ) :
    (2*(n+1)).size ≤ probePayload (bitContact bits n) ∧
    probePayload (bitContact bits n) ≤ 3*(2*(n+1)).size + 4 := by
  constructor
  · unfold probePayload ratPayload
    rw [bitContact_allowance_den]
    omega
  · rw [bitContact_fraction_form]
    let d := 2*(n+1)
    let a := if bits n then n+2 else n+1
    have hd : d ≠ 0 := by dsimp [d]; omega
    have ha : a ≤ d := by unfold a d; split <;> omega
    have h1 := payload_mkRat_le 1 d hd
    have h2 := payload_mkRat_le a d hd
    have h3 := Nat.size_le_size ha
    have hz : ratPayload 0 = 1 := by decide +kernel
    change ratPayload (mkRat 1 d) + ratPayload (mkRat (a:ℤ) d) +
      ratPayload 0 + ratPayload 0 + ratPayload 0 ≤ 3*d.size + 4
    rw [hz]
    simp only [Nat.size_one, Nat.cast_one] at h1
    omega

theorem bitContact_payload_unbounded (bits : ℕ → Bool) (K : ℕ) :
    K < probePayload (bitContact bits (2^K)) := by
  apply lt_of_lt_of_le _ (bitContact_payload_bounds bits _).1
  apply Nat.lt_size.mpr
  omega

/-- Sum over the tested prefix only (not the next untested index). -/
def prefixPayload (bits : ℕ → Bool) (clock t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, probePayload (bitContact bits (clock+i))

theorem prefixPayload_upper (bits : ℕ → Bool) (clock t : ℕ) :
    prefixPayload bits clock t ≤ t*(3*(2*(clock+t)).size + 4) := by
  unfold prefixPayload
  calc
    _ ≤ ∑ _i ∈ Finset.range t, (3*(2*(clock+t)).size + 4) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hm : 2*(clock+i+1) ≤ 2*(clock+t) := by omega
      have hs := Nat.size_le_size hm
      have hp := (bitContact_payload_bounds bits (clock+i)).2
      omega
    _ = _ := by simp

/-- The last m samples already require at least m times a growing bit width. -/
theorem prefixPayload_double_lower (bits : ℕ → Bool) (m : ℕ) :
    m*(2*(m+1)).size ≤ prefixPayload bits 0 (m+m) := by
  unfold prefixPayload
  rw [Finset.sum_range_add]
  apply le_trans _ (Nat.le_add_left _ _)
  calc
    _ = ∑ _i ∈ Finset.range m, (2*(m+1)).size := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hm : 2*(m+1) ≤ 2*(0+(m+i)+1) := by omega
      exact (Nat.size_le_size hm).trans (bitContact_payload_bounds bits _).1

/-- No fixed number of magnitude digits per sample bounds every explicitly
materialized prefix, even with a single fixed mark sequence. -/
theorem prefixPayload_not_linear (bits : ℕ → Bool) (C : ℕ) :
    ∃ t, C*t < prefixPayload bits 0 t := by
  let m : ℕ := 2^(2*C)
  have hm : 0 < m := by dsimp [m]; positivity
  have hw : 2*C < (2*(m+1)).size := by
    apply Nat.lt_size.mpr
    change m ≤ 2*(m+1)
    omega
  refine ⟨m+m, ?_⟩
  calc
    C*(m+m) = m*(2*C) := by ring
    _ < m*(2*(m+1)).size := Nat.mul_lt_mul_of_pos_left hw hm
    _ ≤ _ := prefixPayload_double_lower bits m

theorem contactPayload_regression :
    probePayload (bitContact (fun _ => false) 0) = 9 ∧
    probePayload (bitContact (fun _ => true) 0) = 8 ∧
    probePayload (bitContact (fun _ => true) 2) = 11 ∧
    prefixPayload (fun _ => false) 9 0 = 0 := by decide +kernel

end Nullivance.Recognition
