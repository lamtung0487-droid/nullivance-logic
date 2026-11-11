import Nullivance.RecognitionContactPayload

namespace Nullivance.Recognition

/-- Little-endian increment. Charge one digit constructor for each new head,
including a fresh leading one on overflow; retain the untouched tail. -/
def allowanceInc : List Bool → List Bool × ℕ
  | [] => ([true],1)
  | false :: xs => (true :: xs,1)
  | true :: xs =>
    let r := allowanceInc xs
    (false :: r.1,r.2+1)

def allowanceOnes : List Bool → ℕ
  | [] => 0
  | false :: xs => allowanceOnes xs
  | true :: xs => allowanceOnes xs + 1

theorem allowanceInc_bits (n : ℕ) : (allowanceInc n.bits).1 = (n+1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    cases b with
    | false =>
      have hp : n ≠ 0 := by intro h; have := hn h; contradiction
      change (allowanceInc (2*n).bits).1 = (2*n+1).bits
      simp [Nat.bit0_bits _ hp,allowanceInc]
    | true =>
      change (allowanceInc (2*n+1).bits).1 = (2*n+1+1).bits
      rw [show 2*n+1+1 = 2*(n+1) by omega,Nat.bit0_bits _ (by omega),Nat.bit1_bits]
      simp [allowanceInc,ih]

theorem allowanceInc_balance (xs : List Bool) :
    (allowanceInc xs).2 + allowanceOnes (allowanceInc xs).1 = 2 + allowanceOnes xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [allowanceInc,allowanceOnes] at * <;> omega

/-- Emits one denominator and maintains the successor seed, including after
the final emission. The outer list spine is not an integer digit. -/
def allowanceDigitRun (xs : List Bool) : ℕ → List (List Bool) × List Bool × ℕ
  | 0 => ([],xs,0)
  | t+1 =>
    let next := allowanceInc xs
    let rest := allowanceDigitRun next.1 t
    ((false :: xs) :: rest.1, rest.2.1, 1 + next.2 + rest.2.2)

theorem allowanceDigitRun_observations (bits : ℕ → Bool) (clock t : ℕ) :
    (allowanceDigitRun (clock+1).bits t).1 =
      (List.range' clock t).map (fun i => (bitContact bits i).1.den.bits) ∧
    (allowanceDigitRun (clock+1).bits t).2.1 = (clock+t+1).bits := by
  induction t generalizing clock with
  | zero => simp [allowanceDigitRun,List.range']
  | succ t ih =>
    obtain ⟨hv,hs⟩ := ih (clock+1)
    simp only [allowanceDigitRun,allowanceInc_bits,List.range'_succ,List.map_cons]
    rw [hv,hs,bitContact_allowance_den,Nat.bit0_bits _ (by omega)]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem allowanceDigitRun_balance (xs : List Bool) (t : ℕ) :
    (allowanceDigitRun xs t).2.2 + allowanceOnes (allowanceDigitRun xs t).2.1 =
      3*t + allowanceOnes xs := by
  induction t generalizing xs with
  | zero => simp [allowanceDigitRun]
  | succ t ih =>
    have ht := ih (allowanceInc xs).1
    have hi := allowanceInc_balance xs
    simp only [allowanceDigitRun]
    omega

private theorem positiveOnes (n : ℕ) (hn : n ≠ 0) : 0 < allowanceOnes n.bits := by
  induction n using Nat.binaryRec' with
  | zero => contradiction
  | bit b n hc ih =>
    cases b with
    | true => simp [allowanceOnes]
    | false =>
      have hn' : n ≠ 0 := by intro h; have := hc h; contradiction
      change 0 < allowanceOnes (2*n).bits
      simpa [Nat.bit0_bits _ hn',allowanceOnes] using ih hn'

theorem allowanceDigitRun_zero_bound (t : ℕ) :
    (allowanceDigitRun (Nat.bits 1) t).2.2 ≤ 3*t := by
  have h := allowanceDigitRun_balance (Nat.bits 1) t
  have hs := (allowanceDigitRun_observations (fun _ => false) 0 t).2
  simp only [Nat.zero_add] at hs
  rw [hs] at h
  have hp := positiveOnes (t+1) (by omega)
  change _ + _ = 3*t+1 at h
  omega

private theorem onesPower (k : ℕ) : allowanceOnes (2^k).bits = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,Nat.mul_comm,Nat.bit0_bits _ (by positivity)]
    exact ih

theorem allowanceDigitRun_sharp (k : ℕ) :
    (allowanceDigitRun (Nat.bits 1) (2^k-1)).2.2 = 3*(2^k-1) := by
  let t := 2^k-1
  have h := allowanceDigitRun_balance (Nat.bits 1) t
  have hs := (allowanceDigitRun_observations (fun _ => false) 0 t).2
  have hp : t+1 = 2^k := by dsimp [t]; have := Nat.two_pow_pos k; omega
  simp only [Nat.zero_add,hp] at hs
  rw [hs,onesPower] at h
  change _ + 1 = 3*t+1 at h
  exact Nat.add_right_cancel h

theorem allowanceInc_carry_cost (k : ℕ) :
    (allowanceInc (List.replicate k true)).2 = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,allowanceInc,ih]

theorem allowanceInc_power_boundary (k : ℕ) :
    (allowanceInc (2^k-1).bits).2 = k+1 := by
  have hb : (2^k-1).bits = List.replicate k true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2^(k+1)-1 = 2*(2^k-1)+1 by
        rw [pow_succ]; have := Nat.two_pow_pos k; omega]
      rw [Nat.bit1_bits,ih,List.replicate_succ]
  rw [hb,allowanceInc_carry_cost]

theorem allowanceDigitRun_regression :
    allowanceDigitRun [true] 0 = ([],[true],0) ∧
    allowanceDigitRun [true] 3 =
      ([[false,true],[false,false,true],[false,true,true]],[false,false,true],9) ∧
    (allowanceDigitRun [true,true,true] 1).2.2 = 5 := by decide +kernel

end Nullivance.Recognition
