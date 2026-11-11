import Nullivance.RecognitionAllowanceDigits
import Nullivance.RecognitionContactReduction

namespace Nullivance.Recognition

abbrev CoordinateDigits := List Bool × List Bool
abbrev ContactDigitRow := List Bool × CoordinateDigits

/-- Supplied constant half, old seed s, computed successor s+1 and doubled
denominator 2s. Only selects existing lists or their tail. -/
def selectCoordinateDigits (half : CoordinateDigits) (b : Bool)
    (seed next doubled : List Bool) : CoordinateDigits :=
  if b then
    if next.headI then (next,doubled) else (next.tail,seed)
  else half

private theorem contactGcd (s : ℕ) :
    (2*s).gcd (s+1) = Nat.gcd 2 (s+1) := by
  have h := Nat.gcd_sub_left_left_of_dvd (s+1) (show 2*s ≤ 2*(s+1) by omega)
    (show s+1 ∣ 2*(s+1) from dvd_mul_left _ _)
  rw [show 2*(s+1)-2*s = 2 by omega] at h
  exact h.symm

/-- Equality with reduced fields, not just equality of rational values. -/
theorem selectCoordinateDigits_exact (b : Bool) (s : ℕ) (hs : 0 < s) :
    selectCoordinateDigits (Nat.bits 1,Nat.bits 2) b s.bits (s+1).bits (2*s).bits =
    let p := (reduceNatFraction (if b then s+1 else s) (2*s)).1
    (p.1.bits,p.2.bits) := by
  cases b with
  | false =>
    simp [selectCoordinateDigits,reduceNatFraction,euclidCounted_value,hs.ne',Nat.div_self hs]
  | true =>
    simp only [selectCoordinateDigits,ite_true,reduceNatFraction,euclidCounted_value,
      contactGcd,Nat.gcd_rec 2 (s+1)]
    by_cases h : (s+1)%2 = 0
    · have he : s+1 = 2*((s+1)/2) := by omega
      have hw : (s+1).bits = false :: ((s+1)/2).bits := by
        conv_lhs => rw [he]
        exact Nat.bit0_bits _ (by omega)
      simp [h,hw]
    · have ho : (s+1)%2 = 1 := by omega
      have hw : (s+1).bits = true :: ((s+1)/2).bits := by
        conv_lhs => rw [show s+1 = 2*((s+1)/2)+1 by omega]
        exact Nat.bit1_bits _
      simp [ho,hw]

/-- Output three variable fields in one pass. The supplied half and prior
tails are shared. Charge only fresh digit heads as in DR-0157. -/
def markedDigitRun (half : CoordinateDigits) (bits : ℕ → Bool)
    (clock : ℕ) (seed : List Bool) : ℕ → List ContactDigitRow × List Bool × ℕ
  | 0 => ([],seed,0)
  | t+1 =>
    let next := allowanceInc seed
    let doubled := false :: seed
    let coord := selectCoordinateDigits half (bits clock) seed next.1 doubled
    let rest := markedDigitRun half bits (clock+1) next.1 t
    ((doubled,coord) :: rest.1,rest.2.1,1+next.2+rest.2.2)

def contactObservationDigits (bits : ℕ → Bool) (i : ℕ) : ContactDigitRow :=
  let obs := bitContact bits i
  (obs.1.den.bits,obs.2.1.1.num.natAbs.bits,obs.2.1.1.den.bits)

theorem markedDigitRow_exact (bits : ℕ → Bool) (i : ℕ) :
    let seed := (i+1).bits
    let d := false :: seed
    (d,selectCoordinateDigits (Nat.bits 1,Nat.bits 2) (bits i) seed
      (allowanceInc seed).1 d) = contactObservationDigits bits i := by
  dsimp only
  rw [allowanceInc_bits,← Nat.bit0_bits _ (show i+1 ≠ 0 by omega)]
  rw [selectCoordinateDigits_exact _ _ (by omega)]
  unfold contactObservationDigits
  dsimp only
  rw [bitContact_allowance_den]
  have h := congrArg Prod.snd (contactReduce_fields bits i)
  change (reduceNatFraction (if bits i then i+1+1 else i+1) (2*(i+1))).1 = _ at h
  rw [h]

theorem markedDigitRun_observations (bits : ℕ → Bool) (c t : ℕ) :
    (markedDigitRun (Nat.bits 1,Nat.bits 2) bits c (c+1).bits t).1 =
      (List.range' c t).map (contactObservationDigits bits) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [markedDigitRun,List.range'_succ,List.map_cons]
    rw [markedDigitRow_exact,allowanceInc_bits,ih]

/-- Same recurrence of actual constructors, irrespective of the mark. -/
theorem markedDigitRun_account (half : CoordinateDigits) (bits : ℕ → Bool)
    (c t : ℕ) (seed : List Bool) :
    (markedDigitRun half bits c seed t).2 = (allowanceDigitRun seed t).2 := by
  induction t generalizing seed c with
  | zero => rfl
  | succ t ih =>
    simp only [markedDigitRun,allowanceDigitRun,ih]

theorem markedDigitRun_bound (bits : ℕ → Bool) (t : ℕ) :
    (markedDigitRun (Nat.bits 1,Nat.bits 2) bits 0 (Nat.bits 1) t).2.2 ≤ 3*t := by
  rw [markedDigitRun_account]
  exact allowanceDigitRun_zero_bound t

theorem markedDigitRun_sharp (bits : ℕ → Bool) (k : ℕ) :
    (markedDigitRun (Nat.bits 1,Nat.bits 2) bits 0 (Nat.bits 1) (2^k-1)).2.2 =
      3*(2^k-1) := by
  rw [markedDigitRun_account]
  exact allowanceDigitRun_sharp k

theorem markedDigits_regression :
    let half := (Nat.bits 1,Nat.bits 2)
    (markedDigitRun half (fun _ => true) 0 [true] 3).1 =
      [(Nat.bits 2,Nat.bits 1,Nat.bits 1),(Nat.bits 4,Nat.bits 3,Nat.bits 4),
       (Nat.bits 6,Nat.bits 2,Nat.bits 3)] ∧
    (markedDigitRun half (fun _ => false) 2 (Nat.bits 3) 1).1 =
      [(Nat.bits 6,Nat.bits 1,Nat.bits 2)] ∧
    (markedDigitRun half (fun _ => true) 6 (Nat.bits 7) 1).2.2 = 5 ∧
    markedDigitRun half (fun _ => false) 3 (Nat.bits 4) 0 = ([],Nat.bits 4,0) := by
  decide +kernel

end Nullivance.Recognition
