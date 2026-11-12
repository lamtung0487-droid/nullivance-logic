import Nullivance.RecognitionMarkedDigits

namespace Nullivance.Recognition

/-- Promise decoder; count actual digit-head reads, not empty-list tests.
No clock, input mark, allowance, or numerator is read. -/
def readContactDigits (row : ContactDigitRow) : Bool × ℕ :=
  match row.2.2 with
  | [] => (false,0)
  | true :: _ => (true,1)
  | false :: [] => (false,1)
  | false :: y :: _ => (!y,2)

theorem readContactDigits_bound (row : ContactDigitRow) : (readContactDigits row).2 ≤ 2 := by
  unfold readContactDigits
  split <;> norm_num

theorem readContactDigits_exact (bits : ℕ → Bool) (i : ℕ) :
    (readContactDigits (contactObservationDigits bits i)).1 = bits i := by
  rw [← markedDigitRow_exact]
  rw [allowanceInc_bits]
  cases hb : bits i with
  | false => rfl
  | true =>
    let s := i+1
    change (readContactDigits (false :: s.bits,selectCoordinateDigits _ true
      s.bits (s+1).bits (false :: s.bits))).1 = true
    by_cases h : s%2 = 0
    · have h0 : s.bits = false :: (s/2).bits := by
        conv_lhs => rw [show s = 2*(s/2) by omega]
        exact Nat.bit0_bits _ (by dsimp [s] at *; omega)
      have h1 : (s+1).bits = true :: (s/2).bits := by
        rw [show s+1 = 2*(s/2)+1 by omega,Nat.bit1_bits]
      simp [readContactDigits,selectCoordinateDigits,h0,h1]
    · have h1 : s.bits = true :: (s/2).bits := by
        conv_lhs => rw [show s = 2*(s/2)+1 by omega]
        exact Nat.bit1_bits _
      have h0 : (s+1).bits = false :: ((s+1)/2).bits := by
        conv_lhs => rw [show s+1 = 2*((s+1)/2) by omega]
        exact Nat.bit0_bits _ (by omega)
      simp [readContactDigits,selectCoordinateDigits,h1,h0]

theorem readContactDigits_floor (bits : ℕ → Bool) (i : ℕ) :
    (readContactDigits (contactObservationDigits bits i)).1 = true ↔
      intensityFloor (bitContact bits i) = 1/2 := by
  rw [readContactDigits_exact,bitContact_floor]

/-- Stop at the first reported contact; charge only digit reads of visited rows. -/
def scanContactDigits : List ContactDigitRow → Option ℕ × ℕ
  | [] => (none,0)
  | x :: xs =>
    let h := readContactDigits x
    if h.1 then (some 0,h.2) else
      let t := scanContactDigits xs
      (t.1.map Nat.succ,h.2+t.2)

theorem scanContactDigits_bound (xs : List ContactDigitRow) :
    (scanContactDigits xs).2 ≤ 2*xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h := readContactDigits_bound x
    simp only [scanContactDigits,List.length_cons]
    split <;> dsimp only <;> omega

theorem scanContactDigits_exact (bits : ℕ → Bool) (c t : ℕ) :
    (scanContactDigits ((List.range' c t).map (contactObservationDigits bits))).1 =
      (observedContactGenerator (bitContact bits) (1/2)).scan c t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have hm : (observedContactGenerator (bitContact bits) (1/2)).mark c = bits c := by
      change decide (_ = _) = _
      simp only [bitContact_floor]
      cases bits c <;> rfl
    simp only [List.range'_succ,List.map_cons,scanContactDigits,readContactDigits_exact,
      ContactGenerator.scan,hm]
    have hs : (observedContactGenerator (bitContact bits) (1/2)).step c = c+1 := rfl
    rw [hs]
    cases bits c <;> simp [ih]

theorem generatedDigitScan (bits : ℕ → Bool) (t : ℕ) :
    let rows := (markedDigitRun (Nat.bits 1,Nat.bits 2) bits 0 (Nat.bits 1) t).1
    (scanContactDigits rows).1 = scanObservedContact (bitContact bits) (1/2) t ∧
    (scanContactDigits rows).2 ≤ 2*t := by
  dsimp only
  rw [show Nat.bits 1 = (0+1:ℕ).bits by rfl,markedDigitRun_observations]
  refine ⟨scanContactDigits_exact bits 0 t,?_⟩
  simpa using (scanContactDigits_bound ((List.range' 0 t).map (contactObservationDigits bits)))

theorem digitScan_allFalse_cost (c t : ℕ) :
    (scanContactDigits ((List.range' c t).map (contactObservationDigits (fun _ => false)))).2
      = 2*t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [List.range'_succ,List.map_cons,scanContactDigits]
    have h : readContactDigits (contactObservationDigits (fun _ => false) c) = (false,2) := by
      rw [← markedDigitRow_exact]; rfl
    rw [h]
    simp [ih,Nat.mul_succ,Nat.add_comm]

/-- Even at a known single clock, the least significant denominator digit
alone cannot distinguish both marks. This does not rule out other features. -/
theorem lowDigitAloneInsufficient :
    ¬ ∃ f : Bool → Bool, ∀ bits : ℕ → Bool,
      f (contactObservationDigits bits 1).2.2.headI = bits 1 := by
  rintro ⟨f,h⟩
  have a := h (fun _ => false)
  have b := h (fun _ => true)
  have ha : (contactObservationDigits (fun _ => false) 1).2.2.headI = false := by decide +kernel
  have hb : (contactObservationDigits (fun _ => true) 1).2.2.headI = false := by decide +kernel
  rw [ha] at a
  rw [hb] at b
  simp_all

theorem digitTest_outside_contract :
    let obs : ProbeObservation := (1/4,((1/3,0),(0,0)))
    (readContactDigits (obs.1.den.bits,obs.2.1.1.num.natAbs.bits,obs.2.1.1.den.bits)).1 = true ∧
      intensityFloor obs ≠ 1/2 := by decide +kernel

end Nullivance.Recognition
