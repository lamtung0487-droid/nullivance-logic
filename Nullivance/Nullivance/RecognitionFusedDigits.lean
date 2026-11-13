import Nullivance.RecognitionDigitContactTest

namespace Nullivance.Recognition

structure FusedDigitsResult where
  hit : Option ℕ
  visits : ℕ
  built : ℕ
  reads : ℕ
  deriving DecidableEq, Repr

/-- Produce and test one row before deciding whether to generate its successor.
The reader receives the digit row, not the encoder's mark bit. -/
def fusedDigits (bits : ℕ → Bool) (c : ℕ) (seed : List Bool) :
    ℕ → FusedDigitsResult
  | 0 => ⟨none,0,0,0⟩
  | t+1 =>
    let next := allowanceInc seed
    let d := false :: seed
    let p := selectCoordinateDigits (Nat.bits 1,Nat.bits 2) (bits c) seed next.1 d
    let h := readContactDigits (d,p)
    if h.1 then ⟨some 0,1,1+next.2,h.2⟩ else
      let r := fusedDigits bits (c+1) next.1 t
      ⟨r.hit.map Nat.succ,r.visits+1,1+next.2+r.built,h.2+r.reads⟩

private def oneTest (bits : ℕ → Bool) (c : ℕ) (s : List Bool) :=
  readContactDigits (false :: s,selectCoordinateDigits (Nat.bits 1,Nat.bits 2)
    (bits c) s (allowanceInc s).1 (false :: s))

/-- Eager and fused readers do precisely the same reads; no claim yet about
the eager producer's work, which can be strictly larger. -/
theorem fusedDigits_eager (bits : ℕ → Bool) (c t : ℕ) (s : List Bool) :
    let f := fusedDigits bits c s t
    (f.hit,f.reads) = scanContactDigits
      (markedDigitRun (Nat.bits 1,Nat.bits 2) bits c s t).1 := by
  induction t generalizing c s with
  | zero => rfl
  | succ t ih =>
    have h := ih (c+1) (allowanceInc s).1
    dsimp only at h
    rw [fusedDigits,markedDigitRun,scanContactDigits]
    cases hb : (oneTest bits c s).1 <;>
      simp only [oneTest] at hb <;>
      simp only [hb,Bool.false_eq_true,ite_false,ite_true,← h]

def digitVisits (budget : ℕ) : Option ℕ → ℕ
  | none => budget
  | some k => k+1

/-- Exact number of rows reached and exact constructors charged on that
prefix; digit inspections are separately bounded for those same rows. -/
theorem fusedDigits_work (bits : ℕ → Bool) (c t : ℕ) (s : List Bool) :
    let f := fusedDigits bits c s t
    f.visits = digitVisits t f.hit ∧
    f.built = (allowanceDigitRun s f.visits).2.2 ∧ f.reads ≤ 2*f.visits := by
  induction t generalizing c s with
  | zero => exact ⟨rfl,rfl,Nat.le_refl 0⟩
  | succ t ih =>
    let r := fusedDigits bits (c+1) (allowanceInc s).1 t
    obtain ⟨hv,hb,hr⟩ := ih (c+1) (allowanceInc s).1
    change r.visits = digitVisits t r.hit at hv
    change r.built = (allowanceDigitRun (allowanceInc s).1 r.visits).2.2 at hb
    change r.reads ≤ 2*r.visits at hr
    have lim : (oneTest bits c s).2 ≤ 2 := readContactDigits_bound _
    rw [fusedDigits]
    cases hd : (oneTest bits c s).1 with
    | true =>
      unfold oneTest at hd
      simp only [hd,ite_true]
      exact ⟨rfl,by simp [allowanceDigitRun],lim⟩
    | false =>
      unfold oneTest at hd
      simp only [hd,Bool.false_eq_true,ite_false]
      change r.visits+1 = digitVisits (t+1) (r.hit.map Nat.succ) ∧
        1+(allowanceInc s).2+r.built = (allowanceDigitRun s (r.visits+1)).2.2 ∧
        (oneTest bits c s).2+r.reads ≤ 2*(r.visits+1)
      refine ⟨?_,?_,by omega⟩
      · rw [hv]; cases r.hit <;> rfl
      · simp [allowanceDigitRun,hb,Nat.add_assoc]

theorem fusedDigits_certified (bits : ℕ → Bool) (t : ℕ) :
    let f := fusedDigits bits 0 (Nat.bits 1) t
    f.hit = scanObservedContact (bitContact bits) (1/2) t ∧
    f.visits = digitVisits t f.hit ∧ f.built ≤ 3*f.visits ∧ f.reads ≤ 2*f.visits := by
  dsimp only
  have eq := congrArg Prod.fst (fusedDigits_eager bits 0 t (Nat.bits 1))
  have sem := (generatedDigitScan bits t).1
  obtain ⟨hv,hb,hr⟩ := fusedDigits_work bits 0 t (Nat.bits 1)
  refine ⟨eq.trans sem,hv,?_,hr⟩
  rw [hb]
  exact allowanceDigitRun_zero_bound _

/-- Both bounds can be attained in the same run; finite silence uses the
whole budget. This is not a permanent absence decision. -/
theorem fusedDigits_sharp (k : ℕ) :
    let t := 2^k-1
    let f := fusedDigits (fun _ => false) 0 (Nat.bits 1) t
    f.hit = none ∧ f.visits = t ∧ f.built = 3*t ∧ f.reads = 2*t := by
  let t := 2^k-1
  let bits : ℕ → Bool := fun _ => false
  let f := fusedDigits bits 0 (Nat.bits 1) t
  have hnone : scanObservedContact (bitContact bits) (1/2) t = none := by
    rw [scanObservedContact_none]
    rintro ⟨i,_,hi⟩
    exact Bool.noConfusion ((bitContact_floor bits i).mp hi)
  have hit : f.hit = none := (fusedDigits_certified bits t).1.trans hnone
  obtain ⟨hv,hb,_⟩ := fusedDigits_work bits 0 t (Nat.bits 1)
  change f.visits = digitVisits t f.hit at hv
  rw [hit] at hv
  change f.visits = t at hv
  change f.built = (allowanceDigitRun (Nat.bits 1) f.visits).2.2 at hb
  rw [hv] at hb
  have he := congrArg Prod.snd (fusedDigits_eager bits 0 t (Nat.bits 1))
  change f.reads = (scanContactDigits (markedDigitRun _ bits 0 (Nat.bits 1) t).1).2 at he
  rw [show Nat.bits 1 = (0+1:ℕ).bits by rfl,markedDigitRun_observations] at he
  exact ⟨hit,hv,hb.trans (allowanceDigitRun_sharp k),he.trans (digitScan_allFalse_cost 0 t)⟩

theorem fusedDigits_regression :
    fusedDigits (fun _ => true) 0 [true] 16 = ⟨some 0,1,3,1⟩ ∧
    (allowanceDigitRun [true] 16).2.2 > 3 ∧
    fusedDigits (fun i => decide (i=1)) 0 [true] 2 = ⟨some 1,2,5,4⟩ ∧
    fusedDigits (fun i => decide (i=1)) 0 [true] 1 = ⟨none,1,3,2⟩ ∧
    fusedDigits (fun _ => false) 6 (Nat.bits 7) 1 = ⟨none,1,5,2⟩ ∧
    fusedDigits (fun _ => true) 0 [true] 0 = ⟨none,0,0,0⟩ := by decide +kernel

end Nullivance.Recognition
