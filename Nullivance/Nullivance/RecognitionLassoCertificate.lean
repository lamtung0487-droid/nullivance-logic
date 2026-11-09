import Nullivance.RecognitionBoundedPeriodObservation

namespace Nullivance.Recognition
open Generative Continuous

private theorem orbit_add {S : Type} (g : ContactGenerator S) (x : S) (a b : ℕ) :
    g.state x (a+b) = g.state (g.state x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg g.step ih

/-- Count calls to the supplied transition function, not its internal cost. -/
def advanceOrbitCounted {S : Type} (g : ContactGenerator S) (x : S) : ℕ → S × ℕ
  | 0 => (x,0)
  | n+1 => let r := advanceOrbitCounted g x n; (g.step r.1,r.2+1)

theorem advanceOrbitCounted_exact {S : Type} (g : ContactGenerator S) (x : S) (n : ℕ) :
    advanceOrbitCounted g x n = (g.state x n,n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [advanceOrbitCounted,ih,ContactGenerator.state]

/-- An untrusted pair (tail length, positive loop length). Recompute the orbit;
compare whole states, not marks or digests. Zero period is rejected without work.
Counts are transition calls and one whole-state equality decision; arithmetic,
the period-zero guard and the internal cost of these operations are excluded. -/
def checkOrbitLassoCounted {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) : Bool × ℕ × ℕ :=
  if p = 0 then (false,0,0) else
    let left := advanceOrbitCounted g g.start a
    let right := advanceOrbitCounted g left.1 p
    (decide (right.1 = left.1),left.2+right.2,1)

def checkOrbitLasso {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) : Bool := (checkOrbitLassoCounted g a p).1

theorem checkOrbitLasso_spec {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) :
    checkOrbitLasso g a p = true ↔
      0 < p ∧ g.state g.start (a+p) = g.state g.start a := by
  by_cases hp : p = 0
  · simp [checkOrbitLasso,checkOrbitLassoCounted,hp]
  · simp [checkOrbitLasso,checkOrbitLassoCounted,hp,advanceOrbitCounted_exact,
      orbit_add,Nat.pos_of_ne_zero hp]

theorem checkOrbitLasso_cost {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) :
    (checkOrbitLassoCounted g a p).2 = if p = 0 then (0,0) else (a+p,1) := by
  by_cases hp : p = 0 <;>
    simp [checkOrbitLassoCounted,hp,advanceOrbitCounted_exact]

/-- Determinism turns one checked state recurrence into every later recurrence.
No finiteness hypothesis on the state type is needed. -/
theorem checkedLasso_tail {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) (hc : checkOrbitLasso g a p = true) (n : ℕ) :
    g.state g.start (a+p+n) = g.state g.start (a+n) := by
  have he := ((checkOrbitLasso_spec ..).mp hc).2
  rw [orbit_add g g.start (a+p) n,he,← orbit_add]

theorem checkedLasso_cutoff {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) (hc : checkOrbitLasso g a p = true) :
    (∃ n, g.mark (g.state g.start n) = true) ↔
      ∃ n < a+p, g.mark (g.state g.start n) = true := by
  constructor
  · intro hex
    have hp := ((checkOrbitLasso_spec ..).mp hc).1
    have hm := Nat.find_spec hex
    refine ⟨Nat.find hex,?_,hm⟩
    by_contra! hlarge
    have he := checkedLasso_tail g a p hc (Nat.find hex - (a+p))
    have hh : a+p+(Nat.find hex-(a+p)) = Nat.find hex := by omega
    rw [hh] at he
    have hprev : g.mark (g.state g.start (a+(Nat.find hex-(a+p)))) = true := he ▸ hm
    have hmin := Nat.find_min' hex hprev
    omega
  · rintro ⟨n,_,hn⟩; exact ⟨n,hn⟩

/-- A checked generator lasso plus an independently proved observation contract
allows a permanent negative. It does not validate that contract from samples. -/
theorem checkedLasso_observation_decision {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) (hc : checkOrbitLasso g a p = true)
    (r : ProbeStream) (τ : ℚ)
    (hmodel : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    scanObservedContact r τ (a+p) = none ↔ ¬ ∃ n, intensityFloor (r n) = τ := by
  rw [scanObservedContact_none]
  apply not_congr
  have he := checkedLasso_cutoff g a p hc
  simpa only [hmodel] using he.symm

theorem checkedLasso_boundary {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) (hc : checkOrbitLasso g a p = true)
    (r : ProbeStream) (s : GenState scalarProbeFrame) (hs : StreamFits r s)
    (τ : ℚ) (ht : 0 < τ) (he : max s.pos.α s.neg.α = (τ : ℝ))
    (hmodel : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    scanObservedContact r τ (a+p) = none ↔
      ¬ ∃ fuel n, findResolvedPrefix r [τ] 0 fuel = some n := by
  rw [checkedLasso_observation_decision g a p hc r τ hmodel]
  apply not_congr
  constructor
  · rintro ⟨i,hi⟩
    have ready := (boundary_prefix_iff_index r s hs τ ht he (i+1)).mpr ⟨i,by omega,hi⟩
    obtain ⟨n,hn,_⟩ := findResolvedPrefix_complete r [τ] 0 (i+2) (i+1)
      (by omega) (by omega) ready
    exact ⟨_,_,hn⟩
  · rintro ⟨fuel,n,hn⟩
    have ready := ((findResolvedPrefix_some_iff ..).mp hn).2.2.1
    obtain ⟨i,_,hi⟩ := (boundary_prefix_iff_index r s hs τ ht he n).mp ready
    exact ⟨i,hi⟩

/-- A concrete rational stream realizes the generator contract, without an
additional all-index oracle assumption. Arbitrary physical sensors are not covered. -/
theorem checkedLasso_encoded_decision {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) (hc : checkOrbitLasso g a p = true) :
    scanObservedContact (bitContact (fun n => g.mark (g.state g.start n))) (1/2) (a+p)
      = none ↔ ¬ EventuallyHalfReady (bitContact (fun n => g.mark (g.state g.start n))) := by
  rw [checkedLasso_observation_decision g a p hc _ (1/2)]
  · simp only [bitContact_floor,bitContact_eventual]
  · intro i; exact (bitContact_floor (fun n => g.mark (g.state g.start n)) i).symm

/-- Outer none is a rejected certificate, not a permanent negative. Inner none
is exhaustion after an accepted certificate; its interpretation needs hmodel. -/
def checkAndScanContact {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) (r : ProbeStream) (τ : ℚ) : Option (Option ℕ) :=
  if checkOrbitLasso g a p then some (scanObservedContact r τ (a+p)) else none

theorem checkAndScanContact_negative {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p : ℕ) (r : ProbeStream) (τ : ℚ)
    (hmodel : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    checkAndScanContact g a p r τ = some none ↔
      checkOrbitLasso g a p = true ∧ ¬ ∃ n, intensityFloor (r n) = τ := by
  by_cases hc : checkOrbitLasso g a p = true
  · simpa [checkAndScanContact,hc] using
      checkedLasso_observation_decision g a p hc r τ hmodel
  · simp [checkAndScanContact,hc]

/-- Periodic marks do not guarantee a concrete-state lasso on an infinite type. -/
theorem lasso_infinite_limit :
    let g : ContactGenerator ℕ := ⟨0,Nat.succ,fun _ => false⟩
    (∀ n, g.mark (g.state g.start n) = false) ∧
      ¬ ∃ a p, checkOrbitLasso g a p = true := by
  dsimp only
  refine ⟨fun _ => rfl,?_⟩
  rintro ⟨a,p,hc⟩
  have st (n : ℕ) :
      (⟨0,Nat.succ,fun _ => false⟩ : ContactGenerator ℕ).state 0 n = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  obtain ⟨hp,he⟩ := (checkOrbitLasso_spec ..).mp hc
  change (⟨0,Nat.succ,fun _ => false⟩ : ContactGenerator ℕ).state 0 (a+p) =
    (⟨0,Nat.succ,fun _ => false⟩ : ContactGenerator ℕ).state 0 a at he
  simp only [st] at he
  omega

/-- The transient portion cannot be dropped: the sole contact can precede the loop. -/
theorem lasso_transient_regression :
    let g : ContactGenerator ℕ := ⟨0,fun _ => 1,fun n => decide (n = 0)⟩
    checkOrbitLasso g 1 1 = true ∧ g.scan g.start 2 = some 0 ∧ g.scan 1 1 = none ∧
      checkOrbitLassoCounted g 1 1 = (true,2,1) ∧
      checkOrbitLassoCounted g 1 0 = (false,0,0) := by decide +kernel

/-- Matching marks do not validate a loop: the next state can expose contact. -/
theorem lasso_forged_regression :
    let g : ContactGenerator ℕ := ⟨0,Nat.succ,fun n => decide (n = 2)⟩
    g.mark 0 = g.mark 1 ∧ checkOrbitLasso g 0 1 = false ∧
      g.scan g.start 2 = none ∧ g.scan g.start 3 = some 2 := by decide +kernel

end Nullivance.Recognition
