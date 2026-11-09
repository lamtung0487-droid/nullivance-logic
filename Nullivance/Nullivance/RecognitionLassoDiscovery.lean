import Nullivance.RecognitionLassoCertificate
import Nullivance.RecognitionGeneratorCertificate

namespace Nullivance.Recognition
open Generative Continuous

/-- Replace only the mark operation with whole-state equality to a target. -/
def orbitReturnGenerator {S : Type} [DecidableEq S] (g : ContactGenerator S) (target : S) :
    ContactGenerator S := {g with mark := fun x => decide (x = target)}

theorem orbitReturn_state {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (target x : S) (n : ℕ) :
    (orbitReturnGenerator g target).state x n = g.state x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg g.step ih

/-- Compute state(B) once, then scan states 0,...,B-1 for its first occurrence.
Return its index a, encoding the lasso (a,B-a). Counts: transitions, equalities.
Failure means no return to this endpoint was found, not absence of contact. -/
def discoverOrbitLassoCounted {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) : Option ℕ × ℕ × ℕ :=
  let target := advanceOrbitCounted g g.start B
  let result := scanGeneratorCounted (orbitReturnGenerator g target.1) g.start B
  (result.1,target.2+result.2.2,result.2.1)

def discoverOrbitLasso {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) : Option ℕ := (discoverOrbitLassoCounted g B).1

theorem discoverOrbitLasso_eq_scan {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) :
    discoverOrbitLasso g B =
      (orbitReturnGenerator g (g.state g.start B)).scan g.start B := by
  simp only [discoverOrbitLasso,discoverOrbitLassoCounted,advanceOrbitCounted_exact]
  exact (scanGeneratorCounted_exact ..).1

theorem discoverOrbitLasso_some {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B a : ℕ) :
    discoverOrbitLasso g B = some a ↔ a < B ∧
      g.state g.start a = g.state g.start B ∧
      ∀ j < a, g.state g.start j ≠ g.state g.start B := by
  rw [discoverOrbitLasso_eq_scan,generator_scan_some]
  simp only [orbitReturn_state]
  simp only [orbitReturnGenerator,decide_eq_true_eq,decide_eq_false_iff_not]

theorem discoverOrbitLasso_none {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) :
    discoverOrbitLasso g B = none ↔ ¬ ∃ a < B, g.state g.start a = g.state g.start B := by
  rw [discoverOrbitLasso_eq_scan,generator_scan_none]
  simp only [orbitReturn_state]
  simp only [orbitReturnGenerator,decide_eq_true_eq]

theorem discoveredLasso_accepted {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B a : ℕ) (ha : discoverOrbitLasso g B = some a) :
    a+(B-a) = B ∧ checkOrbitLasso g a (B-a) = true := by
  obtain ⟨hlt,he,_⟩ := (discoverOrbitLasso_some ..).mp ha
  have hb : a+(B-a) = B := by omega
  refine ⟨hb,(checkOrbitLasso_spec ..).mpr ⟨by omega,?_⟩⟩
  rw [hb]; exact he.symm

/-- Any previously justified loop guarantees discovery for every sufficiently
large budget, even when the ambient state type is infinite. -/
theorem discoverOrbitLasso_complete_of_lasso {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (a p B : ℕ) (hc : checkOrbitLasso g a p = true)
    (hB : a+p ≤ B) : ∃ j, discoverOrbitLasso g B = some j := by
  have hp := ((checkOrbitLasso_spec ..).mp hc).1
  have he := checkedLasso_tail g a p hc (B-(a+p))
  have hb : a+p+(B-(a+p)) = B := by omega
  rw [hb] at he
  cases hr : discoverOrbitLasso g B with
  | some j => exact ⟨j,rfl⟩
  | none =>
    exact False.elim ((discoverOrbitLasso_none ..).mp hr
      ⟨a+(B-(a+p)),by omega,he.symm⟩)

theorem discoverOrbitLasso_exists_iff {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) :
    (∃ j, discoverOrbitLasso g B = some j) ↔
      ∃ a p, a+p ≤ B ∧ checkOrbitLasso g a p = true := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨hB,hc⟩ := discoveredLasso_accepted g B a ha
    exact ⟨a,B-a,le_of_eq hB,hc⟩
  · rintro ⟨a,p,hB,hc⟩
    exact discoverOrbitLasso_complete_of_lasso g a p B hc hB

/-- No carrier enumeration occurs at runtime. Finiteness justifies the supplied
bound; the algorithm's input is the natural budget, not a Fintype dictionary. -/
theorem discoverOrbitLasso_finite_complete {S : Type} [Fintype S] [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) (hB : Fintype.card S ≤ B) :
    ∃ a, discoverOrbitLasso g B = some a := by
  obtain ⟨a,ha,he⟩ := generator_orbit_coverage g g.start B
  cases hr : discoverOrbitLasso g B with
  | some j => exact ⟨j,rfl⟩
  | none => exact False.elim ((discoverOrbitLasso_none ..).mp hr ⟨a,by omega,he⟩)

theorem discoverOrbitLasso_cost_exact {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) :
    (discoverOrbitLassoCounted g B).2 =
      match discoverOrbitLasso g B with
      | none => (B+B,B)
      | some a => (B+a,a+1) := by
  rw [discoverOrbitLasso_eq_scan]
  unfold discoverOrbitLassoCounted
  rw [advanceOrbitCounted_exact]
  have hc := (scanGeneratorCounted_exact
    (orbitReturnGenerator g (g.state g.start B)) g.start B).2
  dsimp only
  rw [hc]
  cases (orbitReturnGenerator g (g.state g.start B)).scan g.start B <;> rfl

theorem discoverOrbitLasso_cost_bound {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) :
    (discoverOrbitLassoCounted g B).2.1 ≤ 2*B ∧
    (discoverOrbitLassoCounted g B).2.2 ≤ B := by
  rw [discoverOrbitLasso_cost_exact]
  cases hr : discoverOrbitLasso g B with
  | none => dsimp only; omega
  | some a =>
    have ha := ((discoverOrbitLasso_some ..).mp hr).1
    dsimp only; constructor <;> omega

/-- Outer none means discovery failure. It is not a permanent-negative verdict. -/
def discoverAndScanContact {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) (r : ProbeStream) (τ : ℚ) : Option (Option ℕ) :=
  match discoverOrbitLasso g B with
  | none => none
  | some _ => some (scanObservedContact r τ B)

theorem discoverAndScanContact_negative {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) (r : ProbeStream) (τ : ℚ)
    (hmodel : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    discoverAndScanContact g B r τ = some none ↔
      (∃ a, discoverOrbitLasso g B = some a) ∧ ¬ ∃ n, intensityFloor (r n) = τ := by
  cases hr : discoverOrbitLasso g B with
  | none => simp [discoverAndScanContact,hr]
  | some a =>
    obtain ⟨hB,hc⟩ := discoveredLasso_accepted g B a hr
    have he := checkedLasso_observation_decision g a (B-a) hc r τ hmodel
    rw [hB] at he
    simpa [discoverAndScanContact,hr] using he

theorem discoverAndScanContact_finite_negative {S : Type} [Fintype S] [DecidableEq S]
    (g : ContactGenerator S) (B : ℕ) (hB : Fintype.card S ≤ B)
    (r : ProbeStream) (τ : ℚ)
    (hmodel : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    discoverAndScanContact g B r τ = some none ↔ ¬ ∃ n, intensityFloor (r n) = τ := by
  rw [discoverAndScanContact_negative g B r τ hmodel]
  exact and_iff_right (discoverOrbitLasso_finite_complete g B hB)

/-- A returned certificate also discharges the cutoff premise at the canonical
alpha/Theta recognition boundary. The state-fitting contract remains explicit. -/
theorem discoveredLasso_boundary {S : Type} [DecidableEq S]
    (g : ContactGenerator S) (B a : ℕ) (ha : discoverOrbitLasso g B = some a)
    (r : ProbeStream) (s : GenState scalarProbeFrame) (hs : StreamFits r s)
    (τ : ℚ) (ht : 0 < τ) (he : max s.pos.α s.neg.α = (τ : ℝ))
    (hmodel : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    discoverAndScanContact g B r τ = some none ↔
      ¬ ∃ fuel n, findResolvedPrefix r [τ] 0 fuel = some n := by
  obtain ⟨hB,hc⟩ := discoveredLasso_accepted g B a ha
  have h := checkedLasso_boundary g a (B-a) hc r s hs τ ht he hmodel
  rw [hB] at h
  simpa [discoverAndScanContact,ha] using h

theorem lasso_discovery_regression :
    let g : ContactGenerator ℕ := ⟨0,fun n => min (n+1) 2,fun n => decide (n = 2)⟩
    discoverOrbitLassoCounted g 0 = (none,0,0) ∧
    discoverOrbitLassoCounted g 2 = (none,4,2) ∧
    discoverOrbitLassoCounted g 3 = (some 2,5,3) ∧
    checkOrbitLasso g 2 1 = true ∧
    discoverOrbitLassoCounted (⟨0,id,fun _ => false⟩ : ContactGenerator ℕ) 1 =
      (some 0,1,1) := by decide +kernel

/-- Even constant marks on Nat do not make this state-loop search complete. -/
theorem lasso_discovery_infinite_failure (B : ℕ) :
    let g : ContactGenerator ℕ := ⟨0,Nat.succ,fun _ => false⟩
    discoverOrbitLassoCounted g B = (none,B+B,B) := by
  dsimp only
  let g : ContactGenerator ℕ := ⟨0,Nat.succ,fun _ => false⟩
  have hn : discoverOrbitLasso g B = none := by
    cases hr : discoverOrbitLasso g B with
    | none => rfl
    | some a =>
      have hc := (discoveredLasso_accepted g B a hr).2
      exact False.elim (lasso_infinite_limit.2 ⟨a,B-a,hc⟩)
  have hc := discoverOrbitLasso_cost_exact g B
  rw [hn] at hc
  exact Prod.ext hn hc

end Nullivance.Recognition
