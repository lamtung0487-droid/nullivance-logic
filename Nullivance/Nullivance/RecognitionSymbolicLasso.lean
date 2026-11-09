import Nullivance.RecognitionLassoDiscovery
import Nullivance.RecognitionSymbolicGeneratorRelation

namespace Nullivance.Recognition
open Generative Continuous

/-- Transfer a loop in a proved trace-equivalent model to marks, not to concrete
state equality. The relation is a Lean proof, not an inferred sample relation. -/
theorem symbolicLasso_mark_tail {S T : Type} [DecidableEq T]
    (g : ContactGenerator S) (h : ContactGenerator T) (R : S → T → Prop)
    (hr : GeneratorRelationProof g h R) (a p : ℕ)
    (hc : checkOrbitLasso h a p = true) (n : ℕ) :
    g.mark (g.state g.start (a+p+n)) = g.mark (g.state g.start (a+n)) := by
  rw [symbolicRelation_trace g h R hr, symbolicRelation_trace g h R hr,
    checkedLasso_tail h a p hc]

theorem symbolicLasso_cutoff {S T : Type} [DecidableEq T]
    (g : ContactGenerator S) (h : ContactGenerator T) (R : S → T → Prop)
    (hr : GeneratorRelationProof g h R) (a p : ℕ)
    (hc : checkOrbitLasso h a p = true) :
    (∃ n, g.mark (g.state g.start n) = true) ↔
      ∃ n < a+p, g.mark (g.state g.start n) = true := by
  simpa only [symbolicRelation_trace g h R hr] using checkedLasso_cutoff h a p hc

/-- The abstract contact contract is derived from the concrete one and the
existing symbolic proof. Neither is validated merely by finding a loop. -/
theorem symbolicLasso_contact_contract {S T : Type}
    (g : ContactGenerator S) (h : ContactGenerator T) (R : S → T → Prop)
    (hr : GeneratorRelationProof g h R) (r : ProbeStream) (τ : ℚ)
    (hm : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    ∀ i, h.mark (h.state h.start i) = true ↔ intensityFloor (r i) = τ := by
  intro i
  rw [← symbolicRelation_trace g h R hr i]
  exact hm i

/-- Execute discovery in the abstract model and then the actual observation
scanner. Counters are abstract transitions, abstract state equality decisions,
contact tests, and observation-index successor operations, in that order. -/
def abstractContactCounted {T : Type} [DecidableEq T]
    (h : ContactGenerator T) (B : ℕ) (r : ProbeStream) (τ : ℚ) :
    Option (Option ℕ) × ℕ × ℕ × ℕ × ℕ :=
  let d := discoverOrbitLassoCounted h B
  match d.1 with
  | none => (none,d.2.1,d.2.2,0,0)
  | some _ =>
    let c := scanObservedContactCounted r τ B
    (some c.1,d.2.1,d.2.2,c.2.1,c.2.2)

theorem abstractContactCounted_result {T : Type} [DecidableEq T]
    (h : ContactGenerator T) (B : ℕ) (r : ProbeStream) (τ : ℚ) :
    (abstractContactCounted h B r τ).1 = discoverAndScanContact h B r τ := by
  unfold abstractContactCounted discoverAndScanContact
  change (match discoverOrbitLasso h B with
    | none => (none,(discoverOrbitLassoCounted h B).2.1,
        (discoverOrbitLassoCounted h B).2.2,0,0)
    | some _ => (some (scanObservedContactCounted r τ B).1,
        (discoverOrbitLassoCounted h B).2.1,(discoverOrbitLassoCounted h B).2.2,
        (scanObservedContactCounted r τ B).2.1,
        (scanObservedContactCounted r τ B).2.2)).1 = _
  cases discoverOrbitLasso h B <;> simp [(scanObservedContactCounted_exact r τ B).1]

/-- This is a bound for the instrumented pipeline, not cost transfer along
semantic trace equivalence. Work inside samples, steps and equality is excluded. -/
theorem abstractContactCounted_bound {T : Type} [DecidableEq T]
    (h : ContactGenerator T) (B : ℕ) (r : ProbeStream) (τ : ℚ) :
    (abstractContactCounted h B r τ).2.1 ≤ 2*B ∧
    (abstractContactCounted h B r τ).2.2.1 ≤ B ∧
    (abstractContactCounted h B r τ).2.2.2.1 ≤ B ∧
    (abstractContactCounted h B r τ).2.2.2.2 ≤ B := by
  have hd := discoverOrbitLasso_cost_bound h B
  have hs := scanObservedContactCounted_bound r τ B
  cases hx : (discoverOrbitLassoCounted h B).1 <;>
    simp only [abstractContactCounted,hx]
  · exact ⟨hd.1,hd.2,Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨hd.1,hd.2,hs.1,hs.2⟩

theorem symbolicLasso_pipeline_negative {S T : Type} [DecidableEq T]
    (g : ContactGenerator S) (h : ContactGenerator T) (R : S → T → Prop)
    (hr : GeneratorRelationProof g h R) (B : ℕ) (r : ProbeStream) (τ : ℚ)
    (hm : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    (abstractContactCounted h B r τ).1 = some none ↔
      (∃ a, discoverOrbitLasso h B = some a) ∧ ¬ ∃ n, intensityFloor (r n) = τ := by
  rw [abstractContactCounted_result]
  exact discoverAndScanContact_negative h B r τ
    (symbolicLasso_contact_contract g h R hr r τ hm)

/-- A finite *abstract* carrier suffices. No equality or finite enumeration
is required on the concrete carrier S. -/
theorem symbolicLasso_finite_negative {S T : Type} [Fintype T] [DecidableEq T]
    (g : ContactGenerator S) (h : ContactGenerator T) (R : S → T → Prop)
    (hr : GeneratorRelationProof g h R) (B : ℕ) (hB : Fintype.card T ≤ B)
    (r : ProbeStream) (τ : ℚ)
    (hm : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    (abstractContactCounted h B r τ).1 = some none ↔ ¬ ∃ n, intensityFloor (r n) = τ := by
  rw [abstractContactCounted_result]
  exact discoverAndScanContact_finite_negative h B hB r τ
    (symbolicLasso_contact_contract g h R hr r τ hm)

theorem symbolicLasso_pipeline_boundary {S T : Type} [DecidableEq T]
    (g : ContactGenerator S) (h : ContactGenerator T) (R : S → T → Prop)
    (hr : GeneratorRelationProof g h R) (B a : ℕ) (ha : discoverOrbitLasso h B = some a)
    (r : ProbeStream) (s : GenState scalarProbeFrame) (hs : StreamFits r s)
    (τ : ℚ) (ht : 0 < τ) (he : max s.pos.α s.neg.α = (τ : ℝ))
    (hm : ∀ i, g.mark (g.state g.start i) = true ↔ intensityFloor (r i) = τ) :
    (abstractContactCounted h B r τ).1 = some none ↔
      ¬ ∃ fuel n, findResolvedPrefix r [τ] 0 fuel = some n := by
  rw [abstractContactCounted_result]
  exact discoveredLasso_boundary h B a ha r s hs τ ht he
    (symbolicLasso_contact_contract g h R hr r τ hm)

/-- Concrete instantiation with the previously proved residue quotient, not a
new assumed abstraction. The rational stream is encoded from the concrete trace. -/
theorem residueSymbolicLasso_negative (g : ResidueCounter) (B : ℕ)
    (hB : g.periodPred+1 ≤ B) :
    (abstractContactCounted g.quotient B (periodicContactStream g) (1/2)).1 = some none ↔
      ¬ EventuallyHalfReady (periodicContactStream g) := by
  have hc : Fintype.card (Fin (g.periodPred+1)) ≤ B := by simpa using hB
  have hm : ∀ i, g.machine.mark (g.machine.state g.machine.start i) = true ↔
      intensityFloor (periodicContactStream g i) = 1/2 := by
    intro i
    exact (bitContact_floor (fun n => g.machine.mark (g.machine.state g.machine.start n)) i).symm
  rw [symbolicLasso_finite_negative g.machine g.quotient _
    (residueQuotient_relation g) B hc _ (1/2) hm]
  simp only [periodicContactStream,bitContact_floor,bitContact_eventual]

theorem symbolicLasso_alternating_regression :
    abstractContactCounted (latePeriodicCounter 1).quotient 2
      (periodicContactStream (latePeriodicCounter 1)) (1/2) =
        (some (some 1),2,1,2,1) := by decide +kernel

/-- A concrete infinite nonrepeating orbit is covered via a proved one-state
model. The relation obligations are discharged, not assumed in this example. -/
theorem symbolicLasso_strict_extension :
    let g : ContactGenerator ℕ := ⟨0,Nat.succ,fun _ => false⟩
    let h : ContactGenerator Unit := ⟨(),id,fun _ => false⟩
    GeneratorRelationProof g h (fun _ _ => True) ∧
      (¬ ∃ a p, checkOrbitLasso g a p = true) ∧
      checkOrbitLasso h 0 1 = true ∧
      abstractContactCounted h 1 (bitContact (fun _ => false)) (1/2) =
        (some none,1,1,1,1) := by
  dsimp only
  refine ⟨⟨True.intro,fun _ _ _ => rfl,fun _ _ _ => True.intro⟩,
    lasso_infinite_limit.2,?_,?_⟩ <;> decide +kernel

/-- Equal initial marks and a finite reference loop do not establish a symbolic
relation. A mismatching future mark makes the missing proof impossible. -/
theorem symbolicLasso_missing_relation :
    let g : ContactGenerator ℕ := ⟨0,Nat.succ,fun n => decide (n = 1)⟩
    let h : ContactGenerator Unit := ⟨(),id,fun _ => false⟩
    g.mark g.start = h.mark h.start ∧ checkOrbitLasso h 0 1 = true ∧
      ¬ ∃ R, GeneratorRelationProof g h R := by
  dsimp only
  refine ⟨rfl,by decide +kernel,?_⟩
  rintro ⟨R,hr⟩
  have bad := symbolicRelation_trace _ _ R hr 1
  change true = false at bad
  cases bad

end Nullivance.Recognition
