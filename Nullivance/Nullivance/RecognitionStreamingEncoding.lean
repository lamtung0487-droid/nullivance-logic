import Nullivance.RecognitionSymbolicLasso

namespace Nullivance.Recognition
open Generative Continuous

/-- Generate one rational observation from the retained concrete state and
current clock, then test contact at 1/2. Counts: sample/test stages and concrete
transitions. Each failed stage also increments the clock once, even at exhaustion.
A stage includes one mark read, encoding, and rational contact test; their
internal bit costs are not assigned unit time by this counter. -/
def streamEncodedScanCounted {S : Type} (g : ContactGenerator S) (x : S) (clock : ℕ) :
    ℕ → Option ℕ × ℕ × ℕ
  | 0 => (none,0,0)
  | fuel+1 =>
    let sample := bitContact (fun _ => g.mark x) clock
    if intensityFloor sample = 1/2 then (some 0,1,0) else
      let tail := streamEncodedScanCounted g (g.step x) (clock+1) fuel
      (tail.1.map Nat.succ,tail.2.1+1,tail.2.2+1)

/-- At a synchronized state/index, the adapter generates the exact original
rational observation, not just a bit with the same contact verdict. -/
theorem streamEncoded_sample_value {S : Type} (g : ContactGenerator S) (x : S) (n : ℕ) :
    bitContact (fun _ => g.mark (g.state x n)) n =
      bitContact (fun i => g.mark (g.state x i)) n := rfl

/-- Equality is proved from the actual instrumented recursion, including its
failed branches, rather than assigning costs after proving output equivalence. -/
theorem streamEncodedScan_eq_counted {S : Type} (g : ContactGenerator S)
    (x : S) (clock fuel : ℕ) :
    streamEncodedScanCounted g x clock fuel = scanGeneratorCounted g x fuel := by
  induction fuel generalizing x clock with
  | zero => rfl
  | succ fuel ih =>
    simp only [streamEncodedScanCounted,scanGeneratorCounted,bitContact_floor]
    split
    · rfl
    · rw [ih]

theorem streamEncodedScan_exact {S : Type} (g : ContactGenerator S)
    (x : S) (clock fuel : ℕ) :
    (streamEncodedScanCounted g x clock fuel).1 = g.scan x fuel ∧
    (streamEncodedScanCounted g x clock fuel).2 =
      match g.scan x fuel with | none => (fuel,fuel) | some k => (k+1,k) := by
  rw [streamEncodedScan_eq_counted]
  exact scanGeneratorCounted_exact g x fuel

/-- The stateful stream scanner agrees with the original random-access stream
interface; the latter recomputes g.state from the start in each stream definition. -/
theorem generator_scan_encoded {S : Type} (g : ContactGenerator S) (x : S) (fuel : ℕ) :
    g.scan x fuel = scanObservedContact
      (bitContact (fun i => g.mark (g.state x i))) (1/2) fuel := by
  cases hg : g.scan x fuel with
  | none =>
    symm
    rw [scanObservedContact_none]
    simpa only [bitContact_floor] using (generator_scan_none g x fuel).mp hg
  | some k =>
    symm
    rw [scanObservedContact_some]
    obtain ⟨hk,hit,prior⟩ := (generator_scan_some g x fuel k).mp hg
    refine ⟨hk,(bitContact_floor (fun i => g.mark (g.state x i)) k).mpr hit,?_⟩
    intro i hi hc
    have bad := (bitContact_floor (fun j => g.mark (g.state x j)) i).mp hc
    rw [prior i hi] at bad
    cases bad

theorem streamEncodedScan_observation {S : Type} (g : ContactGenerator S)
    (x : S) (fuel : ℕ) :
    (streamEncodedScanCounted g x 0 fuel).1 =
      scanObservedContact (bitContact (fun i => g.mark (g.state x i))) (1/2) fuel :=
  (streamEncodedScan_exact g x 0 fuel).1.trans (generator_scan_encoded g x fuel)

/-- Clock-independent results and counts are specific to this 1/2 encoding,
not a general property of time-dependent sensors. -/
theorem streamEncodedScan_clock_irrelevant {S : Type} (g : ContactGenerator S)
    (x : S) (m n fuel : ℕ) :
    streamEncodedScanCounted g x m fuel = streamEncodedScanCounted g x n fuel := by
  rw [streamEncodedScan_eq_counted,streamEncodedScan_eq_counted]

theorem streamEncodedScan_bound {S : Type} (g : ContactGenerator S)
    (x : S) (clock fuel : ℕ) :
    (streamEncodedScanCounted g x clock fuel).2.1 ≤ fuel ∧
    (streamEncodedScanCounted g x clock fuel).2.2 ≤ fuel := by
  rw [(streamEncodedScan_exact g x clock fuel).2]
  cases hg : g.scan x fuel with
  | none => exact ⟨le_rfl,le_rfl⟩
  | some k =>
    have hk := ((generator_scan_some ..).mp hg).1
    dsimp only; constructor <;> omega

/-- Counters now include the concrete generator traversal in the sample adapter:
abstract steps, abstract equalities, generated sample/test stages, concrete steps.
The last count also equals clock increments in this implementation. -/
def streamEncodedPipelineCounted {S T : Type} [DecidableEq T]
    (g : ContactGenerator S) (h : ContactGenerator T) (B : ℕ) :
    Option (Option ℕ) × ℕ × ℕ × ℕ × ℕ :=
  let d := discoverOrbitLassoCounted h B
  match d.1 with
  | none => (none,d.2.1,d.2.2,0,0)
  | some _ =>
    let c := streamEncodedScanCounted g g.start 0 B
    (some c.1,d.2.1,d.2.2,c.2.1,c.2.2)

theorem streamEncodedPipeline_result {S T : Type} [DecidableEq T]
    (g : ContactGenerator S) (h : ContactGenerator T) (B : ℕ) :
    (streamEncodedPipelineCounted g h B).1 =
      (abstractContactCounted h B (bitContact (fun i => g.mark (g.state g.start i))) (1/2)).1 := by
  cases hd : (discoverOrbitLassoCounted h B).1 with
  | none => simp only [streamEncodedPipelineCounted,abstractContactCounted,hd]
  | some a =>
    simp only [streamEncodedPipelineCounted,abstractContactCounted,hd]
    rw [streamEncodedScan_observation,(scanObservedContactCounted_exact ..).1]

theorem streamEncodedPipeline_bound {S T : Type} [DecidableEq T]
    (g : ContactGenerator S) (h : ContactGenerator T) (B : ℕ) :
    (streamEncodedPipelineCounted g h B).2.1 ≤ 2*B ∧
    (streamEncodedPipelineCounted g h B).2.2.1 ≤ B ∧
    (streamEncodedPipelineCounted g h B).2.2.2.1 ≤ B ∧
    (streamEncodedPipelineCounted g h B).2.2.2.2 ≤ B := by
  have hd := discoverOrbitLasso_cost_bound h B
  have hs := streamEncodedScan_bound g g.start 0 B
  cases hx : (discoverOrbitLassoCounted h B).1 <;>
    simp only [streamEncodedPipelineCounted,hx]
  · exact ⟨hd.1,hd.2,Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨hd.1,hd.2,hs.1,hs.2⟩

/-- The encoding discharges the observation contract. Only the independently
proved symbolic relation and finite abstract bound remain as premises. -/
theorem streamEncodedPipeline_finite_negative {S T : Type} [Fintype T] [DecidableEq T]
    (g : ContactGenerator S) (h : ContactGenerator T) (R : S → T → Prop)
    (hr : GeneratorRelationProof g h R) (B : ℕ) (hB : Fintype.card T ≤ B) :
    (streamEncodedPipelineCounted g h B).1 = some none ↔
      ¬ EventuallyHalfReady (bitContact (fun i => g.mark (g.state g.start i))) := by
  rw [streamEncodedPipeline_result]
  have hm : ∀ i, g.mark (g.state g.start i) = true ↔
      intensityFloor (bitContact (fun j => g.mark (g.state g.start j)) i) = 1/2 := by
    intro i
    exact (bitContact_floor (fun j => g.mark (g.state g.start j)) i).symm
  rw [symbolicLasso_finite_negative g h R hr B hB _ (1/2) hm]
  simp only [bitContact_floor,bitContact_eventual]

theorem streamEncodedScan_regression :
    let g : ContactGenerator ℕ := ⟨0,Nat.succ,fun n => decide (n = 2)⟩
    streamEncodedScanCounted g 0 0 0 = (none,0,0) ∧
    streamEncodedScanCounted g 0 0 2 = (none,2,2) ∧
    streamEncodedScanCounted g 0 0 3 = (some 2,3,2) ∧
    streamEncodedScanCounted g 2 17 1 = (some 0,1,0) := by decide +kernel

theorem streamEncodedPipeline_regression :
    streamEncodedPipelineCounted (latePeriodicCounter 1).machine
      (latePeriodicCounter 1).quotient 2 = (some (some 1),2,1,2,1) ∧
    streamEncodedPipelineCounted (latePeriodicCounter 1).machine
      (latePeriodicCounter 1).quotient 0 = (none,0,0,0,0) := by decide +kernel

end Nullivance.Recognition
