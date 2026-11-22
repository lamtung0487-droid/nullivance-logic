import Nullivance.RecognitionFormulaBox
import Nullivance.ReplayGroundBoundary

open Nullivance.Syntax Nullivance.Semantics Nullivance.Continuous
open Nullivance.Recognition.FormulaBox

#print axioms eval_mono
#print axioms lower_fits
#print axioms upper_fits
#print axioms fits_square
#print axioms certifies_iff
#print axioms failed_endpoint_witness
#print axioms certificate_sound
#print axioms refinement
#print axioms eval_map
#print axioms eval_tendsto
#print axioms eventually_certifies
#print axioms Nullivance.FiniteFO.ReplayGroundBoundary.admissible
#print axioms Nullivance.FiniteFO.ReplayGroundBoundary.replay_closes
#print axioms Nullivance.FiniteFO.ReplayGroundBoundary.ground_satisfiable
#print axioms Nullivance.FiniteFO.ReplayGroundBoundary.ground_not_closes
#print axioms Nullivance.FiniteFO.ReplayGroundBoundary.unrestricted_ground_soundness_refuted

def intervalBox (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (ho : l ≤ u) : Box where
  lower := fun _ => (l,0)
  upper := fun _ => (u,0)
  lower_mem := fun _ => ⟨⟨hl,le_trans ho hu⟩,by constructor <;> norm_num⟩
  upper_mem := fun _ => ⟨⟨le_trans hl ho,hu⟩,by constructor <;> norm_num⟩
  ordered := fun _ => ⟨ho,le_refl _⟩

-- Positive-width evidence can certify a positive sign at exact contact.
example : Certifies (intervalBox (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num))
    (1/2) .Tpos (.atom 0) := by
  rw [certifies_iff]; norm_num [Holds,endpoint,intervalBox,evalC]

-- A two-sided interval always leaves a below-threshold alternative.
example (ε : ℝ) (hp : 0 < ε) (hb : ε ≤ 1/2) :
    ¬ Certifies (intervalBox (1/2-ε) (1/2+ε) (by linarith) (by linarith) (by linarith))
      (1/2) .Tpos (.atom 0) := by
  rw [certifies_iff]; simp only [Holds,endpoint,intervalBox,evalC]; linarith

example : Certifies (intervalBox 0 (1/4) (by norm_num) (by norm_num) (by norm_num))
    (1/2) .Tneg (.atom 0) := by
  rw [certifies_iff]; norm_num [Holds,endpoint,intervalBox,evalC]

-- Negation swaps channels, not lower and upper evidence corners.
example : Certifies (intervalBox (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num))
    (1/2) .Fpos (.neg (.atom 0)) := by
  rw [certifies_iff]; norm_num [Holds,endpoint,intervalBox,evalC,neg2]

example : Certifies (intervalBox (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num))
    (1/2) .Fneg (.oplus (.atom 0) (.neg (.atom 0))) := by
  rw [certifies_iff]; norm_num [Holds,endpoint,intervalBox,evalC,neg2,oplus2]
