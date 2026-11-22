import Nullivance.RecognitionCorrelatedFrame

open Nullivance.Recognition.CompatibleSet Nullivance.Recognition.CorrelatedFrame

#print axioms known_iff_forces
#print axioms forces_image_iff
#print axioms forces_box_iff
#print axioms box_sufficient
#print axioms lower_cut_exact_iff
#print axioms upper_cut_exact_iff
#print axioms lower_formula_exact_iff
#print axioms upper_formula_exact_iff
#print axioms balanced_image
#print axioms balanced_nonempty
#print axioms valuation_fits
#print axioms neither_corner_in_image
#print axioms balanced_forces_positive
#print axioms balanced_forces_negative
#print axioms positive_known
#print axioms box_misses_positive
#print axioms box_misses_negative

-- Infeasible evidence cannot certify, even though universal forcing alone is vacuous.
example : ¬ Forces (∅ : Set ℝ) (fun _ => True) := by simp [Forces]

-- Lower-cut exactness does not require attaining the infimum.
example : (∀ τ : ℝ, (∀ x ∈ Set.Ioo (0 : ℝ) (1/2), τ ≤ x) ↔ τ ≤ 0) ∧
    ¬ ∃ x ∈ Set.Ioo (0 : ℝ) (1/2), x = 0 := by
  constructor
  · apply (lower_cut_exact_iff _ id _).mpr
    simpa using (isGLB_Ioo (show (0 : ℝ) < 1/2 by norm_num))
  · simp

-- The supremum equals the upper endpoint but is never attained.
example : IsLUB (Set.Ioo (0 : ℝ) (1/2)) (1/2) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) (1/2), x < 1/2) ∧ ¬ ((1/2 : ℝ) < 1/2) := by
  exact ⟨isLUB_Ioo (by norm_num), fun _ hx => hx.2, lt_irrefl _⟩

-- Whole corners are not necessary for exactness of one coordinate's cuts.
example : ∀ τ : ℝ,
    (∀ p : ℝ × ℝ, p.1 = 0 ∧ p.2 = 1 ∨ p.1 = 1 ∧ p.2 = 0 → τ ≤ p.1) ↔ τ ≤ 0 := by
  intro τ
  constructor
  · intro h; exact h (0,1) (Or.inl ⟨rfl,rfl⟩)
  · intro h p hp
    rcases hp with ⟨he,_⟩ | ⟨he,_⟩ <;> rw [he] <;> linarith
