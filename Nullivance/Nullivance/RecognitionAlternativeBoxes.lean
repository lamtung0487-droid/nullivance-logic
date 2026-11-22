import Nullivance.RecognitionThresholdPatterns

namespace Nullivance.Recognition.AlternativeBoxes
open Nullivance.Syntax Nullivance.Semantics Nullivance.Continuous FormulaBox CompatibleSet ThresholdPatterns

/-- A row is ONE alternative. Coordinates may vary within that row; different
rows are not combined coordinate by coordinate. An empty family is infeasible. -/
def worlds {ι : Type*} (b : ι → Box) : Set Valuation := {v | ∃ i, Fits (b i) v}
def ends {ι : Type*} (b : ι → Box) : Set Valuation :=
  {v | ∃ i, v = (b i).lower ∨ v = (b i).upper}

theorem ends_mem {ι : Type*} (b : ι → Box) : ends b ⊆ worlds b := by
  rintro v ⟨i,h | h⟩ <;> subst v
  · exact ⟨i,lower_fits _⟩
  · exact ⟨i,upper_fits _⟩

theorem forcing_iff {ι : Type*} (b : ι → Box) (τ s φ) :
    Forces (worlds b) (fun v => Holds τ s (evalC v φ)) ↔
      Nonempty ι ∧ ∀ i, Holds τ s (evalC (endpoint (b i) s) φ) := by
  constructor
  · rintro ⟨⟨_,i,_⟩,hall⟩
    exact ⟨⟨i⟩,fun j => (certifies_iff ..).1 (fun v hv => hall v ⟨j,hv⟩)⟩
  · rintro ⟨⟨i⟩,hall⟩
    exact ⟨⟨_,i,lower_fits _⟩,fun v ⟨j,hv⟩ => (certifies_iff ..).2 (hall j) v hv⟩

/-- Endpoint rows are a lossless finite substitute for formula checking when
the row family is finite. They are not in general all the possible worlds. -/
theorem all_iff_ends {ι : Type*} (b : ι → Box) (τ s φ) :
    (∀ v ∈ worlds b, Holds τ s (evalC v φ)) ↔ ∀ v ∈ ends b, Holds τ s (evalC v φ) := by
  refine ⟨fun h v hv => h v (ends_mem _ hv),?_⟩
  rintro h v ⟨i,hi⟩
  apply (certifies_iff _ _ _ _).2 _ v hi
  apply h
  exact ⟨i,by cases s <;> simp [endpoint]⟩

theorem exact_iff_ends {ι : Type*} (b : ι → Box) (outer : Box) (τ A) :
    Exact τ A (worlds b) outer ↔ Exact τ A (ends b) outer := by
  simp only [Exact,all_iff_ends]

/-- At the lower pattern only the lower endpoint of the matching row need
be inspected; dually, at the upper pattern only its upper endpoint matters. -/
theorem exact_iff_row_patterns {ι : Type*} [Nonempty ι] (b : ι → Box) (outer : Box)
    (fit : ∀ v ∈ worlds b, Fits outer v) (τ A) :
    Exact τ A (worlds b) outer ↔
      (∃ i, Match τ A (b i).lower outer.lower) ∧
      (∃ j, Match τ A (b j).upper outer.upper) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have feasible : (worlds b).Nonempty := ⟨_,i₀,lower_fits _⟩
  rw [exact_iff_patterns feasible fit]
  constructor
  · rintro ⟨⟨v,⟨i,hv⟩,lo⟩,⟨w,⟨j,hw⟩,hi⟩⟩
    have below {x y : Valuation} (h : Below x y) (l : Lit) : val x l ≤ val y l :=
      (eval_mono _ _ h (literal l)).1
    refine ⟨⟨i,fun l hl => ⟨fun h => (lo l hl).1 (h.trans (below hv.1 l)),?_⟩⟩,
      ⟨j,fun l hl => ⟨?_,fun h => ((hi l hl).2 h).trans (below hw.2 l)⟩⟩⟩
    · exact fun h => h.trans (below (fit _ ⟨i,lower_fits _⟩).1 l)
    · exact fun h => h.trans (below (fit _ ⟨j,upper_fits _⟩).2 l)
  · rintro ⟨⟨i,lo⟩,⟨j,hi⟩⟩
    exact ⟨⟨_,⟨i,lower_fits _⟩,lo⟩,⟨_,⟨j,upper_fits _⟩,hi⟩⟩

end Nullivance.Recognition.AlternativeBoxes
