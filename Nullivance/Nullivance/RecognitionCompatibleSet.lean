import Nullivance.Recognition
import Nullivance.RecognitionFormulaBox

namespace Nullivance.Recognition.CompatibleSet
open Nullivance.Syntax Nullivance.Semantics Nullivance.Continuous FormulaBox

universe u v

/-- Nonempty evidence plus universal forcing. Empty data models do not certify. -/
def Forces {S : Type u} (C : Set S) (P : S → Prop) : Prop :=
  C.Nonempty ∧ ∀ s ∈ C, P s

theorem known_iff_forces {S : Type u} {O : Type v}
    (observe : S → O) (P : S → Prop) (s : S) :
    Known observe P s ↔ Forces {t | observe t = observe s} P := by
  constructor
  · intro h; exact ⟨⟨s, rfl⟩, h⟩
  · intro h; exact h.2

/-- Transport evidence through a representation map without losing feasibility. -/
theorem forces_image_iff {S : Type u} {V : Type v}
    (C : Set S) (encode : S → V) (P : V → Prop) :
    Forces C (fun s => P (encode s)) ↔ Forces (encode '' C) P := by
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    refine ⟨⟨encode s, ⟨s, hs, rfl⟩⟩, ?_⟩
    rintro v ⟨t, ht, rfl⟩; exact h t ht
  · rintro ⟨⟨v, s, hs, rfl⟩, h⟩
    exact ⟨⟨s, hs⟩, fun t ht => h (encode t) ⟨t, ht, rfl⟩⟩

theorem forces_box_iff (b : Box) (τ : ℝ) (s : Sign) (φ : Formula) :
    Forces {v | Fits b v} (fun v => Holds τ s (evalC v φ)) ↔
      Certifies b τ s φ := by
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨b.lower, lower_fits b⟩, h⟩

theorem box_sufficient (C : Set Valuation) (hC : C.Nonempty) (b : Box)
    (hb : ∀ v ∈ C, Fits b v) (τ : ℝ) (s : Sign) (φ : Formula)
    (hc : Certifies b τ s φ) :
    Forces C (fun v => Holds τ s (evalC v φ)) :=
  ⟨hC, fun v hv => hc v (hb v hv)⟩

/-- Exactness for all real non-strict lower cuts is exactly the GLB property.
No claim of effective infimum computation is made. -/
theorem lower_cut_exact_iff {S : Type u} (C : Set S) (g : S → ℝ) (l : ℝ) :
    (∀ τ : ℝ, (∀ s ∈ C, τ ≤ g s) ↔ τ ≤ l) ↔ IsGLB (g '' C) l := by
  constructor
  · intro h
    constructor
    · rintro y ⟨s, hs, rfl⟩
      exact ((h l).mpr le_rfl) s hs
    · intro z hz
      exact (h z).mp (fun s hs => hz ⟨s, hs, rfl⟩)
  · intro h τ
    constructor
    · intro ht
      apply h.2
      rintro y ⟨s, hs, rfl⟩; exact ht s hs
    · intro ht s hs
      exact le_trans ht (h.1 ⟨s, hs, rfl⟩)

/-- For strict upper cuts, an enclosing upper bound must actually be attained.
Equality of the supremum alone does not suffice at the threshold itself. -/
theorem upper_cut_exact_iff {S : Type u} (C : Set S) (g : S → ℝ) (u : ℝ)
    (hu : ∀ s ∈ C, g s ≤ u) :
    (∀ τ : ℝ, (∀ s ∈ C, g s < τ) ↔ u < τ) ↔ ∃ s ∈ C, g s = u := by
  classical
  constructor
  · intro h
    have hn : ¬ (∀ s ∈ C, g s < u) := by
      intro hall; exact (lt_irrefl u) ((h u).mp hall)
    push Not at hn
    obtain ⟨s, hs, hge⟩ := hn
    exact ⟨s, hs, le_antisymm (hu s hs) hge⟩
  · rintro ⟨s, hs, he⟩ τ
    constructor
    · intro h; simpa [he] using h s hs
    · intro h t ht; exact lt_of_le_of_lt (hu t ht) h

/-- false selects truth support, true selects falsity support. -/
def coord (falsity : Bool) (p : TruthObj) : ℝ := if falsity then p.2 else p.1

theorem lower_formula_exact_iff (C : Set Valuation) (b : Box)
    (φ : Formula) (falsity : Bool) :
    (∀ τ : ℝ, (∀ v ∈ C, τ ≤ coord falsity (evalC v φ)) ↔
      τ ≤ coord falsity (evalC b.lower φ)) ↔
    IsGLB ((fun v => coord falsity (evalC v φ)) '' C)
      (coord falsity (evalC b.lower φ)) :=
  lower_cut_exact_iff _ _ _

theorem upper_formula_exact_iff (C : Set Valuation) (b : Box)
    (hb : ∀ v ∈ C, Fits b v) (φ : Formula) (falsity : Bool) :
    (∀ τ : ℝ, (∀ v ∈ C, coord falsity (evalC v φ) < τ) ↔
      coord falsity (evalC b.upper φ) < τ) ↔
    ∃ v ∈ C, coord falsity (evalC v φ) = coord falsity (evalC b.upper φ) := by
  apply upper_cut_exact_iff
  intro v hv
  have hm := eval_mono v b.upper (hb v hv).2 φ
  cases falsity
  · exact hm.1
  · exact hm.2

end Nullivance.Recognition.CompatibleSet
