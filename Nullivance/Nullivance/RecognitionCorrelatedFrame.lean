import Nullivance.RecognitionCompatibleSet

namespace Nullivance.Recognition.CorrelatedFrame
open Nullivance.Syntax Nullivance.Semantics Nullivance.Continuous
open Nullivance.Generative FormulaBox CompatibleSet

/-- An explicitly stipulated observation protocol, not an assumed physical sensor. -/
noncomputable def observeSum {F : GenFrame} (s : GenState F) : ℝ :=
  s.init.1 + s.init.2

def balanced (F : GenFrame) : Set (GenState F) := {s | observeSum s = 1}

/-- This one-atom example interprets every atom by the same initialized pair. -/
noncomputable def valuation {F : GenFrame} (s : GenState F) : Valuation := fun _ => s.init

theorem balanced_image (F : GenFrame) :
    GenState.init '' balanced F = {p : TruthObj | InSquare p ∧ p.1 + p.2 = 1} := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨GenState.init_mem s, hs⟩
  · rintro ⟨hp, hsum⟩
    obtain ⟨s, he⟩ := init_surjective F p hp
    refine ⟨s, ?_, he⟩
    change s.init.1 + s.init.2 = 1
    rw [he]; exact hsum

theorem balanced_nonempty (F : GenFrame) : (balanced F).Nonempty := by
  obtain ⟨s, he⟩ := init_surjective F (1, 0) (by norm_num [InSquare, InUnit])
  refine ⟨s, ?_⟩
  change s.init.1 + s.init.2 = 1
  rw [he]; norm_num

def squareBox : Box where
  lower := fun _ => (0, 0)
  upper := fun _ => (1, 1)
  lower_mem := fun _ => by norm_num [InSquare, InUnit]
  upper_mem := fun _ => by norm_num [InSquare, InUnit]
  ordered := fun _ => by constructor <;> norm_num

theorem valuation_fits (F : GenFrame) (s : GenState F) : Fits squareBox (valuation s) := by
  have h := GenState.init_mem s
  exact ⟨fun _ => ⟨h.1.1, h.2.1⟩, fun _ => ⟨h.1.2, h.2.2⟩⟩

theorem neither_corner_in_image (F : GenFrame) :
    (0, 0) ∉ GenState.init '' balanced F ∧ (1, 1) ∉ GenState.init '' balanced F := by
  rw [balanced_image]
  norm_num

def disjunction : Formula := .disj (.atom 0) (.neg (.atom 0))
def conjunction : Formula := .conj (.atom 0) (.neg (.atom 0))

theorem balanced_forces_positive (F : GenFrame) :
    Forces (balanced F) (fun s => Holds (1/2) .Tpos (evalC (valuation s) disjunction)) := by
  refine ⟨balanced_nonempty F, ?_⟩
  intro s hs
  change (1/2 : ℝ) ≤ max s.init.1 s.init.2
  have he : s.init.1 + s.init.2 = 1 := hs
  have h1 := le_max_left s.init.1 s.init.2
  have h2 := le_max_right s.init.1 s.init.2
  linarith

theorem balanced_forces_negative (F : GenFrame) :
    Forces (balanced F) (fun s => Holds (3/4) .Tneg (evalC (valuation s) conjunction)) := by
  refine ⟨balanced_nonempty F, ?_⟩
  intro s hs
  change min s.init.1 s.init.2 < (3/4 : ℝ)
  have he : s.init.1 + s.init.2 = 1 := hs
  have h1 := min_le_left s.init.1 s.init.2
  have h2 := min_le_right s.init.1 s.init.2
  linarith

theorem positive_known (F : GenFrame) (s : GenState F) (hs : observeSum s = 1) :
    Known observeSum (fun t => Holds (1/2) .Tpos (evalC (valuation t) disjunction)) s := by
  intro t ht
  exact (balanced_forces_positive F).2 t (ht.trans hs)

theorem box_misses_positive : ¬ Certifies squareBox (1/2) .Tpos disjunction := by
  rw [certifies_iff]
  norm_num [Holds, endpoint, squareBox, disjunction, evalC, valuation, neg2, disj2]

theorem box_misses_negative : ¬ Certifies squareBox (3/4) .Tneg conjunction := by
  rw [certifies_iff]
  norm_num [Holds, endpoint, squareBox, conjunction, evalC, valuation, neg2, conj2]

end Nullivance.Recognition.CorrelatedFrame
