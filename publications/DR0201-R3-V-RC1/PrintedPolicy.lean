import Nullivance.RecognitionPlaneMix

/- A statement about the displayed controller, not just the minimum depth. -/
namespace Nullivance.Recognition.Destructive.Plane.Review
noncomputable section

def printed : Policy Bool ℝ 4 :=
  .ask false fun _ => .ask false fun _ => .ask true fun y =>
    if (31 : ℝ)/256 < y then .ask true fun z => .stop (decide (z ≤ (51 : ℝ)/256))
    else .stop false

theorem cuts :
    (low (outer demo weight) 2).val + demo.ε = 31/256 ∧
    (low (outer demo weight) 3).val + demo.ε = 51/256 ∧
    Clear (outer demo weight) 2 ∧ Clear (outer demo weight) 3 := by
  norm_num [Clear, low, high, up, gain, zero, outer, demo, weight, min_def, max_def]

theorem printed_eq : printed = strategy (outer demo weight) 2 3 4 0 := by
  have a : (low (outer demo weight) 2).val + (outer demo weight).ε = 31/256 := cuts.1
  have b : (low (outer demo weight) 3).val + (outer demo weight).ε = 51/256 := cuts.2.1
  simp [strategy, finish, printed, a, b]

theorem printed_wins (s : Point) (h : prior demo s) :
    MixedRobust demo weight printed s (target s) := by
  rw [printed_eq, target_iff]
  apply transfer
  have p := strategy_ok (outer demo weight) 2 3 4 0 cuts.2.2.1 cuts.2.2.2
    (by decide) (by decide) (by decide) s _ _
    (initial (outer demo weight) s h false) (initial (outer demo weight) s h true)
  simp only [ne_eq,not_not] at p
  exact p

#check cuts
#print axioms cuts
#check printed_eq
#print axioms printed_eq
#check printed_wins
#print axioms printed_wins
end
end Nullivance.Recognition.Destructive.Plane.Review
