import Nullivance.RecognitionPlaneMix

/- Supplement to Paper V. No change to the DR-0201 library. -/
namespace Nullivance.Recognition.Destructive.Plane.Gap
noncomputable section

def cfg : Config := ⟨top, by norm_num [top], 0, by norm_num, 1/8, by norm_num⟩
def mix : Mixing := ⟨1/4, by norm_num, by norm_num⟩

def policy : Policy Bool ℝ 2 :=
  .ask true fun y => if y = 0 then .stop false else
    .ask true fun z => .stop (decide (z ≤ 1/4))

lemma level {s} (hs : prior cfg s) (i : Bool) :
    (s i).val = 0 ∨ (s i).val = 1/2 := by
  rcases hs i with h|h
  · exact Or.inl h
  · exact Or.inr (le_antisymm (s i).property.2 h)

lemma exact_read {s y} (h : allows cfg s true y) : y = (s true).val := by
  change |y - (s true).val| ≤ 0 at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

theorem two : MixedGoal cfg mix 2 := by
  refine ⟨policy, ?_⟩
  intro s hs
  rw [target_iff, policy, MixedRobust]
  intro y hy t ht
  rw [exact_read hy]
  split
  · next h => simp [MixedRobust,h]
  · next h =>
    have hb := (level hs true).resolve_left h
    rw [MixedRobust]
    intro z hz u hu
    rw [MixedRobust, decide_eq_true_eq, exact_read hz, and_iff_left h]
    have bound := abs_le.mp (ht true)
    rcases level hs false with ha | ha
    · norm_num [mixed, nominal, blend, mix, gain, port, cfg, ha, hb] at bound
      exact iff_of_true (by linarith) ha
    · norm_num [mixed, nominal, blend, mix, gain, port, cfg, ha, hb] at bound
      exact iff_of_false (by linarith) (by linarith)

theorem outer_fails : ¬ Goal (outer cfg mix) 2 := by
  have h := (check_spec (outer cfg mix) (1/2) 0 (1/4) 2
    (by norm_num [outer,cfg,top]) (by norm_num [outer,cfg])
    (by norm_num [outer,cfg,mix])).1
  rw [← h]
  decide +kernel

theorem not_necessary : MixedGoal cfg mix 2 ∧ ¬ Goal (outer cfg mix) 2 :=
  ⟨two, outer_fails⟩

#check not_necessary
#print axioms not_necessary
end
end Nullivance.Recognition.Destructive.Plane.Gap
