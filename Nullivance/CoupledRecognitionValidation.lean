import Nullivance.RecognitionCoupledRetention

open Nullivance.Recognition.Destructive

#check Steering.overlap
#print axioms Steering.overlap
#check Steering.preserves_iff
#print axioms Steering.preserves_iff
#check Steering.intact_of_win
#print axioms Steering.intact_of_win
#check Steering.gap_iff
#print axioms Steering.gap_iff
#check Steering.guide_iff
#print axioms Steering.guide_iff
#check Coupled.original
#print axioms Coupled.original
#check Coupled.mix_eq
#print axioms Coupled.mix_eq
#check Coupled.dbl_zero
#print axioms Coupled.dbl_zero
#check Coupled.dbl_val
#print axioms Coupled.dbl_val
#check Coupled.growth
#print axioms Coupled.growth
#check Coupled.chain_ok
#print axioms Coupled.chain_ok
#check Coupled.strategy_ok
#print axioms Coupled.strategy_ok
#check Coupled.hard
#print axioms Coupled.hard
#check Coupled.common
#print axioms Coupled.common
#check Coupled.force_switch
#print axioms Coupled.force_switch
#check Coupled.need_gap
#print axioms Coupled.need_gap
#check Coupled.lower
#print axioms Coupled.lower
#check Coupled.immediate
#print axioms Coupled.immediate
#check Coupled.threshold
#print axioms Coupled.threshold
#check Coupled.hit_later
#print axioms Coupled.hit_later
#check Coupled.exact_budget
#print axioms Coupled.exact_budget
#check Coupled.possible
#print axioms Coupled.possible
#check Coupled.steer
#print axioms Coupled.steer
#check Coupled.schedule
#print axioms Coupled.schedule
#check Coupled.no_fixed
#print axioms Coupled.no_fixed
#check Coupled.listen_intact
#print axioms Coupled.listen_intact
#check Coupled.pulse_loss
#print axioms Coupled.pulse_loss
#check Coupled.apart_ne
#print axioms Coupled.apart_ne
#check Coupled.aliases
#print axioms Coupled.aliases
#check Coupled.no_retention
#print axioms Coupled.no_retention
#check Coupled.strong_iff
#print axioms Coupled.strong_iff
#check Coupled.check_spec
#print axioms Coupled.check_spec

example : Coupled.check 0 (1/16) (1/64) = (false,false) := by norm_num [Coupled.check]
example : Coupled.check 1 (1/16) (1/64) = (true,true) := by norm_num [Coupled.check]
example : Coupled.check 1 (1/16) (1/32) = (false,false) := by norm_num [Coupled.check]
example : Coupled.check 2 (1/16) (1/32) = (false,false) := by norm_num [Coupled.check]
example : Coupled.check 3 (1/16) (1/32) = (true,false) := by norm_num [Coupled.check]
example : Coupled.check 5 (1/64) (1/16) = (false,false) := by norm_num [Coupled.check]
example : Coupled.check 6 (1/64) (1/16) = (true,false) := by norm_num [Coupled.check]
example : Coupled.check 9 (1/4) (1/8) = (false,false) := by norm_num [Coupled.check]
example : Coupled.check 1 (1/4) (1/9) = (true,true) := by norm_num [Coupled.check]
example : Coupled.check 100 (1/32) (1/8) = (false,false) := by norm_num [Coupled.check]

#eval Coupled.check 5 (1/64) (1/16)
#eval Coupled.check 6 (1/64) (1/16)
#eval Coupled.check 1 (1/16) (1/64)
