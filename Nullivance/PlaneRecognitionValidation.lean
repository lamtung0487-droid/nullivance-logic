import Nullivance.RecognitionPlaneMix

open Nullivance.Recognition.Destructive

#check Plane.embed_inj
#print axioms Plane.embed_inj
#check Plane.target_iff
#print axioms Plane.target_iff
#check Plane.gain_strict
#print axioms Plane.gain_strict
#check Plane.gain_onto
#print axioms Plane.gain_onto
#check Plane.plane_bijective
#print axioms Plane.plane_bijective
#check Plane.total
#print axioms Plane.total
#check Plane.ordered
#print axioms Plane.ordered
#check Plane.low_eq
#print axioms Plane.low_eq
#check Plane.high_eq
#print axioms Plane.high_eq
#check Plane.low_path
#print axioms Plane.low_path
#check Plane.high_path
#print axioms Plane.high_path
#check Plane.stuck
#print axioms Plane.stuck
#check Plane.tracks_step
#print axioms Plane.tracks_step
#check Plane.read_ok
#print axioms Plane.read_ok
#check Plane.legal
#print axioms Plane.legal
#check Plane.obscure
#print axioms Plane.obscure
#check Plane.pair
#print axioms Plane.pair
#check Plane.trio
#print axioms Plane.trio
#check Plane.necessary
#print axioms Plane.necessary
#check Plane.finish_ok
#print axioms Plane.finish_ok
#check Plane.strategy_ok
#print axioms Plane.strategy_ok
#check Plane.initial
#print axioms Plane.initial
#check Plane.exact_budget
#print axioms Plane.exact_budget
#check Plane.incompatible
#print axioms Plane.incompatible
#check Plane.label_intact
#print axioms Plane.label_intact
#check Plane.deterministic
#print axioms Plane.deterministic
#check Plane.noiseless
#print axioms Plane.noiseless
#check Plane.apart_ne
#print axioms Plane.apart_ne
#check Plane.gain_bound
#print axioms Plane.gain_bound
#check Plane.collision
#print axioms Plane.collision
#check Plane.restriction
#print axioms Plane.restriction
#check Plane.early
#print axioms Plane.early
#check Plane.binary
#print axioms Plane.binary
#check Plane.two_reads
#print axioms Plane.two_reads
#check Plane.strong_iff
#print axioms Plane.strong_iff
#check Plane.floor_growth
#print axioms Plane.floor_growth
#check Plane.before
#print axioms Plane.before
#check Plane.cutoff
#print axioms Plane.cutoff
#check Plane.finite_horizon
#print axioms Plane.finite_horizon
#check Plane.clean_steps
#print axioms Plane.clean_steps
#check Plane.clean_possible
#print axioms Plane.clean_possible
#check Plane.scan_spec
#print axioms Plane.scan_spec
#check Plane.check_spec
#print axioms Plane.check_spec
#check Plane.blend_inverse
#print axioms Plane.blend_inverse
#check Plane.mixed_inj
#print axioms Plane.mixed_inj
#check Plane.square
#print axioms Plane.square
#check Plane.perturb
#print axioms Plane.perturb
#check Plane.outer_step
#print axioms Plane.outer_step
#check Plane.inner_step
#print axioms Plane.inner_step
#check Plane.transfer
#print axioms Plane.transfer
#check Plane.restrict
#print axioms Plane.restrict
#check Plane.sufficient
#print axioms Plane.sufficient
#check Plane.required
#print axioms Plane.required
#check Plane.mixed_label
#print axioms Plane.mixed_label
#check Plane.apart_inner
#print axioms Plane.apart_inner
#check Plane.strong_required
#print axioms Plane.strong_required
#check Plane.apart_outer
#print axioms Plane.apart_outer
#check Plane.strong_sufficient
#print axioms Plane.strong_sufficient
#check Plane.demo_exact
#print axioms Plane.demo_exact
#check Plane.demo_not_full
#print axioms Plane.demo_not_full

example : Plane.check (1/16) (1/16) (1/64) 0 = (false,false) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]
example : Plane.check (1/16) (1/16) (1/64) 3 = (false,false) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]
example : Plane.check (1/16) (1/16) (1/64) 4 = (true,false) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]
example : Plane.check (1/16) (1/16) (1/64) 6 = (true,false) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]
example : Plane.check (1/16) (1/16) (1/32) 6 = (false,false) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]
example : Plane.check (1/16) (1/16) 0 4 = (true,true) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]
example : Plane.check (1/2) (1/8) (1/16) 1 = (false,false) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]
example : Plane.check (1/2) (1/8) (1/16) 2 = (true,true) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]
example : Plane.check (1/2) (1/8) (1/8) 4 = (false,false) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]
example : Plane.check (1/4) (1/8) (1/32) 3 = (true,false) := by
  norm_num [Plane.check,Plane.scan,Plane.boost,min_def,max_def]

#eval Plane.check (1/16) (1/16) (1/64) 3
#eval Plane.check (1/16) (1/16) (1/64) 4
#eval Plane.check (1/16) (1/16) (1/32) 16
#eval Plane.check (1/2) (1/8) (1/16) 2
