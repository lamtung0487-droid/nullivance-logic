import Nullivance.RecognitionCrossSearch

open Nullivance.Recognition.Destructive.Cross

#check orbit_shift
#print axioms orbit_shift
#check orbit_mono
#print axioms orbit_mono
#check orbit_zero
#print axioms orbit_zero
#check Law.nn
#print axioms Law.nn
#check dist_pulse
#print axioms dist_pulse
#check wait_ok
#print axioms wait_ok
#check pulses
#print axioms pulses
#check arm_ok
#print axioms arm_ok
#check plan_ok
#print axioms plan_ok
#check advance
#print axioms advance
#check terminal
#print axioms terminal
#check necessary
#print axioms necessary
#check pairs
#print axioms pairs
#check must_tag
#print axioms must_tag
#check sameθ
#print axioms sameθ
#check gaps
#print axioms gaps
#check exact_budget
#print axioms exact_budget
#check fixed_obstruction
#print axioms fixed_obstruction
#check no_fixed
#print axioms no_fixed
#check barrier_iff
#print axioms barrier_iff
#check permanent
#print axioms permanent
#check noiseless
#print axioms noiseless
#check collapse
#print axioms collapse
#check minimum
#print axioms minimum
#check tiny_range
#print axioms tiny_range
#check delay
#print axioms delay
#check arbitrary_budget
#print axioms arbitrary_budget
#check open_only
#print axioms open_only
#check scan_spec
#print axioms scan_spec
#check search_spec
#print axioms search_spec
#check twice_models
#print axioms twice_models

example : search twice twice (1/4) (1/8) 0 = none := by norm_num [search, scan, twice, min_def]
example : search twice twice (1/4) (1/8) 1 = none := by norm_num [search, scan, twice, min_def]
example : search twice twice (1/4) (1/8) 2 = some (0,0) := by norm_num [search, scan, twice, min_def]
example : search twice twice (1/8) (1/8) 2 = none := by norm_num [search, scan, twice, min_def]
example : search twice twice (1/8) (1/8) 3 = some (1,1) := by norm_num [search, scan, twice, min_def]
example : search twice twice (1/64) (1/8) 5 = none := by norm_num [search, scan, twice, min_def]
example : search twice twice (1/64) (1/8) 6 = some (4,4) := by norm_num [search, scan, twice, min_def]
example : search twice twice (1/2) (1/4) 12 = none := by norm_num [search, scan, twice, min_def]
example : search twice (fun _ => 0) (1/2) 0 8 = none := by norm_num [search, scan, twice, min_def]
example : search twice (fun x => twice (twice x)) (1/64) (1/8) 6 =
    some (4,2) := by norm_num [search, scan, twice, min_def]

#eval search twice twice (1/64) (1/8) 6
#eval search twice (fun x => twice (twice x)) (1/64) (1/8) 6
