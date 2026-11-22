import Nullivance.RecognitionJointCheck
open Nullivance.Recognition.JointMeasurements

#print axioms ext_spec
#print axioms coordinate_exact
#print axioms validate_spec
#print axioms measured_spec
#print axioms cache_spec
#print axioms pick_spec
#print axioms diagnose_spec
#print axioms framed_run
#print axioms run_spec
#print axioms pair_alone
#print axioms format_cost

#guard run #[] == (.shortHeader,1)
#guard run #[1,1,50,0] == (.badLength,3)
#guard run #[0,1,50,0] == (.badLength,3)
#guard run #[0,0,101] == (.badThreshold,4)
-- No constraint: the whole physical domain on the declared schema.
#guard run #[0,1,50] == (.feasible [(0,100),(0,100)],10)
#guard run #[2,0,50] == (.feasible [],4)
#guard run #[1,1,50,70,0,40,100] == (.invalidRow,12)
#guard run #[1,1,50,40,0,101,100] == (.invalidRow,12)
-- Equality is contact, not inconsistency.
#guard run #[2,1,50,20,0,40,25,40,75,80,100] == (.feasible [(40,40),(25,75)],38)
#guard run #[2,1,50,20,0,60,0,40,100,80,100] ==
  (.conflict ⟨0,0,1,0,5,7,60,40⟩,42)
-- Second atom, falsity channel: lower at row 0, upper at row 1.
#guard (run #[2,2,50,0,0,0,80, 0,0,0,10, 100,100,100,90, 100,100,100,20]).1 ==
  .conflict ⟨1,1,0,1,6,18,80,20⟩
-- Duplicate maximal lower bounds retain the earlier occurrence. A bad row
-- anywhere has precedence over a potential inter-row conflict.
#guard (run #[3,1,50,60,0,60,0,0,0,80,100,90,100,40,100]).1 ==
  .conflict ⟨0,0,0,2,3,13,60,40⟩
#guard (run #[3,1,50,60,0,0,0,99,0,80,100,40,100,98,100]).1 == .invalidRow
-- The two bounds of a feasible intersection need not come from the same row.
#guard (run #[2,1,0,20,10,30,0,40,80,70,60]).1 == .feasible [(30,40),(10,60)]
