import Nullivance.RecognitionIntervalAcceptance
open Nullivance.Recognition.IntervalWire

#print axioms owner_spec
#print axioms source_endpoint
#print axioms order_cost
#print axioms order_iff
#print axioms framed_run
#print axioms decoded_origin
#print axioms checked_spec
#print axioms good_iff
#print axioms accepts_iff
#print axioms legal_bound

#guard run #[1,1] == (.shortHeader,1)
#guard run #[1,1,50,0,0] == (.badLength,3)
#guard run #[0,0,50,17] == (.badLength,3)
#guard run #[0,0,101] == (.badThreshold,4)
#guard run #[0,2,0] == (.decoded .empty,4)
#guard (run #[2,0,100]).1 == .decoded (.checked (.exactRows 0 0))
#guard run #[1,1,50,0,51,0,50] == (.inverted,10)
#guard run #[1,1,50,51,0,50,0] == (.inverted,10)
#guard (run #[1,1,50,0,0,100,101]).1 == .decoded .badValue
-- Mixed membership at the threshold does not mean that hull abstraction is inexact.
#guard (run #[1,1,50,49,0,51,0]).1 == .decoded (.checked (.exactRows 0 0))
-- Only upper plane row 1 can match high pattern: flattened index 3 must become source index 1.
#guard (run #[2,1,50,0,0,25,25,25,25,50,50]).1 == .decoded (.checked (.exactRows 0 1))
#guard run #[2,1,50,0,75,75,0,25,100,100,25] ==
  (.decoded (.checked (.separator .Tpos (.disj (.neg (.atom 0)) (.atom 0)))),101)
-- A common low pattern but no row attaining both high bits.
#guard (run #[2,1,50,0,0,0,0,25,100,100,25]).1 ==
  .decoded (.checked (.separator .Tneg (.conj (.neg (.atom 0)) (.atom 0))))
-- Duplicates remain distinct occurrences. No fabricated second witness.
#guard (run #[2,1,50,50,50,50,50,50,50,50,50]).1 == .decoded (.checked (.exactRows 0 0))
