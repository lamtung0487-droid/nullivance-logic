import Nullivance.RecognitionChunkedCost

open Nullivance.Recognition
open Nullivance.Recognition.ChunkedCost

#print axioms step_erases
#print axioms erases
#print axioms append
#print axioms invalid_exact
#print axioms outer_lower
#print axioms fused_upper
#print axioms zero_bound
#print axioms chunks_flatten
#print axioms chunks_bound
#print axioms chunks_matched_iff

example : (chunks (ChunkedReference.initial 0 []) [[],[],[]]).2 = 3 := by decide +kernel
example : (run (ChunkedReference.initial 0 [false]) [expectedContactRow 0 false]).2 = 12 := by
  decide +kernel
example : (chunks (ChunkedReference.initial 0 [false]) [[expectedContactRow 0 false]]).2 =
    13 := by decide +kernel
example : (run (⟨[true],[true],true,false⟩ : ChunkedReference.State)
    [([],[],[]),expectedContactRow 1 true]).2 = 2 := by decide +kernel
example : (run (ChunkedReference.initial 0 [true,true])
    [([],[],[]),expectedContactRow 1 true]).2 = 5 := by decide +kernel
-- The mismatch latch avoids the second pair comparison but keeps validating rows.
example :
    let xs := encodeContactBlock 0 [true,true]
    (run (ChunkedReference.initial 0 [false,false]) xs).2 =
      FusedReference.charged (FusedReference.run [true] xs [false,false])+xs.length-1 := by
  decide +kernel
example :
    let xs := [expectedContactRow 0 true,([],[],[])]
    ChunkedReference.finish (chunks (ChunkedReference.initial 0 [false,false])
      [[xs[0]!],[],[xs[1]!]]).1 = .invalid := by decide +kernel
