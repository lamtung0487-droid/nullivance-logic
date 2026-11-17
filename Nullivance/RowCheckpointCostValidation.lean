import Nullivance.RecognitionRowCheckpointCost

open Nullivance.Recognition
open Nullivance.Recognition.RowCheckpoint
open Nullivance.Recognition.RowCheckpointCost

#print axioms read_erases
#print axioms read_bound
#print axioms read_success
#print axioms parse_erases
#print axioms parse_bound
#print axioms parse_success
#print axioms decode_erases
#print axioms accepted_iff
#print axioms encoded_cost
#print axioms unbounded
#print axioms restoreFast_eq

example : parseCounted [] = (none,1) ∧ parseCounted [true] = (none,2) ∧
    parseCounted [true,true] = (none,3) ∧
    parseCounted [true,true,true] = (none,4) := by decide +kernel

example : parseCounted (encode (ChunkedReference.initial 0 [])) =
    (some (ChunkedReference.initial 0 []),7) := by decide +kernel

-- An arbitrarily long trailing payload need not be traversed to reject it.
example : parseCounted (encode (ChunkedReference.initial 0 []) ++ List.replicate 32 true) =
    (none,7) := by decide +kernel

example : parseCounted [true,true,true,true,false] = (none,6) := by decide +kernel

-- Structurally canonical empty seed is still historically wrong at clock zero.
example :
    let s : ChunkedReference.State := ⟨[],[],true,true⟩
    parseCounted (encode s) = (some s,5) ∧ restoreFast 0 [] [] (encode s) = none := by
  decide +kernel

-- Removing re-encoding does not remove the independent historical check.
example :
    let forged := ChunkedReference.initial 0 []
    parseCounted (encode forged) = (some forged,7) ∧
    restoreFast 0 [] [([],[],[])] (encode forged) = none := by decide +kernel

example :
    let xs := [expectedContactRow 0 false]
    let s := ChunkedReference.feed (ChunkedReference.initial 0 [false]) xs
    restoreFast 0 [false] xs (encode s) = some s := by decide +kernel
