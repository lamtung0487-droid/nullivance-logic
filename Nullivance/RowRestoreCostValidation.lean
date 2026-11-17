import Nullivance.RecognitionRowRestoreCost

open Nullivance.Recognition
open Nullivance.Recognition.RowRestoreCost

#print axioms listEq_correct
#print axioms listEq_bound
#print axioms listEq_self
#print axioms compare_correct
#print axioms compare_bound
#print axioms compare_self
#print axioms erases
#print axioms rejected_parse
#print axioms decoded_charge
#print axioms bound
#print axioms genuine_exact
#print axioms zero_erases
#print axioms zero_bound
#print axioms resume

example : listEq [false] [true,false,false] = (false,2) ∧
    listEq [] [true] = (false,1) ∧ listEq [false] [] = (false,1) := by decide +kernel

example :
    let s : ChunkedReference.State := ⟨[true,false],[true],true,true⟩
    compare s {s with equal := false} = (false,13) := by decide +kernel

example : restoreZero [] [] (RowCheckpoint.encode (ChunkedReference.initial 0 [])) =
    (some (ChunkedReference.initial 0 []),19) := by decide +kernel

-- Bad syntax does not trigger replay, even on a nonempty malformed history.
example : restoreZero [] [([],[],[]),([],[],[])] [] = (none,3) := by decide +kernel

example :
    let s : ChunkedReference.State := ⟨[],[],true,true⟩
    restoreZero [] [] (RowCheckpoint.encode s) = (none,15) := by decide +kernel

-- Valid encoding of a forged state pays for replay and comparison before rejection.
example : restoreZero [] [([],[],[])]
    (RowCheckpoint.encode (ChunkedReference.initial 0 [])) = (none,23) := by decide +kernel

example :
    let history : List ContactDigitRow := [([],[],[])]
    let s := ChunkedReference.feed (ChunkedReference.initial 0 []) history
    restoreZero [] history (RowCheckpoint.encode s) = (some s,23) ∧
    ChunkedReference.finish s = .invalid := by decide +kernel

example :
    let history := [expectedContactRow 0 false]
    let s := ChunkedReference.feed (ChunkedReference.initial 0 [false]) history
    restoreZero [false] history (RowCheckpoint.encode s) = (some s,35) := by decide +kernel
