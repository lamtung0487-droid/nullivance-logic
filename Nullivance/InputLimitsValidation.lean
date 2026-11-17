import Nullivance.RecognitionInputLimits

open Nullivance.Recognition
open Nullivance.Recognition.InputLimits

#print axioms fits_spec
#print axioms fits_bound
#print axioms row_spec
#print axioms row_bound
#print axioms history_spec
#print axioms history_bound
#print axioms width_bound
#print axioms limited_iff
#print axioms admitted_result
#print axioms checked_iff
#print axioms resume
#print axioms restore_bound

example : fits 0 ([] : List Bool) = (true,1) ∧
    fits 0 [true] = (false,1) ∧ fits 2 [true,false] = (true,3) ∧
    fits 2 (List.replicate 40 true) = (false,3) := by decide +kernel

-- Exact boundary: the six-bit genuine initial snapshot fits at six, not five.
example :
    let s := ChunkedReference.initial 0 []
    restore 6 0 0 [] [] (RowCheckpoint.encode s) = (.checked (some s),29) ∧
    restore 5 0 0 [] [] (RowCheckpoint.encode s) = (.limited,7) := by decide +kernel

-- Within all size caps but malformed: this is checked none, not resource refusal.
example : restore 0 0 0 [] [] [] = (.checked none,7) := by decide +kernel

-- No row fields are inspected when the row-count budget is exhausted.
example : restore 6 0 0 [] [(List.replicate 40 true,[],[])]
    (RowCheckpoint.encode (ChunkedReference.initial 0 [])) = (.limited,10) := by
  decide +kernel

example : restore 6 1 0 [] [([true],[],[])]
    (RowCheckpoint.encode (ChunkedReference.initial 0 [])) = (.limited,16) := by
  decide +kernel

-- Width caps alone do not validate rows or repair a forged validity flag.
example : restore 6 1 0 [] [([],[],[])]
    (RowCheckpoint.encode (ChunkedReference.initial 0 [])) = (.checked none,40) := by
  decide +kernel

example :
    let xs : List ContactDigitRow := [([],[],[])]
    let s := ChunkedReference.feed (ChunkedReference.initial 0 []) xs
    (restore 6 1 0 [] xs (RowCheckpoint.encode s)).1 = .checked (some s) ∧
    ChunkedReference.finish s = .invalid := by decide +kernel

example :
    let xs := [expectedContactRow 0 false]
    let s := ChunkedReference.feed (ChunkedReference.initial 0 [false]) xs
    (restore 8 1 4 [false] xs (RowCheckpoint.encode s)).1 = .checked (some s) := by
  decide +kernel
