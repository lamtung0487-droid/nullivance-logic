import Nullivance.RecognitionRowCheckpoint

open Nullivance.Recognition
open Nullivance.Recognition.RowCheckpoint

#print axioms read_packed
#print axioms parse_encode
#print axioms roundtrip
#print axioms decode_iff
#print axioms encode_injective
#print axioms encoded_length
#print axioms restore_iff
#print axioms restore_genuine
#print axioms resume_state
#print axioms resume_matched_iff
#print axioms forged_validity

example : decode [] = none ∧ decode [true] = none ∧ decode [true,true,true] = none := by
  decide +kernel
example : decode (encode (ChunkedReference.initial 0 []) ++ [true]) = none := by
  decide +kernel
example : (encode (ChunkedReference.initial 0 [])).length = 6 := by decide +kernel
example :
    let s := ChunkedReference.feed (ChunkedReference.initial 0 [false,true])
      [expectedContactRow 0 false]
    restore 0 [false,true] [expectedContactRow 0 false] (encode s) = some s ∧
    ChunkedReference.finish (ChunkedReference.feed s [expectedContactRow 1 true]) = .matched := by
  decide +kernel
-- A genuine error state is restored as an error state, not reset to valid.
example :
    let history : List ContactDigitRow := [([],[],[])]
    let s := ChunkedReference.feed (ChunkedReference.initial 0 []) history
    restore 0 [] history (encode s) = some s ∧ ChunkedReference.finish s = .invalid := by
  decide +kernel
example :
    let s := ChunkedReference.feed (ChunkedReference.initial 0 [false])
      [expectedContactRow 0 true]
    restore 0 [false] [expectedContactRow 0 true] (encode {s with equal := true}) = none := by
  decide +kernel
example : restore 0 [] [] (encode (ChunkedReference.initial 1 [])) = none := by decide +kernel
