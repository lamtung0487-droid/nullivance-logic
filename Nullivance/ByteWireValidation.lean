import Nullivance.RecognitionByteWire

open Nullivance.Recognition
open Nullivance.Recognition.ByteWire

#print axioms digit_spec
#print axioms digit_bound
#print axioms decode_spec
#print axioms roundtrip
#print axioms encode_length
#print axioms decode_bound
#print axioms malformed_iff
#print axioms restore_encoded
#print axioms restore_bound
#print axioms resume

-- Exhaustively check all 256 byte values against the ASCII contract.
example : ((List.range 256).all fun n =>
    ((digit n.toUInt8).1.isSome == (n == 48 || n == 49))) = true := by
  decide +kernel

example : decode [] = (some [],1) ∧
    decode [48,49] = (some [false,true],12) := by decide +kernel

-- Invalid input is not skipped or treated as an end marker.
example : decode [48,50,49] = (none,8) ∧
    decode [0] = (none,4) ∧ decode [10] = (none,4) ∧
    decode [255] = (none,4) := by decide +kernel

-- Resource policy takes precedence; even an invalid first byte is untested.
example : restore 0 0 0 [] [] [255] = (.limited,2) ∧
    restore 1 0 0 [] [] [255] = (.malformed,8) := by decide +kernel

example : (restore 0 0 0 [] [] []).1 = .checked none := by decide +kernel

example :
    let s := ChunkedReference.initial 0 []
    (restore 6 0 0 [] [] (encode (RowCheckpoint.encode s))).1 =
      .checked (some s) := by decide +kernel

-- A newline after a genuine snapshot is rejected, not silently stripped.
example :
    let s := ChunkedReference.initial 0 []
    (restore 7 0 0 [] [] (encode (RowCheckpoint.encode s) ++ [10])).1 =
      .malformed ∧
    (restore 5 0 0 [] [] (encode (RowCheckpoint.encode s))).1 =
      .limited := by decide +kernel

example :
    let s := ChunkedReference.initial 0 []
    restore 6 0 0 [] [] (encode (RowCheckpoint.encode s)) =
      (.checked (some s),73) := by decide +kernel
