import Nullivance.RecognitionAcquisitionCheck

open Nullivance.Recognition
open Nullivance.Recognition.AcquisitionCheck

#print axioms same_matches
#print axioms same_spec
#print axioms same_bound
#print axioms verified_iff
#print axioms different_iff
#print axioms self_verified
#print axioms verify_bound
#print axioms stop_preserved
#print axioms restoration_agrees

example : verify 0 ByteArray.empty (fun _ => .eof) = (.ok .verified,10) ∧
    verify 0 ByteArray.empty (fun _ => .pending) = (.error (.pending 0),5) ∧
    verify 0 ByteArray.empty (fun _ => .failed 17) = (.error (.failed 0 17),5) := by
  decide +kernel

example : verify 1 ([48] : List UInt8).toByteArray (ByteBuffer.listSource [48]) =
    (.ok .verified,19) ∧
    verify 1 ([48] : List UInt8).toByteArray (ByteBuffer.listSource [49]) =
    (.ok .different,15) := by decide +kernel

-- Equal sizes alone do not establish byte equality.
example : ([48] : List UInt8).toByteArray.size = ([49] : List UInt8).toByteArray.size ∧
    (verify 1 ([48] : List UInt8).toByteArray (ByteBuffer.listSource [49])).1 =
      .ok .different := by decide +kernel

example : verify 2 ([48] : List UInt8).toByteArray (ByteBuffer.listSource [48,49]) =
    (.ok .different,21) ∧
    verify 2 ([48,49] : List UInt8).toByteArray (ByteBuffer.listSource [48]) =
    (.ok .different,20) := by decide +kernel

-- No mismatch diagnosis on uncompleted source reception.
example : verify 1 ([48] : List UInt8).toByteArray
    (fun i => if i = 0 then .byte 49 else .failed 23) =
      (.error (.failed 1 23),6) := by decide +kernel

example : verify 0 ([255] : List UInt8).toByteArray (fun _ => .failed 17) =
    (.ok .limited,3) ∧
    (verify 1 ([48] : List UInt8).toByteArray (fun _ => .byte 48)).1 =
      .ok .limited := by decide +kernel

-- A correct short checkpoint may restore yet fail acquisition agreement.
example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    let a := payload.toByteArray
    (ByteBuffer.restore 7 0 0 [] [] a).1 = .ok (.checked (some st)) ∧
    (verify 7 a (ByteBuffer.listSource (payload ++ [10]))).1 = .ok .different ∧
    verify 7 a (ByteBuffer.listSource payload) = (.ok .verified,64) := by
  decide +kernel

-- Matching arbitrary bytes does not imply valid checkpoint syntax.
example : (verify 1 ([255] : List UInt8).toByteArray (ByteBuffer.listSource [255])).1 =
    .ok .verified ∧
    (ByteBuffer.restore 1 0 0 [] [] ([255] : List UInt8).toByteArray).1 =
      .ok .malformed := by decide +kernel
