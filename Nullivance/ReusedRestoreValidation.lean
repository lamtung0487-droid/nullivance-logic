import Nullivance.RecognitionReusedRestore

open Nullivance.Recognition
open Nullivance.Recognition.ReusedRestore

#print axioms check_exact
#print axioms checked_payload_iff
#print axioms check_cost
#print axioms verified_exact
#print axioms rejected_exact
#print axioms result_eq
#print axioms saved_cost
#print axioms cost_le
#print axioms cost_bound
#print axioms restored_source_iff
#print axioms resume

example : check 1 ([255] : List UInt8).toByteArray (ByteBuffer.listSource [255]) =
    (.ok (.verified [255]),19) := by decide +kernel

example : run 0 0 0 [] [] ByteArray.empty (fun _ => .pending) =
    (.error (.pending 0),6) ∧
    run 0 0 0 [] [] ByteArray.empty (fun _ => .failed 17) =
      (.error (.failed 0 17),6) ∧
    run 0 0 0 [] [] ByteArray.empty (fun _ => .eof) =
      (.ok (.restored (.checked none)),23) := by decide +kernel

-- A claimed payload cannot be supplied in place of this call's source check.
example : run 1 0 0 [] [] ([48] : List UInt8).toByteArray (ByteBuffer.listSource [49]) =
    (.ok (.refused .different),16) ∧
    run 1 0 0 [] [([],[],[])] ([48] : List UInt8).toByteArray (ByteBuffer.listSource [49]) =
      (.ok (.refused .different),16) := by decide +kernel

example : run 0 0 0 [] [] ([255] : List UInt8).toByteArray (fun _ => .failed 17) =
    (.ok (.refused .limited),4) := by decide +kernel

example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    run 6 0 0 [] [] payload.toByteArray (ByteBuffer.listSource payload) =
      (.ok (.restored (.checked (some st))),139) ∧
    GuardedRestore.run 6 0 0 [] [] payload.toByteArray (ByteBuffer.listSource payload) =
      (.ok (.restored (.checked (some st))),166) := by decide +kernel

example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    let a := payload.toByteArray
    (ByteBuffer.restore 7 0 0 [] [] a).1 = .ok (.checked (some st)) ∧
    (run 7 0 0 [] [] a (ByteBuffer.listSource (payload ++ [10]))).1 =
      .ok (.refused .different) := by decide +kernel

-- Matching raw bytes is not validity of the byte-wire encoding.
example : run 1 0 0 [] [] ([255] : List UInt8).toByteArray (ByteBuffer.listSource [255]) =
    (.ok (.restored .malformed),29) := by decide +kernel

example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    (run 6 0 0 [] [([],[],[])] payload.toByteArray (ByteBuffer.listSource payload)).1 =
      .ok (.restored .limited) := by decide +kernel

example :
    let payload := ByteWire.encode (RowCheckpoint.encode (ChunkedReference.initial 0 []))
    let source : ByteSource.Source := fun i => match payload[i]? with
      | some x => .byte x
      | none => .failed 23
    run 6 0 0 [] [] payload.toByteArray source = (.error (.failed 6 23),12) := by
  decide +kernel

-- Source budget exhaustion stays a refusal, even if buffered prefix matches.
example : run 1 0 0 [] [] ([48] : List UInt8).toByteArray (fun _ => .byte 48) =
    (.ok (.refused .limited),7) := by decide +kernel

-- Reception must finish before comparison: a later error outranks a visible
-- prefix mismatch under the existing policy. Reuse does not change that policy.
example :
    let source : ByteSource.Source := fun i => if i = 0 then .byte 49 else .failed 17
    run 1 0 0 [] [] ([48] : List UInt8).toByteArray source =
      (.error (.failed 1 17),7) := by decide +kernel
