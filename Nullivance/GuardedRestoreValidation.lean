import Nullivance.RecognitionGuardedRestore

open Nullivance.Recognition
open Nullivance.Recognition.GuardedRestore

#print axioms refusal_exact
#print axioms stop_exact
#print axioms verified_exact
#print axioms restored_buffer_iff
#print axioms restored_source_iff
#print axioms refusal_iff
#print axioms error_iff
#print axioms cost_bound
#print axioms rejected_cost_bound
#print axioms resume

example : run 0 0 0 [] [] ByteArray.empty (fun _ => .pending) =
    (.error (.pending 0),6) ∧
    run 0 0 0 [] [] ByteArray.empty (fun _ => .failed 17) =
      (.error (.failed 0 17),6) ∧
    run 0 0 0 [] [] ByteArray.empty (fun _ => .eof) =
      (.ok (.restored (.checked none)),26) := by decide +kernel

-- No checkpoint/history processing on disagreement, even with malformed history.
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
      (.ok (.restored (.checked (some st))),166) := by decide +kernel

-- A locally restorable truncated checkpoint cannot bypass source disagreement.
example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    let a := payload.toByteArray
    (ByteBuffer.restore 7 0 0 [] [] a).1 = .ok (.checked (some st)) ∧
    (run 7 0 0 [] [] a (ByteBuffer.listSource (payload ++ [10]))).1 =
      .ok (.refused .different) := by decide +kernel

-- Agreement permits validation, not automatic acceptance.
example : run 1 0 0 [] [] ([255] : List UInt8).toByteArray (ByteBuffer.listSource [255]) =
    (.ok (.restored .malformed),36) := by decide +kernel

-- Distinguish refusal before restoration from a downstream history-cap refusal.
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
