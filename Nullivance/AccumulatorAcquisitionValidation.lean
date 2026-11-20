import Nullivance.RecognitionAccumulatorAcquisition

open Nullivance.Recognition
open Nullivance.Recognition.AccumulatorAcquisition

#print axioms export_exact
#print axioms prefix_attach
#print axioms prefix_drain
#print axioms loop_result
#print axioms loop_reads
#print axioms loop_bounds
#print axioms check_result
#print axioms check_reads
#print axioms checked_payload_iff
#print axioms check_bounds
#print axioms run_result
#print axioms run_bound
#print axioms restored_source_iff
#print axioms resume

example : exportBytes [3,2,1] [9] 4 5 7 =
    ⟨.ok (.verified [1,2,3,9]),4,8,14⟩ := by decide +kernel

-- Ordered payload, including all temporary AND export nodes.
example : check 3 ([1,2,3] : List UInt8).toByteArray (ByteBuffer.listSource [1,2,3]) =
    ⟨.ok (.verified [1,2,3]),4,6,51⟩ := by decide +kernel

example : check 0 ByteArray.empty (fun _ => .eof) = ⟨.ok (.verified []),1,0,12⟩ ∧
    check 0 ByteArray.empty (fun _ => .pending) = ⟨.error (.pending 0),1,0,7⟩ := by
  decide +kernel

example : check 0 ([48] : List UInt8).toByteArray (fun _ => .failed 23) =
    ⟨.ok .limited,0,0,3⟩ := by decide +kernel

-- Rejection after a matching prefix does NOT erase its allocation charge.
example :
    let a := ([48,48,48] : List UInt8).toByteArray
    check 3 a (ByteBuffer.listSource [49,48,48]) = ⟨.ok .different,4,0,24⟩ ∧
    check 3 a (ByteBuffer.listSource [48,48,49]) = ⟨.ok .different,4,2,40⟩ ∧
    (RoutedAcquisition.check 3 a (ByteBuffer.listSource [48,48,49])).made = 0 := by
  decide +kernel

example :
    let a := ([48] : List UInt8).toByteArray
    let source : ByteSource.Source := fun i => if i = 0 then .byte 48 else .failed 17
    check 1 a source = ⟨.error (.failed 1 17),2,1,18⟩ ∧
    (RoutedAcquisition.check 1 a source).made = 0 := by decide +kernel

example :
    let a := ([48] : List UInt8).toByteArray
    let source : ByteSource.Source := fun i => if i = 0 then .byte 49 else .pending
    check 1 a source = ⟨.error (.pending 1),2,0,18⟩ ∧
    check 1 a (fun _ => .byte 48) = ⟨.ok .limited,2,1,18⟩ := by decide +kernel

-- A complete shorter source discards its stored matching prefix without export.
example : check 3 ([48,49,48] : List UInt8).toByteArray (ByteBuffer.listSource [48,49]) =
    ⟨.ok .different,3,2,34⟩ := by decide +kernel

example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    let source := ByteBuffer.listSource payload
    check 6 payload.toByteArray source = ⟨.ok (.verified payload),7,12,90⟩ ∧
    run 6 0 0 [] [] payload.toByteArray source = (.ok (.restored (.checked (some st))),165) ∧
    RoutedAcquisition.run 6 0 0 [] [] payload.toByteArray source =
      (.ok (.restored (.checked (some st))),158) := by decide +kernel

example : run 1 0 0 [] [] ([255] : List UInt8).toByteArray (ByteBuffer.listSource [255]) =
    (.ok (.restored .malformed),35) ∧
    run 0 0 0 [] [] ByteArray.empty (fun _ => .eof) =
      (.ok (.restored (.checked none)),25) := by decide +kernel

example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    (run 7 0 0 [] [] payload.toByteArray (ByteBuffer.listSource (payload++[10]))).1 =
      .ok (.refused .different) ∧
    (run 6 0 0 [] [([],[],[])] payload.toByteArray (ByteBuffer.listSource payload)).1 =
      .ok (.restored .limited) := by decide +kernel
