import Nullivance.RecognitionRoutedAcquisition

open Nullivance.Recognition
open Nullivance.Recognition.RoutedAcquisition

#print axioms attach_refines
#print axioms drain_refines
#print axioms old_byte
#print axioms scan_refines
#print axioms scan_result
#print axioms scan_reads
#print axioms scan_made
#print axioms scan_work_le
#print axioms check_refines
#print axioms checked_payload_iff
#print axioms check_made
#print axioms check_bounds
#print axioms run_result
#print axioms run_work_le
#print axioms restored_source_iff
#print axioms run_bound
#print axioms resume

example : check 0 ByteArray.empty (fun _ => .eof) = ⟨.ok (.verified []),1,0,11⟩ ∧
    check 0 ByteArray.empty (fun _ => .pending) = ⟨.error (.pending 0),1,0,7⟩ := by
  decide +kernel

-- Total checker costs include the routing branch and the consumed mismatch byte.
example :
    let a := ([48,48,48] : List UInt8).toByteArray
    let source := ByteBuffer.listSource [49,48,48]
    check 3 a source = ⟨.ok .different,4,0,24⟩ ∧
    FusedAcquisition.check 3 a source = ⟨.ok .different,4,0,30⟩ := by decide +kernel

example :
    let a := ([48,48,48] : List UInt8).toByteArray
    let source := ByteBuffer.listSource [48,48,49]
    check 3 a source = ⟨.ok .different,4,0,40⟩ ∧
    FusedAcquisition.check 3 a source = ⟨.ok .different,4,0,42⟩ := by decide +kernel

example : check 0 ([48] : List UInt8).toByteArray (fun _ => .failed 23) =
    ⟨.ok .limited,0,0,3⟩ := by decide +kernel

-- Not strictly cheaper on every input: an immediate stop after mismatch ties.
example :
    let a := ([48] : List UInt8).toByteArray
    let source : ByteSource.Source := fun i => if i = 0 then .byte 49 else .failed 17
    check 1 a source = ⟨.error (.failed 1 17),2,0,18⟩ ∧
    FusedAcquisition.check 1 a source = ⟨.error (.failed 1 17),2,0,18⟩ := by decide +kernel

example :
    let source : ByteSource.Source := fun i => if i = 0 then .byte 49 else .pending
    check 1 ([48] : List UInt8).toByteArray source = ⟨.error (.pending 1),2,0,18⟩ ∧
    check 1 ([48] : List UInt8).toByteArray (fun _ => .byte 49) =
      ⟨.ok .limited,2,0,18⟩ := by decide +kernel

example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    let source := ByteBuffer.listSource payload
    check 6 payload.toByteArray source = ⟨.ok (.verified payload),7,6,83⟩ ∧
    run 6 0 0 [] [] payload.toByteArray source = (.ok (.restored (.checked (some st))),158) ∧
    FusedAcquisition.run 6 0 0 [] [] payload.toByteArray source =
      (.ok (.restored (.checked (some st))),159) := by decide +kernel

example : run 1 0 0 [] [] ([255] : List UInt8).toByteArray (ByteBuffer.listSource [255]) =
    (.ok (.restored .malformed),33) ∧
    run 0 0 0 [] [] ByteArray.empty (fun _ => .eof) =
      (.ok (.restored (.checked none)),24) := by decide +kernel

example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    (run 7 0 0 [] [] payload.toByteArray (ByteBuffer.listSource (payload++[10]))).1 =
      .ok (.refused .different) ∧
    (run 6 0 0 [] [([],[],[])] payload.toByteArray (ByteBuffer.listSource payload)).1 =
      .ok (.restored .limited) := by decide +kernel

-- Complete source shorter than candidate: the EOF test still rejects it.
example : (check 2 ([48,49] : List UInt8).toByteArray (ByteBuffer.listSource [48])).result =
    .ok .different := by decide +kernel
