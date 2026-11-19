import Nullivance.RecognitionFusedAcquisition

open Nullivance.Recognition
open Nullivance.Recognition.FusedAcquisition

#print axioms same_nil
#print axioms same_cons
#print axioms test_bounds
#print axioms scan_result
#print axioms scan_reads
#print axioms scan_made
#print axioms scan_work_bound
#print axioms receive_made
#print axioms scan_made_le
#print axioms check_result
#print axioms checked_payload_iff
#print axioms check_made
#print axioms check_reads
#print axioms drain_independent
#print axioms check_bounds
#print axioms run_result
#print axioms run_bound
#print axioms resume

example : check 0 ByteArray.empty (fun _ => .eof) =
    ⟨.ok (.verified []),1,0,12⟩ ∧
    check 0 ByteArray.empty (fun _ => .pending) =
      ⟨.error (.pending 0),1,0,7⟩ := by decide +kernel

-- A mismatch needs no output payload nodes, but EOF is still observed.
example : check 1 ([48] : List UInt8).toByteArray (ByteBuffer.listSource [49]) =
    ⟨.ok .different,2,0,20⟩ ∧
    (ByteSource.receive (ByteBuffer.listSource [49]) 1 0).made = 1 := by decide +kernel

example : check 0 ([48] : List UInt8).toByteArray (fun _ => .failed 19) =
    ⟨.ok .limited,0,0,3⟩ := by decide +kernel

-- A later error or pending status still wins over an earlier mismatch.
example :
    let a := ([48] : List UInt8).toByteArray
    let err : ByteSource.Source := fun i => if i = 0 then .byte 49 else .failed 17
    let pending : ByteSource.Source := fun i => if i = 0 then .byte 49 else .pending
    check 1 a err = ⟨.error (.failed 1 17),2,0,18⟩ ∧
    check 1 a pending = ⟨.error (.pending 1),2,0,18⟩ := by decide +kernel

-- No EOF: refuse at the old byte cap, not at the first mismatch.
example : check 1 ([48] : List UInt8).toByteArray (fun _ => .byte 49) =
    ⟨.ok .limited,2,0,18⟩ := by decide +kernel

example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    check 6 payload.toByteArray (ByteBuffer.listSource payload) =
      ⟨.ok (.verified payload),7,6,84⟩ ∧
    run 6 0 0 [] [] payload.toByteArray (ByteBuffer.listSource payload) =
      (.ok (.restored (.checked (some st))),159) := by decide +kernel

-- Agreement still does not establish valid encoding or valid history.
example : run 1 0 0 [] [] ([255] : List UInt8).toByteArray (ByteBuffer.listSource [255]) =
    (.ok (.restored .malformed),34) ∧
    run 0 0 0 [] [] ByteArray.empty (fun _ => .eof) =
      (.ok (.restored (.checked none)),25) := by decide +kernel

-- Prefix-match and suffix-mismatch both avoid constructing ANY output nodes.
example :
    let a := ([48,48,48] : List UInt8).toByteArray
    check 3 a (ByteBuffer.listSource [49,48,48]) = ⟨.ok .different,4,0,30⟩ ∧
    check 3 a (ByteBuffer.listSource [48,48,49]) = ⟨.ok .different,4,0,42⟩ ∧
    (ByteSource.receive (ByteBuffer.listSource [48,48,49]) 3 0).made = 3 := by
  decide +kernel

example :
    let st := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode st)
    (run 7 0 0 [] [] payload.toByteArray (ByteBuffer.listSource (payload++[10]))).1 =
      .ok (.refused .different) ∧
    (run 6 0 0 [] [([],[],[])] payload.toByteArray (ByteBuffer.listSource payload)).1 =
      .ok (.restored .limited) := by decide +kernel

-- Not a universal cost-reduction theorem: speculative comparison plus the
-- more explicit control-flow charges can exceed the old receive-first counter.
example :
    let a := ([48] : List UInt8).toByteArray
    let s : ByteSource.Source := fun i => if i = 0 then .byte 49 else .failed 17
    (check 1 a s).work = 18 ∧ (ReusedRestore.check 1 a s).2 = 6 := by decide +kernel
