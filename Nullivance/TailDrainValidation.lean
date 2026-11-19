import Nullivance.RecognitionTailDrain

open Nullivance.Recognition
open Nullivance.Recognition.TailDrain

#print axioms loop_exact
#print axioms drain_exact
#print axioms result_eq
#print axioms reads_eq
#print axioms mismatch_handoff
#print axioms no_payload
#print axioms work_exact
#print axioms reads_positive
#print axioms bounds
#print axioms old_work
#print axioms saved_work
#print axioms work_le
#print axioms stop_origin
#print axioms all_bytes_limited

-- Even zero byte budget observes the current event; EOF is not a byte.
example : drain (fun _ => .eof) 0 7 = ⟨.ok .different,1,0,3⟩ ∧
    drain (fun _ => .byte 48) 0 7 = ⟨.ok .limited,1,0,3⟩ := by decide +kernel

example : drain (fun _ => .pending) 0 7 = ⟨.error (.pending 7),1,0,3⟩ ∧
    drain (fun _ => .failed 23) 0 7 = ⟨.error (.failed 7 23),1,0,3⟩ := by decide +kernel

example :
    let source := ByteBuffer.listSource [48,49,48]
    drain source 3 0 = ⟨.ok .different,4,0,12⟩ ∧
    FusedAcquisition.scan ByteArray.empty source 3 0 false =
      ⟨.ok .different,4,0,20⟩ := by decide +kernel

example :
    let source := ByteBuffer.listSource [48,49,48]
    drain source 2 0 = ⟨.ok .limited,3,0,9⟩ ∧
    FusedAcquisition.scan ByteArray.empty source 2 0 false =
      ⟨.ok .limited,3,0,13⟩ := by decide +kernel

-- Source indices need not start at zero; preserve the actual stop location.
example :
    let source : ByteSource.Source := fun i => if i < 7 then .byte 255 else .failed 23
    drain source 3 4 = ⟨.error (.failed 7 23),4,0,12⟩ ∧
    FusedAcquisition.scan ByteArray.empty source 3 4 false =
      ⟨.error (.failed 7 23),4,0,18⟩ := by decide +kernel

example :
    let source : ByteSource.Source := fun i => if i < 2 then .byte 49 else .pending
    drain source 3 0 = ⟨.error (.pending 2),3,0,9⟩ := by decide +kernel

example :
    let a := ([48] : List UInt8).toByteArray
    let source : ByteSource.Source := fun i => if i = 0 then .byte 49 else .failed 17
    (FusedAcquisition.byteTest a 0 49).1 = false ∧
    (FusedAcquisition.scan a source 1 0 true).result = .error (.failed 1 17) ∧
    drain source 0 1 = ⟨.error (.failed 1 17),1,0,3⟩ := by decide +kernel

example : loop (ByteBuffer.listSource [48,49]) 2 0 7 11 =
    ⟨.ok .different,10,0,20⟩ := by decide +kernel

example : drain (fun _ => .byte 48) 100 0 =
    ⟨.ok .limited,101,0,303⟩ := by decide +kernel

-- The drain is NOT a substitute for checking whether a candidate matches.
example :
    let payload := ByteWire.encode (RowCheckpoint.encode (ChunkedReference.initial 0 []))
    let source := ByteBuffer.listSource payload
    (FusedAcquisition.check 6 payload.toByteArray source).result = .ok (.verified payload) ∧
    drain source 6 0 = ⟨.ok .different,7,0,21⟩ := by decide +kernel

-- Immediate errors save no charged work; immediate EOF saves two branches.
example :
    (FusedAcquisition.scan ByteArray.empty (fun _ => .failed 17) 5 0 false).work = 3 ∧
    (drain (fun _ => .failed 17) 5 0).work = 3 ∧
    (FusedAcquisition.scan ByteArray.empty (fun _ => .eof) 5 0 false).work = 5 ∧
    (drain (fun _ => .eof) 5 0).work = 3 := by decide +kernel
