import Nullivance.RecognitionByteSource

open Nullivance.Recognition
open Nullivance.Recognition.ByteSource

#print axioms complete_iff
#print axioms bounds
#print axioms stop_origin
#print axioms all_bytes_limited
#print axioms receive_lift
#print axioms restore_bound
#print axioms stop_bypasses
#print axioms stop_bound
#print axioms malformed_iff
#print axioms lift_restore_result
#print axioms lift_complete_cost
#print axioms resume

def finiteSource (bytes : List UInt8) : Source := fun i =>
  match bytes[i]? with
  | some x => .byte x
  | none => .eof

example : receive (fun _ => .eof) 0 0 = ⟨.ok (.complete []),1,0⟩ ∧
    receive (fun _ => .byte 255) 0 0 = ⟨.ok .limited,1,0⟩ ∧
    receive (fun _ => .pending) 0 0 = ⟨.error (.pending 0),1,0⟩ ∧
    receive (fun _ => .failed 17) 0 0 = ⟨.error (.failed 0 17),1,0⟩ := by
  decide +kernel

-- Raw receipt is not byte validity: 255 is retained until decoding.
example : receive (finiteSource [48,255]) 2 0 =
    ⟨.ok (.complete [48,255]),3,2⟩ := by decide +kernel

-- The same invalid first byte yields three different, policy-correct outcomes.
example :
    restore 1 0 0 [] [] (fun i => if i = 0 then .byte 255 else .pending) =
      (.error (.pending 1),3) ∧
    restore 1 0 0 [] [] (fun i => if i = 0 then .byte 255 else .failed 255) =
      (.error (.failed 1 255),3) ∧
    restore 1 0 0 [] [] (finiteSource [255]) = (.ok .malformed,12) := by
  decide +kernel

example : receive (fun _ => .failed 73) 5 9 = ⟨.error (.failed 9 73),1,0⟩ ∧
    receive (fun _ => .byte 48) 3 0 = ⟨.ok .limited,4,0⟩ := by decide +kernel

example :
    let s := ChunkedReference.initial 0 []
    let src := finiteSource (ByteWire.encode (RowCheckpoint.encode s))
    restore 6 0 0 [] [] src = (.ok (.checked (some s)),87) := by decide +kernel

-- Correct payload followed by an error does not become a complete snapshot.
example :
    let payload := ByteWire.encode (RowCheckpoint.encode (ChunkedReference.initial 0 []))
    let src : Source := fun i => match payload[i]? with
      | some x => .byte x
      | none => .failed 17
    restore 6 0 0 [] [] src = (.error (.failed 6 17),8) := by decide +kernel

example :
    let payload := ByteWire.encode (RowCheckpoint.encode (ChunkedReference.initial 0 []))
    (restore 7 0 0 [] [] (finiteSource (payload ++ [10]))).1 = .ok .malformed ∧
    (restore 6 0 0 [] [] (finiteSource (payload ++ [10]))).1 = .ok .limited := by
  decide +kernel

example : (restore 0 0 0 [] [] (finiteSource [])).1 = .ok (.checked none) ∧
    restore 0 0 0 [] [] (finiteSource [255]) = (.ok .limited,2) := by
  decide +kernel
