import Nullivance.RecognitionAllocationTrace

open Nullivance.Recognition
open AllocationTrace AccumulatorAcquisition

#print axioms matched_bound
#print axioms loop_made
#print axioms check_made
#print axioms rejected_made
#print axioms verified_made
#print axioms loop_verified_length
#print axioms verified_twice

example : matched ([1,2,3] : List UInt8).toByteArray
    (ByteBuffer.listSource [1,2,9,3]) 4 0 = 2 := by decide +kernel

example : matched ([1,2,3] : List UInt8).toByteArray
    (ByteBuffer.listSource [1,2,3]) 1 0 = 1 := by decide +kernel

example : admittedMatches 1 ([1,2,3] : List UInt8).toByteArray
    (ByteBuffer.listSource [1,2,3]) = 0 := by decide +kernel

example : let a := ([1,2,3] : List UInt8).toByteArray
    (check 3 a (ByteBuffer.listSource [1,2,3])).made = 6 ∧
    (check 3 a (ByteBuffer.listSource [1,2])).made = 2 ∧
    (check 3 a (ByteBuffer.listSource [9,2,3])).made = 0 := by decide +kernel

example : let a := ([1,2] : List UInt8).toByteArray
    let s : ByteSource.Source := fun i => if i = 0 then .byte 1 else .pending
    (check 2 a s).made = 1 ∧ outputLength (check 2 a s).result = 0 := by decide +kernel

example : let a := ([1,2] : List UInt8).toByteArray
    let s : ByteSource.Source := fun i => if i = 0 then .byte 1 else .failed 8
    (check 2 a s).made = 1 ∧ outputLength (check 2 a s).result = 0 := by decide +kernel

-- Prefix trace stops at mismatch, but the real checker still observes later failure.
example : let a := ([1,2,3] : List UInt8).toByteArray
    let s : ByteSource.Source := fun i => if i = 0 then .byte 1 else
      if i = 1 then .byte 9 else .failed 8
    matched a s 3 0 = 1 ∧ check 3 a s = ⟨.error (.failed 2 8),3,1,29⟩ := by
  decide +kernel

example : outputLength (check 0 ByteArray.empty (fun _ => .eof)).result = 0 ∧
    (check 0 ByteArray.empty (fun _ => .eof)).result = .ok (.verified []) := by decide +kernel

example : (loop ([1] : List UInt8).toByteArray (ByteBuffer.listSource [1])
    1 0 [9,8] 4 7 5).made = 11 := by decide +kernel
