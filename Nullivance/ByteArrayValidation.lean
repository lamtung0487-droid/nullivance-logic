import Nullivance.RecognitionByteArray

open Nullivance.Recognition
open Nullivance.Recognition.ByteBuffer

#print axioms source_eq_list
#print axioms eof_iff
#print axioms receive_suffix
#print axioms receive_exact
#print axioms probe_erases
#print axioms probe_bound
#print axioms receive_erases
#print axioms access_bound
#print axioms access_accounting
#print axioms access_exact
#print axioms restore_result
#print axioms finite_result
#print axioms restore_exact
#print axioms restore_bound
#print axioms resume

-- Buffer exhaustion differs from a stored zero byte.
example : source ([0] : List UInt8).toByteArray 0 = .byte 0 ∧
    source ([0] : List UInt8).toByteArray 1 = .eof ∧
    source ([0] : List UInt8).toByteArray 100 = .eof := by decide +kernel

example : receive ByteArray.empty 0 0 = (⟨.ok (.complete []),1,0⟩,2) ∧
    receive ([48] : List UInt8).toByteArray 0 0 = (⟨.ok .limited,1,0⟩,3) := by
  decide +kernel

example : receive ([48,49] : List UInt8).toByteArray 2 0 =
    (⟨.ok (.complete [48,49]),3,2⟩,8) ∧
    receive ([48,49] : List UInt8).toByteArray 1 0 =
    (⟨.ok .limited,2,0⟩,6) := by decide +kernel

example : receive ([48,49] : List UInt8).toByteArray 1 1 =
    (⟨.ok (.complete [49]),2,1⟩,5) ∧
    receive ([48,49] : List UInt8).toByteArray 1 99 =
    (⟨.ok (.complete []),1,0⟩,2) := by decide +kernel

example : restore 1 0 0 [] [] ([255] : List UInt8).toByteArray =
    (.ok .malformed,15) ∧
    restore 0 0 0 [] [] ([255] : List UInt8).toByteArray =
    (.ok .limited,4) := by decide +kernel

example :
    let s := ChunkedReference.initial 0 []
    restore 6 0 0 [] [] (ByteWire.encode (RowCheckpoint.encode s)).toByteArray =
      (.ok (.checked (some s)),100) := by decide +kernel

-- A bounded copy that omits trailing data can change the verdict. Buffer
-- exhaustion is not evidence that the external data ended at that boundary.
example :
    let s := ChunkedReference.initial 0 []
    let payload := ByteWire.encode (RowCheckpoint.encode s)
    (restore 7 0 0 [] [] payload.toByteArray).1 = .ok (.checked (some s)) ∧
    (restore 7 0 0 [] [] (payload ++ [10]).toByteArray).1 = .ok .malformed := by
  decide +kernel

example : (restore 0 0 0 [] [] ByteArray.empty).1 = .ok (.checked none) := by
  decide +kernel
