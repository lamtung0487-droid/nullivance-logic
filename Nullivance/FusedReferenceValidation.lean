import Nullivance.RecognitionFusedReference

open Nullivance.Recognition
open Nullivance.Recognition.FusedReference

#print axioms finish_cons
#print axioms finish_batch
#print axioms invariant
#print axioms batch_equiv
#print axioms matched_iff
#print axioms invalid_iff
#print axioms zero_bound
#print axioms canonical_comparisons
#print axioms sharp

example : run [true] [] [] = ⟨.matched,0,0,0,0⟩ := by decide +kernel
example : (run [true] [] [true]).verdict = .mismatch := by decide +kernel
example : (run [true] [expectedContactRow 0 false] []).verdict = .mismatch := by
  decide +kernel
example : run [true] [expectedContactRow 0 false] [false] =
    ⟨.matched,1,3,7,1⟩ := by decide +kernel

-- Previously observed mismatch must not hide a later invalid row.
example :
    let xs := [expectedContactRow 0 true,([],[],[])]
    (run [true] xs [false,false]).verdict = .invalid ∧
    (run [true] xs [false,false]).comparisons = 1 ∧
    (ReferenceImport.check [true] xs [false,false]).comparisons = 0 := by decide +kernel

-- Fusing preserves verdict and validation work, not the comparator's short circuit.
example :
    let xs := encodeContactBlock 0 [true,true]
    (run [true] xs [false,false]).verdict = .mismatch ∧
    (run [true] xs [false,false]).comparisons = 2 ∧
    (ReferenceImport.check [true] xs [false,false]).comparisons = 1 := by decide +kernel

example : (run (Nat.bits 7) [expectedContactRow 6 false] [false]).built = 5 := by
  decide +kernel
