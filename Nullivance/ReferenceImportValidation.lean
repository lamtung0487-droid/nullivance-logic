import Nullivance.RecognitionReferenceImport

open Nullivance.Recognition
open Nullivance.Recognition.ReferenceImport

#print axioms validation_preserved
#print axioms matched_iff
#print axioms invalid_iff
#print axioms mismatch_iff
#print axioms source_iff
#print axioms comparisons_bound
#print axioms matched_comparisons
#print axioms zero_bound
#print axioms sharp
#print axioms matched_not_authentication

example : (check [true] [] []).verdict = .matched := by decide +kernel
example : (check [true] [] [false]).verdict = .mismatch ∧
    (check [true] [] [false]).comparisons = 0 := by decide +kernel
example : (check [true] [expectedContactRow 0 true] [false]).verdict = .mismatch ∧
    (check [true] [expectedContactRow 0 true] [false]).comparisons = 1 := by decide +kernel
example : (check [true] [expectedContactRow 0 false] []).verdict = .mismatch := by
  decide +kernel
example : (check [true] [expectedContactRow 0 true,([],[],[])] [true,false]).verdict =
    .invalid ∧ (check [true] [expectedContactRow 0 true,([],[],[])] [true,false]).comparisons =
    0 := by decide +kernel
example : charged (check [true] [expectedContactRow 0 false] [false]) = 11 := by
  decide +kernel
