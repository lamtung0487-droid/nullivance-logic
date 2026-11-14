import Nullivance.RecognitionSeededImport

open Nullivance.Recognition
open Nullivance.Recognition.SeededImport

#print axioms step_reference
#print axioms reference
#print axioms work
#print axioms accepts
#print axioms zero_bound
#print axioms seed_bound
#print axioms canonical_visits
#print axioms encode_length
#print axioms sharp

example : run [true] [] = ⟨some [],0,0,0⟩ := by decide +kernel
example : run [true] [([],[],[]),expectedContactRow 1 true] =
    ⟨none,1,3,0⟩ := by decide +kernel
example : run [true] [expectedContactRow 0 true,([],[],[])] =
    ⟨none,2,5,5⟩ := by decide +kernel
example : run [true] [expectedContactRow 0 false] =
    ⟨some [false],1,3,7⟩ := by decide +kernel
-- A single late row crosses a long carry and violates a naive 3*visits bound.
example : (run (Nat.bits 7) [expectedContactRow 6 false]).built = 5 ∧
    (run (Nat.bits 7) [expectedContactRow 6 false]).visits = 1 := by decide +kernel
example : (run [true] (encodeContactBlock 0 [false,false,false])).built = 9 := by
  decide +kernel
