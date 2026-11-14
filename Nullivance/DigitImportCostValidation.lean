import Nullivance.RecognitionDigitImportCost

open Nullivance.Recognition
open Nullivance.Recognition.DigitImportCost

#print axioms cmp_spec
#print axioms fields_spec
#print axioms fields_self
#print axioms row_spec
#print axioms row_canonical
#print axioms block_spec
#print axioms block_canonical
#print axioms block_linear
#print axioms rejected_head
#print axioms allFalse_sharp

-- Zero charged digits is not zero runtime: an empty allowance fails the tag test.
example : block 0 [([],[],[]),expectedContactRow 1 true] = (none,0) := by decide +kernel
example : block 0 [expectedContactRow 0 false] = (some [false],7) := by decide +kernel
example : block 0 [expectedContactRow 0 true,([],[],[])] = (none,5) := by decide +kernel
example : DigitImportCost.cmp [true,false,true] [true,true,true] = (false,2) := by decide +kernel
example : DigitImportCost.cmp [true] [true,false] = (false,1) := by decide +kernel
