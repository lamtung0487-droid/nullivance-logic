import Nullivance.RecognitionByteTable
import Nullivance.RecognitionAlternativeBoxes
import Nullivance.RecognitionCorrelatedFrame

open Nullivance.Syntax Nullivance.Semantics Nullivance.Continuous Nullivance.Recognition
open AlternativeBoxes FormulaBox CompatibleSet

#print axioms ByteTable.table_shape
#print axioms ByteTable.scalar_size
#print axioms ByteTable.payload_offsets
#print axioms ByteTable.source_cell
#print axioms ByteTable.decoded_iff
#print axioms ByteTable.decoded_spec
#print axioms ByteTable.cost_framed
#print axioms ByteTable.cost_rejections
#print axioms AlternativeBoxes.forcing_iff
#print axioms AlternativeBoxes.all_iff_ends
#print axioms AlternativeBoxes.exact_iff_ends
#print axioms AlternativeBoxes.exact_iff_row_patterns

#guard ByteTable.run #[] == (.shortHeader,1)
#guard ByteTable.run #[1,1] == (.shortHeader,1)
#guard ByteTable.run #[1,1,50,0] == (.badLength,3)
#guard ByteTable.run #[0,0,50,0] == (.badLength,3)
#guard ByteTable.run #[0,0,101] == (.badThreshold,4)
#guard ByteTable.run #[0,2,50] == (.decoded .empty,4)
#guard ByteTable.run #[2,0,50] == (.decoded (.checked (.exactRows 0 0)),8)
#guard (ByteTable.run #[1,1,50,0,101]).1 == .decoded .badValue
#guard ByteTable.run #[2,1,50,0,100,100,0] ==
  (.decoded (.checked (.separator .Tpos (.disj (.neg (.atom 0)) (.atom 0)))),55)
#guard (ByteTable.run #[2,1,25,0,100,25,75]).1 == .decoded (.checked (.exactRows 0 1))

private noncomputable def uncertain : Box where
  lower := fun _ => (49/100,0)
  upper := fun _ => (51/100,0)
  lower_mem := by intro; norm_num [InSquare,InUnit]
  upper_mem := by intro; norm_num [InSquare,InUnit]
  ordered := by intro; constructor <;> norm_num

private theorem straddles :
    (¬ Certifies uncertain (1/2) .Tpos (.atom 0)) ∧
    (¬ Certifies uncertain (1/2) .Tneg (.atom 0)) := by
  norm_num [certifies_iff,uncertain,endpoint,evalC,Holds]

-- Two alternative noisy rows, each of positive area on the observed atom.
private noncomputable def pairBox (alt : Bool) : Box where
  lower := fun _ => if alt then (0,3/4) else (3/4,0)
  upper := fun _ => if alt then (1/4,1) else (1,1/4)
  lower_mem := by intro; cases alt <;> norm_num [InSquare,InUnit]
  upper_mem := by intro; cases alt <;> norm_num [InSquare,InUnit]
  ordered := by intro; cases alt <;> constructor <;> norm_num

private theorem noisy_correlation :
    Forces (worlds pairBox) (fun v => Holds (1/2) .Tpos (evalC v CorrelatedFrame.disjunction)) ∧
    ¬ Certifies CorrelatedFrame.squareBox (1/2) .Tpos CorrelatedFrame.disjunction := by
  refine ⟨(forcing_iff ..).2 ⟨inferInstance,?_⟩,CorrelatedFrame.box_misses_positive⟩
  intro i
  cases i <;> norm_num [pairBox,endpoint,CorrelatedFrame.disjunction,Holds,evalC,disj2,neg2]

#print axioms straddles
#print axioms noisy_correlation
