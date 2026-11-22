import Nullivance.RecognitionJointAppendHistory
open Nullivance.Recognition Nullivance.Recognition.JointAppend
#print axioms merge_cost
#print axioms check_spec
#print axioms append_eq
#print axioms update_ok
#print axioms update_reject
#print axioms report_cost
#print axioms updated_eq_batch
#print axioms diagnose_eq
#print axioms pack_cells
#print axioms feasible_source
#print axioms conflict_source
#print axioms evidence_persists
#print axioms evidence_refutes
#print axioms current_eq
#print axioms retained_good
#print axioms live_clash

private def a : ByteTable.Bytes := #[20,0,40,100]
private def b : ByteTable.Bytes := #[60,0,80,100]
private def c : ByteTable.Bytes := #[70,0,90,100]
private def touch : ByteTable.Bytes := #[40,25,70,75]
private def invalid : ByteTable.Bytes := #[70,0,60,100]
private def s := (update (init 1) a).1
private def t := (update s b).1
#guard (update (init 1) a).2 == (.feasible [(20,40),(0,100)],20)
#guard (update s touch).2 == (.feasible [(40,40),(25,75)],24)
#guard (update s b).2 == (.conflict ⟨0,0,1,0,0,2,60,40⟩,28)
#guard (update t c).2 == (.conflict ⟨0,0,2,0,0,2,70,40⟩,28)
#guard (update t b).2 == (.conflict ⟨0,0,1,0,0,2,60,40⟩,28)
#guard update t invalid == (t,.invalidRow,10)
#guard update t #[1] == (t,.badLength,2)
#guard update t #[0,0,101,100] == (t,.invalidRow,10)
#guard Current 1 [a,invalid,#[1],b] == t
#guard (update (init 0) #[]).2 == (.feasible [],2)
#guard (report (init 1)).1 == .feasible [(0,100),(0,100)]
#guard ((JointMeasurements.run (pack 1 [a,b])).1) == .conflict ⟨0,0,1,0,5,7,60,40⟩
#guard ((JointMeasurements.run (pack 1 [a,b,b])).1) == .conflict ⟨0,0,1,0,5,9,60,40⟩
#guard (update (Current 2 [#[0,0,0,80,100,100,100,90]]) #[0,0,0,10,100,100,100,20]).2 ==
  (.conflict ⟨1,1,0,1,3,7,80,20⟩,46)
