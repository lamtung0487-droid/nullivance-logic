import Nullivance.RecognitionBoundedReceive

open Nullivance.Recognition
open Nullivance.Recognition.BoundedReceive

#print axioms complete_iff
#print axioms reads_bound
#print axioms made_bound
#print axioms complete_cost
#print axioms limited_cost
#print axioms always_present
#print axioms window_congr
#print axioms restore_bound
#print axioms received_result
#print axioms admitted_result
#print axioms resume

example : receive (fun _ => none) 0 0 = ⟨.complete [],1,0⟩ ∧
    receive (fun _ => some true) 0 0 = ⟨.limited,1,0⟩ := by decide +kernel

example :
    let src : Source := fun i => ([true,false] : List Bool)[i]?
    receive src 2 0 = ⟨.complete [true,false],3,2⟩ ∧
    receive src 1 0 = ⟨.limited,2,0⟩ := by decide +kernel

example : receive (fun _ => some true) 5 0 = ⟨.limited,6,0⟩ := by decide +kernel

-- A declared EOF hides later source values; this is not physical EOF authentication.
example :
    let src : Source := fun i => if i = 0 then none else some false
    receive src 5 0 = ⟨.complete [],1,0⟩ ∧ src 1 = some false := by decide +kernel

example : receive (fun i => ([true,false] : List Bool)[i]?) 1 1 =
    ⟨.complete [false],2,1⟩ := by decide +kernel

example :
    let s := ChunkedReference.initial 0 []
    let src : Source := fun i => (RowCheckpoint.encode s)[i]?
    restore 6 0 0 [] [] src = (.checked (some s),43) ∧
    restore 5 0 0 [] [] src = (.limited,7) := by decide +kernel

example : restore 0 0 0 [] [] (fun _ => none) = (.checked none,9) := by decide +kernel

example :
    let src : Source := fun i => (RowCheckpoint.encode (ChunkedReference.initial 0 []))[i]?
    restore 6 1 0 [] [([],[],[])] src = (.checked none,54) := by decide +kernel
