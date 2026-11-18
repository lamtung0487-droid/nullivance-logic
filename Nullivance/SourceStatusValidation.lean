import Nullivance.RecognitionSourceStatus

open Nullivance.Recognition
open Nullivance.Recognition.SourceStatus

#print axioms complete_iff
#print axioms bounds
#print axioms stop_origin
#print axioms lift_exact
#print axioms restore_bound
#print axioms stop_bypasses
#print axioms stop_bound
#print axioms lift_restore
#print axioms resume

example : receive (fun _ => .pending) 0 0 = ⟨.error (.pending 0),1,0⟩ ∧
    receive (fun _ => .failed 17) 0 0 = ⟨.error (.failed 0 17),1,0⟩ ∧
    receive (fun _ => .eof) 0 0 = ⟨.ok (.complete []),1,0⟩ ∧
    receive (fun _ => .bit true) 0 0 = ⟨.ok .limited,1,0⟩ := by decide +kernel

example :
    let src : Source := fun i => if i = 0 then .bit true else .pending
    receive src 1 0 = ⟨.error (.pending 1),2,0⟩ := by decide +kernel

-- A stop propagates without converting the already-read prefix to complete.
example :
    let src : Source := fun i => if i < 2 then .bit false else .failed 29
    receive src 5 0 = ⟨.error (.failed 2 29),3,0⟩ := by decide +kernel

example : receive (fun _ => .failed 73) 4 9 = ⟨.error (.failed 9 73),1,0⟩ := by
  decide +kernel

example : restore 10 0 0 [] [([],[],[])] (fun _ => .pending) =
    (.error (.pending 0),2) := by decide +kernel

example :
    let s := ChunkedReference.initial 0 []
    let src := liftSource (fun i => (RowCheckpoint.encode s)[i]?)
    restore 6 0 0 [] [] src = (.ok (.checked (some s)),43) := by decide +kernel

-- Treating a final read failure as EOF would falsely complete reception.
example :
    let s := ChunkedReference.initial 0 []
    let old : BoundedReceive.Source := fun i => (RowCheckpoint.encode s)[i]?
    let failedEnd : Source := fun i => match old i with
      | some bit => .bit bit
      | none => .failed 17
    restore 6 0 0 [] [] failedEnd = (.error (.failed 6 17),8) ∧
    BoundedReceive.restore 6 0 0 [] [] old = (.checked (some s),43) := by
  decide +kernel

example : restore 0 0 0 [] [] (fun _ => .eof) = (.ok (.checked none),9) ∧
    restore 0 0 0 [] [] (fun _ => .bit true) = (.ok .limited,2) := by decide +kernel
