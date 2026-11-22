import Nullivance.RecognitionJointRestore
open Nullivance.Recognition Nullivance.Recognition.JointAppend Nullivance.Recognition.JointSnapshot
#print axioms save_inj
#print axioms scan_spec
#print axioms scan_cost
#print axioms restore_iff
#print axioms restore_saved_iff
#print axioms forged_rejected
#print axioms cmp_bound
#print axioms restore_exact_cost
#print axioms restore_resume
#print axioms resume_evidence

private def a : ByteTable.Bytes := #[20,0,40,100]
private def b : ByteTable.Bytes := #[60,0,80,100]
private def hist := [a,b,b]
private def wire := save (Current 1 hist)
#guard (restore 1 hist wire).1 == some (Current 1 hist)
#guard (restore 1 hist wire).2 == 47+2*wire.length+1
#guard (restore 1 hist (wire++[0])).1 == none
#guard (restore 1 hist (wire.dropLast)).1 == none
#guard (restore 1 hist (save (Current 1 [b,a,b]))).1 == none
#guard (restore 1 [a,b,#[7]] wire) == (none,31)
#guard (restore 1 [#[80,0,60,100]] wire) == (none,9)
#guard (restore 1 [] (save (init 1))).1 == some (init 1)
#guard (restore 0 [#[],#[]] (save (Current 0 [#[],#[]]))).1 == some (Current 0 [#[],#[]])
-- Replacing a redundant measurement can preserve the entire cache.
#guard save (Current 1 [a,b,b]) == save (Current 1 [a,b,#[50,0,70,100]])
-- Forged later tie source: both occurrences have the correct endpoint bytes.
private def wrong : State 1 := ⟨3,#v[⟨60,40,2,0⟩,⟨0,100,0,0⟩]⟩
#guard (report wrong).1 != (report (Current 1 hist)).1
#guard (restore 1 hist (save wrong)).1 == none
-- One more than a one-byte row count, zero-width packets keep the fixture small.
#guard (restore 0 (List.replicate 256 #[]) (save (⟨256,#v[]⟩ : State 0))).1.isSome
