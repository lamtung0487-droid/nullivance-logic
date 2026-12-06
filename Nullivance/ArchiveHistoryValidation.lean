import Nullivance.RecognitionArchiveHistory
open Nullivance.Recognition.ArchiveHistory

#print axioms collision
#print axioms feasible_collision
#print axioms no_decoder
#print axioms history_identity_not_recognizable
#print axioms byte_spec
#print axioms history_spec
#print axioms accepted_iff

example : compareRows [] [] = (none,1) := by decide
example : compareRows [#[]] [] = (some (0,.missingRow),1) := by decide
example : compareRows [] [#[]] = (some (0,.extraRow),1) := by decide
example : compareRows [#[],#[]] [#[],#[]] = (none,5) := by decide
example : compareRows [#[1,2],#[1,2]] [#[1,2]] = (some (1,.missingRow),5) := by decide
example : compareRows [#[1,2]] [#[1,2],#[]] = (some (1,.extraRow),5) := by decide
example : compareRows [#[1,2]] [#[1]] = (some (0,.byte ⟨1,some 2,none⟩),3) := by decide
example : compareRows [#[]] [#[0]] = (some (0,.byte ⟨0,none,some 0⟩),2) := by decide
example : compareRows [#[3],#[7]] [#[7],#[3]] =
    (some (0,.byte ⟨0,some 3,some 7⟩),2) := by decide
example : compareRows [#[9],#[1,2]] [#[9],#[1,3]] =
    (some (1,.byte ⟨1,some 2,some 3⟩),6) := by decide
example : compareRows leftHistory rightHistory =
    (some (2,.byte ⟨0,some 60,some 50⟩),14) := by decide
