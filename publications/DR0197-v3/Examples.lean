import Nullivance
open Nullivance Nullivance.Metatheory Nullivance.Recognition
#print axioms Continuous.exact_projection
#print axioms derives_iff_consequenceC
#print axioms compactness_consequenceC_set
#print axioms non_explosion
#print axioms oplus_not_definable
#print axioms NDO.complete
#print axioms nd_incomplete
#print axioms FiniteFO.qDerivesExtCore_iff_qconsequence4Sig
#print axioms InfiniteFO.checkedFiniteOpenEquality_sound
#print axioms InfiniteFO.formula_projection_counterexample
#print axioms every_frame_silent_ambiguity
#print axioms activeProbeSignature_injective
#print axioms classifyHistory_complete
#print axioms stream_zero_clamp_iff_attained
#print axioms ThresholdPatterns.exact_iff_patterns
#print axioms JointMeasurements.framed_run
#print axioms JointSnapshot.restore_resume
#print axioms ArchiveHistory.feasible_collision
#print axioms ArchiveHistory.history_spec
open Nullivance.Recognition.JointMeasurements
#guard run #[2,1,50,10,0,40,0,70,100,80,100] == (.feasible [(40,70),(0,100)],38)
#guard run #[2,1,50,10,0,60,0,35,100,80,100] == (.conflict ⟨0,0,1,0,5,7,60,35⟩,42)
open Nullivance.Recognition.ArchiveHistory
example : compareRows [#[40,0,60,100],#[30,0,80,100]] [#[40,0,60,100],#[35,0,80,100]] =
  (some (1,.byte ⟨0,some 30,some 35⟩),8) := by decide
