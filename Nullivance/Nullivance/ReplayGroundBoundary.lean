import Nullivance.FiniteFO

namespace Nullivance.FiniteFO.ReplayGroundBoundary
open Nullivance.Syntax Nullivance.Semantics Nullivance.ProofTheory Nullivance.Metatheory

-- Counterexample supplied by the external reviewer and independently checked.
def rho : Assignment 0 := fun _ => 0
def trace : ReplayTrace 0 :=
  [.qFoldConjTail .Tneg [(rho, .pred 0 []), (rho, .pred 1 [])],
   .q ⟨.Tpos, rho, .pred 0 []⟩]
def model : QModel 0 := ⟨fun P _ => if P = 0 then V4.T else V4.N⟩

theorem admissible : trace.Admissible := by
  intro item h; simp [trace] at h
  rcases h with rfl | rfl <;> simp [ReplayItem.Admissible]

theorem replay_closes : ReplayClosesCore trace := by
  unfold trace; apply ReplayClosesCore.qFoldConjTnegHead
  exact .closeGroundT (ρ := rho) (σ := rho) (φ := .pred 0 []) (ψ := .pred 0 [])
    (by simp) (by simp [qTailSigned]) rfl

theorem ground_satisfiable : satBranch (groundVal model) trace.groundBranch := by
  intro s hs
  simp [trace, ReplayTrace.groundBranch, ReplayItem.groundSigned, qTailGroundForms,
    qTailGround, groundSigned, ground, foldConj] at hs
  rcases hs with rfl | rfl <;> simp [sat4, eval, V4.sat, V4.conj, V4.T, V4.N, model]

theorem ground_not_closes : ¬ Closes trace.groundBranch :=
  fun h => Closes.unsat h _ ground_satisfiable

theorem unrestricted_ground_soundness_refuted :
    ¬ (∀ T : ReplayTrace 0, T.Admissible → ReplayClosesCore T → Closes T.groundBranch) := by
  intro h; exact ground_not_closes (h trace admissible replay_closes)

end Nullivance.FiniteFO.ReplayGroundBoundary
