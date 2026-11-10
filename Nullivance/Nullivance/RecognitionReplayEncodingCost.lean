import Nullivance.RecognitionStreamingEncoding

namespace Nullivance.Recognition

/-- Sum of the clock indices of t consecutive sampled positions. -/
def replayEncodingWork (clock : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => clock + replayEncodingWork (clock+1) t

/-- A subtraction-free exact triangular identity, including zero samples. -/
theorem replayEncodingWork_formula (clock t : ℕ) :
    2 * replayEncodingWork clock t + t = t * (2*clock+t) := by
  induction t generalizing clock with
  | zero => simp [replayEncodingWork]
  | succ t ih =>
    simp only [replayEncodingWork]
    have h := ih (clock+1)
    nlinarith

/-- Explicit random-access provider: recompute the concrete state from origin
at every requested clock. The counter charges the actual advance routine.
Counts are sample/test stages and concrete replay transitions; clock increments,
arithmetic, encoding internals and mark internals are excluded. -/
def replayEncodedScanCounted {S : Type} (g : ContactGenerator S) (origin : S)
    (clock : ℕ) : ℕ → Option ℕ × ℕ × ℕ
  | 0 => (none,0,0)
  | fuel+1 =>
    let reached := advanceOrbitCounted g origin clock
    let sample := bitContact (fun _ => g.mark reached.1) clock
    if intensityFloor sample = 1/2 then (some 0,1,reached.2) else
      let tail := replayEncodedScanCounted g origin (clock+1) fuel
      (tail.1.map Nat.succ,tail.2.1+1,reached.2+tail.2.2)

theorem replayEncodedScan_exact {S : Type} (g : ContactGenerator S)
    (origin : S) (clock fuel : ℕ) :
    (replayEncodedScanCounted g origin clock fuel).1 = g.scan (g.state origin clock) fuel ∧
    (replayEncodedScanCounted g origin clock fuel).2 =
      match g.scan (g.state origin clock) fuel with
      | none => (fuel,replayEncodingWork clock fuel)
      | some k => (k+1,replayEncodingWork clock (k+1)) := by
  induction fuel generalizing clock with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    simp only [replayEncodedScanCounted,advanceOrbitCounted_exact,bitContact_floor,
      ContactGenerator.scan]
    cases hm : g.mark (g.state origin clock) with
    | true => simp [replayEncodingWork]
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have h := ih (clock+1)
      change (_ = (g.scan (g.state origin (clock+1)) fuel).map Nat.succ) ∧ _
      rw [h.1]
      cases ht : g.scan (g.state origin (clock+1)) fuel with
      | none => simp_all [replayEncodingWork,ContactGenerator.state]
      | some k => simp_all [replayEncodingWork,ContactGenerator.state,Nat.add_comm]

/-- Both implementations return the same first-hit offset and test the same
number of samples, but their transition counters are deliberately not equated. -/
theorem replay_stream_agreement {S : Type} (g : ContactGenerator S)
    (origin : S) (clock fuel : ℕ) :
    (replayEncodedScanCounted g origin clock fuel).1 =
      (streamEncodedScanCounted g (g.state origin clock) clock fuel).1 ∧
    (replayEncodedScanCounted g origin clock fuel).2.1 =
      (streamEncodedScanCounted g (g.state origin clock) clock fuel).2.1 := by
  have hr := replayEncodedScan_exact g origin clock fuel
  have hs := streamEncodedScan_exact g (g.state origin clock) clock fuel
  refine ⟨hr.1.trans hs.1.symm,?_⟩
  rw [hr.2,hs.2]
  cases g.scan (g.state origin clock) fuel <;> rfl

theorem replayEncodedScan_observation {S : Type} (g : ContactGenerator S)
    (origin : S) (fuel : ℕ) :
    (replayEncodedScanCounted g origin 0 fuel).1 =
      scanObservedContact (bitContact (fun i => g.mark (g.state origin i))) (1/2) fuel :=
  (replayEncodedScan_exact g origin 0 fuel).1.trans (generator_scan_encoded g origin fuel)

/-- Exact clock-zero comparison after a negative finite scan. No global absence
or symbolic relation is needed for these operational costs. -/
theorem replay_stream_none_cost {S : Type} (g : ContactGenerator S)
    (origin : S) (B : ℕ) (hn : g.scan origin B = none) :
    (streamEncodedScanCounted g origin 0 B).2 = (B,B) ∧
    (replayEncodedScanCounted g origin 0 B).2 = (B,replayEncodingWork 0 B) ∧
    2*(replayEncodedScanCounted g origin 0 B).2.2+B = B*B := by
  have hs := (streamEncodedScan_exact g origin 0 B).2
  have hr := (replayEncodedScan_exact g origin 0 B).2
  change _ = (match g.scan origin B with | none => _ | some k => _) at hr
  rw [hn] at hs hr
  refine ⟨hs,hr,?_⟩
  rw [hr]
  simpa using replayEncodingWork_formula 0 B

theorem replay_stream_some_cost {S : Type} (g : ContactGenerator S)
    (origin : S) (B k : ℕ) (hk : g.scan origin B = some k) :
    (streamEncodedScanCounted g origin 0 B).2 = (k+1,k) ∧
    (replayEncodedScanCounted g origin 0 B).2 = (k+1,replayEncodingWork 0 (k+1)) ∧
    2*(replayEncodedScanCounted g origin 0 B).2.2 = k*(k+1) := by
  have hs := (streamEncodedScan_exact g origin 0 B).2
  have hr := (replayEncodedScan_exact g origin 0 B).2
  change _ = (match g.scan origin B with | none => _ | some j => _) at hr
  rw [hk] at hs hr
  refine ⟨hs,hr,?_⟩
  rw [hr]
  have hf := replayEncodingWork_formula 0 (k+1)
  dsimp only
  nlinarith

/-- The final unsuccessful transition makes streaming worse at budgets 1 and 2.
Thus unconditional cost dominance would be false for this exact convention. -/
theorem replayWork_none_dominance (B : ℕ) :
    B ≤ replayEncodingWork 0 B ↔ B = 0 ∨ 3 ≤ B := by
  by_cases small : B < 3
  · have casesB : B = 0 ∨ B = 1 ∨ B = 2 := by omega
    rcases casesB with rfl | rfl | rfl <;> norm_num [replayEncodingWork]
  · have hB : 3 ≤ B := by omega
    have hf := replayEncodingWork_formula 0 B
    have hm := Nat.mul_le_mul_left B hB
    constructor
    · intro _; exact Or.inr hB
    · intro _; nlinarith

theorem replayWork_some_dominance (k : ℕ) : k ≤ replayEncodingWork 0 (k+1) := by
  have hf := replayEncodingWork_formula 0 (k+1)
  cases k with
  | zero => simp [replayEncodingWork]
  | succ k => nlinarith

theorem stream_le_replay_of_hit {S : Type} (g : ContactGenerator S)
    (origin : S) (B k : ℕ) (hk : g.scan origin B = some k) :
    (streamEncodedScanCounted g origin 0 B).2.2 ≤
      (replayEncodedScanCounted g origin 0 B).2.2 := by
  obtain ⟨hs,hr,_⟩ := replay_stream_some_cost g origin B k hk
  rw [hs,hr]
  exact replayWork_some_dominance k

theorem stream_le_replay_of_none_iff {S : Type} (g : ContactGenerator S)
    (origin : S) (B : ℕ) (hn : g.scan origin B = none) :
    (streamEncodedScanCounted g origin 0 B).2.2 ≤
      (replayEncodedScanCounted g origin 0 B).2.2 ↔ B = 0 ∨ 3 ≤ B := by
  obtain ⟨hs,hr,_⟩ := replay_stream_none_cost g origin B hn
  rw [hs,hr]
  exact replayWork_none_dominance B

theorem replay_stream_regression :
    let silent : ContactGenerator ℕ := ⟨0,Nat.succ,fun _ => false⟩
    let hit : ContactGenerator ℕ := ⟨0,Nat.succ,fun n => decide (n = 3)⟩
    replayEncodedScanCounted silent 0 0 0 = (none,0,0) ∧
    replayEncodedScanCounted silent 0 0 2 = (none,2,1) ∧
    streamEncodedScanCounted silent 0 0 2 = (none,2,2) ∧
    replayEncodedScanCounted silent 0 0 4 = (none,4,6) ∧
    streamEncodedScanCounted silent 0 0 4 = (none,4,4) ∧
    replayEncodedScanCounted hit 0 0 5 = (some 3,4,6) ∧
    streamEncodedScanCounted hit 0 0 5 = (some 3,4,3) ∧
    replayEncodedScanCounted hit 0 3 1 = (some 0,1,3) ∧
    streamEncodedScanCounted hit 3 3 1 = (some 0,1,0) := by decide +kernel

end Nullivance.Recognition
