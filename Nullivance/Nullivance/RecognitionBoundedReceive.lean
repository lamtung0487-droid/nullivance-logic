import Nullivance.RecognitionInputLimits

namespace Nullivance.Recognition.BoundedReceive

/-- Pure pull-source model; none is a declared EOF, not a timeout/error. -/
abbrev Source := ℕ → Option Bool

inductive Outcome where
  | complete (wire : List Bool)
  | limited
  deriving DecidableEq, Repr

structure Receipt where
  result : Outcome
  reads : ℕ
  made : ℕ
  deriving DecidableEq, Repr

/-- One source query per call, at most budget+1 queries. Construct output
list cells only on successful unwinding after an observed EOF. -/
def receive (source : Source) : ℕ → ℕ → Receipt
  | 0,i => match source i with
    | none => ⟨.complete [],1,0⟩
    | some _ => ⟨.limited,1,0⟩
  | b+1,i => match source i with
    | none => ⟨.complete [],1,0⟩
    | some bit =>
      let r := receive source b (i+1)
      match r.result with
      | .limited => ⟨.limited,1+r.reads,r.made⟩
      | .complete xs => ⟨.complete (bit::xs),1+r.reads,1+r.made⟩

/-- Exact consecutive prefix followed by the first declared EOF.
No condition is imposed on source values after that EOF. -/
def Matches (source : Source) : ℕ → List Bool → Prop
  | i,[] => source i = none
  | i,b::bs => source i = some b ∧ Matches source (i+1) bs

theorem complete_iff (source : Source) (budget i : ℕ) (xs : List Bool) :
    (receive source budget i).result = .complete xs ↔
      xs.length ≤ budget ∧ Matches source i xs := by
  induction budget generalizing i xs with
  | zero => cases h : source i <;> cases xs <;> simp [receive,Matches,h]
  | succ b ih =>
    cases h : source i with
    | none => cases xs <;> simp [receive,Matches,h]
    | some bit =>
      cases hr : (receive source b (i+1)).result with
      | limited =>
        have hn (ys : List Bool) : ¬ (ys.length ≤ b ∧ Matches source (i+1) ys) := by
          rw [← ih (i+1) ys,hr]
          simp
        cases xs with
        | nil => simp [receive,Matches,h,hr]
        | cons x xs =>
          simp [receive,Matches,h,hr]
          intro hl _ hm
          exact hn xs ⟨hl,hm⟩
      | complete ys =>
        have he (zs : List Bool) :
            zs = ys ↔ zs.length ≤ b ∧ Matches source (i+1) zs := by
          rw [← ih (i+1) zs,hr]
          simp [eq_comm]
        cases xs with
        | nil => simp [receive,Matches,h,hr]
        | cons x xs => simp [receive,Matches,h,hr,← he xs,and_left_comm,eq_comm]

theorem reads_bound (source : Source) (budget i : ℕ) :
    (receive source budget i).reads ≤ budget+1 := by
  induction budget generalizing i with
  | zero => cases h : source i <;> simp [receive,h]
  | succ b ih =>
    have ht := ih (i+1)
    cases h : source i with
    | none => simp [receive,h]
    | some bit => cases hr : (receive source b (i+1)).result <;>
        simp [receive,h,hr] <;> omega

theorem made_bound (source : Source) (budget i : ℕ) :
    (receive source budget i).made ≤ budget := by
  induction budget generalizing i with
  | zero => cases h : source i <;> simp [receive,h]
  | succ b ih =>
    have ht := ih (i+1)
    cases h : source i with
    | none => simp [receive,h]
    | some bit => cases hr : (receive source b (i+1)).result <;>
        simp [receive,h,hr] <;> omega

theorem complete_cost (source : Source) (budget i : ℕ) (xs : List Bool)
    (h : (receive source budget i).result = .complete xs) :
    (receive source budget i).reads = xs.length+1 ∧
    (receive source budget i).made = xs.length := by
  induction budget generalizing i xs with
  | zero => cases hs : source i <;> simp_all [receive]
  | succ b ih =>
    cases hs : source i with
    | none => simp_all [receive]
    | some bit =>
      cases hr : (receive source b (i+1)).result with
      | limited => simp [receive,hs,hr] at h
      | complete ys =>
        have ht := ih (i+1) ys hr
        simp only [receive,hs,hr,Outcome.complete.injEq] at h
        subst xs
        simp [receive,hs,hr,ht.1,ht.2,Nat.add_comm]

theorem limited_cost (source : Source) (budget i : ℕ)
    (h : (receive source budget i).result = .limited) :
    (receive source budget i).reads = budget+1 ∧ (receive source budget i).made = 0 := by
  induction budget generalizing i with
  | zero => cases hs : source i <;> simp_all [receive]
  | succ b ih =>
    cases hs : source i with
    | none => simp [receive,hs] at h
    | some bit =>
      cases hr : (receive source b (i+1)).result with
      | complete ys => simp [receive,hs,hr] at h
      | limited =>
        have ht := ih (i+1) hr
        simp [receive,hs,hr,ht.1,ht.2,Nat.add_comm]

/-- Infinite always-present sources cannot be misreported as complete. -/
theorem always_present (source : Source) (h : ∀ i, (source i).isSome = true)
    (budget i : ℕ) : (receive source budget i).result = .limited := by
  induction budget generalizing i with
  | zero =>
    have hi := h i
    cases hs : source i <;> simp_all [receive]
  | succ b ih =>
    have hi := h i
    cases hs : source i <;> simp_all [receive]

/-- Queries beyond the budget window cannot affect any returned field. -/
theorem window_congr (s t : Source) (budget i : ℕ)
    (h : ∀ k ≤ budget, s (i+k) = t (i+k)) :
    receive s budget i = receive t budget i := by
  induction budget generalizing i with
  | zero =>
    have h0 : s i = t i := by simpa using h 0 (by omega)
    simp [receive,h0]
  | succ b ih =>
    have h0 : s i = t i := by simpa using h 0 (by omega)
    have ht : receive s b (i+1) = receive t b (i+1) := by
      apply ih
      intro k hk
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (k+1) (by omega)
    simp only [receive,h0,ht]

/-- Compose bounded reception with the existing admission/restore pipeline.
Charge source queries, output bit-list cons cells and one result dispatch.
Reference and history are still supplied as finite, already materialized lists. -/
def restore (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) : InputLimits.Outcome × ℕ :=
  let r := receive source b 0
  match r.result with
  | .limited => (.limited,r.reads+r.made+1)
  | .complete wire =>
    let t := InputLimits.restore b n d ref xs wire
    (t.1,r.reads+r.made+1+t.2)

theorem restore_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) :
    (restore b n d ref xs source).2 ≤ 5*b+n*(6*d+14)+13 := by
  have hr := reads_bound source b 0
  have hm := made_bound source b 0
  cases h : (receive source b 0).result with
  | limited => simp only [restore,h]; nlinarith
  | complete wire =>
    have ht := InputLimits.restore_bound b n d ref xs wire
    simp only [restore,h]
    nlinarith

theorem received_result (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) (wire : List Bool)
    (h : (receive source b 0).result = .complete wire) :
    (restore b n d ref xs source).1 = (InputLimits.restore b n d ref xs wire).1 := by
  simp [restore,h]

theorem admitted_result (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) (wire : List Bool) (hm : Matches source 0 wire)
    (ha : InputLimits.Admitted b n d xs wire) :
    (restore b n d ref xs source).1 = .checked (RowCheckpoint.restore 0 ref xs wire) := by
  rw [received_result b n d ref xs source wire
    ((complete_iff source b 0 wire).mpr ⟨ha.1,hm⟩)]
  exact InputLimits.admitted_result b n d ref xs wire ha

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (source : Source) (s : ChunkedReference.State)
    (h : (restore b n d ref xs source).1 = .checked (some s)) :
    ChunkedReference.feed s suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  cases hr : (receive source b 0).result with
  | limited => simp [restore,hr] at h
  | complete wire =>
    rw [received_result b n d ref xs source wire hr] at h
    exact InputLimits.resume b n d ref xs suffix wire s h

end Nullivance.Recognition.BoundedReceive
