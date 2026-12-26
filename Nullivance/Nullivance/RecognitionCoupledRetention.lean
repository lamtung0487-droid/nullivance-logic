import Nullivance.RecognitionCoupled

/-! DR-0200. Preserving the initial label versus preserving the whole
    specimen up to (not after) the destructive terminal read. -/
namespace Nullivance.Recognition.Destructive.Coupled
open Alpha Steering Action

noncomputable section
variable (r : Config)

/-- Distinct originals on a common observation history have not coalesced.
    If observations diverge there is no common child to check. -/
def Apart : {k : Nat} → Policy Action ℝ k → State → State → Prop
  | _, .stop _, s, t => s ≠ t
  | _, .ask a c, s, t => s ≠ t ∧ match a with
    | takeSample _ => True
    | _ => ∀ y, (dev (sensor r)).allows s a y → (dev (sensor r)).allows t a y →
        Apart (c y) (transition s a) (transition t a)

def Retains {k} (t : Policy Action ℝ k) :=
  ∀ s z, prior r s → prior r z → s ≠ z → Apart r t s z

def Strong (k : Nat) := ∃ t : Policy Action ℝ k,
  Safe (dev (sensor r)) Q (start (prior r)) t ∧ Retains r t

theorem apart_ne {k} {t : Policy Action ℝ k} {s z} (h : Apart r t s z) : s ≠ z := by
  cases t with
  | stop => exact h
  | ask a => cases a <;> exact h.1

/-- Every pulse maps these two distinct positive amplitudes to one value,
    even the pulse required to preserve Q. -/
def top : V := ⟨1/4,by norm_num⟩
def near : V := ⟨max (1/8) r.δ.val,by
  constructor
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact max_le (by norm_num) r.δ.property.2⟩

theorem aliases (q : Bool) :
    mix q (code true (near r)) = mix q (code true top) := by
  have sat : dbl (near r) = dbl top := by
    apply Subtype.ext
    rw [dbl_val,dbl_val]
    change min (1/4:ℝ) (2 * max (1/8) r.δ.val) = min (1/4) (2*(1/4))
    rw [min_eq_left (by linarith [le_max_left (1/8:ℝ) r.δ.val]),min_eq_left (by norm_num)]
  rw [mix_eq,mix_eq,sat]

theorem no_retention {k} {t : Policy Action ℝ k} {c : Side}
    (small : r.δ.val ≤ 2*r.ε) (h : Duo r t c true r.δ)
    (p : Apart r t (pack c true (near r)) (pack c true top)) : False := by
  induction t generalizing c with
  | stop => exact h.2.mp (h.1.mpr trivial)
  | ask a child ih =>
    have e : |θ c - θ c| ≤ r.ε := by simpa using r.nn
    cases a with
    | listen => exact ih _ (common r h) (p.2 (θ c) e e)
    | takeSample => exact small.not_gt (need_gap r h)
    | pulse q =>
      apply apart_ne r (p.2 (θ c) e e)
      exact congrArg (fun v => (⟨spent,v⟩ : State)) (aliases r q)

theorem strong_iff (k : Nat) : Strong r k ↔ 1 ≤ k ∧ 2*r.ε < r.δ.val := by
  constructor
  · rintro ⟨t,h,p⟩
    have w : Goal r k := (win_iff _ _ _ _).mpr ⟨t,h⟩
    have cap := (possible r).mp ⟨k,w⟩
    refine ⟨by rcases (exact_budget r k).mp w with a | a <;> omega,?_⟩
    by_contra! small
    apply no_retention r small (hard r h true)
    apply p
    · exact ⟨true,near r,Or.inr (le_max_right _ _),rfl⟩
    · exact ⟨true,top,Or.inr r.δ.property.2,rfl⟩
    · intro bad
      have eq : max (1/8:ℝ) r.δ.val = 1/4 :=
        congrArg (fun s : State => s.neg.α) bad
      exact (max_lt (by norm_num : (1/8:ℝ) < 1/4) (lt_of_le_of_lt small cap)).ne eq
  · rintro ⟨hk,g⟩
    cases k with
    | zero => omega
    | succ k =>
      have e := (gap_iff _ _ _ _).mp (immediate r g)
      obtain ⟨f,hf⟩ := Classical.axiomOfChoice e
      refine ⟨.ask (takeSample true) (fun y => .stop (f y)),?_,?_⟩
      · exact (branch_iff _ _).mpr fun y => hf y
      · exact fun _ _ _ _ ne => ⟨ne,trivial⟩

end

/-- Pair of budget decisions: Q alone; Q with full pre-read retention. -/
def check (k : Nat) (δ ε : ℚ) : Bool × Bool :=
  let direct := 1 ≤ k ∧ 2*ε < δ
  (decide (direct ∨ (2 ≤ k ∧ 2*ε < 1/4 ∧ 2*ε < 2^(k-2)*δ)),decide direct)

theorem check_spec (r : Config) (k : Nat) (δ ε : ℚ)
    (hd : (δ : ℝ) = r.δ.val) (he : (ε : ℝ) = r.ε) :
    ((check k δ ε).1 = true ↔ Goal r k) ∧
    ((check k δ ε).2 = true ↔ Strong r k) := by
  simp only [check,decide_eq_true_eq,exact_budget,strong_iff,threshold,← hd,← he]
  have e : 2*(ε:ℝ) < 1/4 ↔ 2*ε < 1/4 := by
    rw [← Rat.cast_lt (K := ℝ) (p := 2*ε) (q := 1/4)]
    push_cast
    rfl
  rw [e]
  norm_cast

end Nullivance.Recognition.Destructive.Coupled
