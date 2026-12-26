import Nullivance.RecognitionCrossActivation

/-! Executable finite-budget search; exact rational arithmetic, no real oracle. -/
namespace Nullivance.Recognition.Destructive.Cross
open Alpha

def scan (f : ℚ → ℚ) (ε : ℚ) : Nat → ℚ → Option Nat
  | 0, _ => none
  | k+1, x =>
    let y := f x
    if 2*ε < y then some 0 else (scan f ε k y).map Nat.succ

def search (f g : ℚ → ℚ) (δ ε : ℚ) (k : Nat) : Option (Nat × Nat) := do
  let i ← scan f ε (k-1) δ
  let j ← scan g ε (k-1) δ
  return (i,j)

def Models (f : ℚ → ℚ) (L : Law) := ∀ x : ℚ, (f x : ℝ) = L.f x

def Spec (P : Nat → Prop) (k : Nat) : Option Nat → Prop
  | none => ∀ n, n < k → ¬ P n
  | some n => n < k ∧ P n ∧ ∀ i, i < n → ¬ P i

theorem scan_spec {f L} (hf : Models f L) (ε : ℚ) (k : Nat) (x : ℚ) :
    Spec (fun n => 2*(ε:ℝ) < orbit L x (n+1)) k (scan f ε k x) := by
  induction k generalizing x with
  | zero => exact fun n h => False.elim (Nat.not_lt_zero n h)
  | succ k ih =>
    have cut : 2*ε < f x ↔ 2*(ε:ℝ) < orbit L x (0+1) := by
      rw [← Rat.cast_lt (K := ℝ)]
      push_cast
      rw [hf]
      rfl
    rw [scan]
    split
    · next h => exact ⟨Nat.succ_pos _,cut.mp h,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
    · next h =>
      have hn := mt cut.mpr h
      have w := ih (f x)
      simp only [hf x, orbit_shift] at w
      cases e : scan f ε k (f x) with
      | none =>
        rw [e] at w
        rintro (_|i) hi
        · exact hn
        · exact w i (by omega)
      | some n =>
        rw [e] at w
        obtain ⟨a,b,c⟩ := w
        refine ⟨Nat.succ_lt_succ a,b,?_⟩
        rintro (_|i) hi
        · exact hn
        · exact c i (by omega)

theorem search_spec (r : Setting) (u : Link) {f g : ℚ → ℚ} {δ ε : ℚ}
    (hf : Models f u.amp) (hg : Models g u.dev)
    (hd : (δ : ℝ) = r.δ) (he : (ε : ℝ) = r.ε) (k : Nat) :
    match search f g δ ε k with
    | none => Lose (device r u) Q (start (prior r)) k
    | some (i,j) => max i j + 2 ≤ k ∧ First r u.amp i ∧ First r u.dev j ∧
        ∀ b, Win (device r u) Q (start (prior r)) b ↔ max i j + 2 ≤ b := by
  have a := scan_spec hf ε (k-1) δ
  have b := scan_spec hg ε (k-1) δ
  rw [hd,he] at a b
  unfold search
  cases e : scan f ε (k-1) δ with
  | none =>
    rw [e] at a
    change Lose _ _ _ _
    rw [lose_iff,exact_budget]
    rintro ⟨⟨i,hi,h⟩,_⟩
    exact a i (by omega) h
  | some i =>
    rw [e] at a
    cases d : scan g ε (k-1) δ with
    | none =>
      rw [d] at b
      change Lose _ _ _ _
      rw [lose_iff,exact_budget]
      rintro ⟨_,⟨j,hj,h⟩⟩
      exact b j (by omega) h
    | some j =>
      rw [d] at b
      have ai : i < k-1 := a.1
      have bj : j < k-1 := b.1
      exact ⟨by omega,a.2,b.2,minimum r u a.2 b.2⟩

def twice (x : ℚ) : ℚ := min (1/2) (2*x)

theorem twice_models : Models twice boost := by
  intro x
  simp [twice, boost]

end Nullivance.Recognition.Destructive.Cross
