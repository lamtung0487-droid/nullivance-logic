import Nullivance.RecognitionPlaneRetention

namespace Nullivance.Recognition.Destructive.Plane

section Horizon
variable (r : Config)

theorem floor_growth (n : Nat) : min (1/2) (n*r.ρ) ≤ (low r n).val := by
  induction n with
  | zero => norm_num [low,zero]
  | succ n ih =>
    rw [low_eq, Nat.cast_succ]
    refine le_min (min_le_left _ _) ?_
    have g := gain_bound (low r n)
    rcases min_le_iff.mp ih with h|h
    · exact le_trans (min_le_left _ _) (by linarith [r.proc])
    · exact le_trans (min_le_right _ _) (by linarith)

theorem before {n N : Nat} (g : Clear r n) (bound : 1/2 ≤ N*r.ρ) : n < N := by
  by_contra! late
  have e : 1/2 ≤ (n:ℝ)*r.ρ :=
    bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast late) r.proc)
  have h := floor_growth r n
  rw [min_eq_left e] at h
  unfold Clear at g
  linarith [r.obs,(high r n).property.2]

/-- With positive process radius there is a finite exhaustive horizon. -/
theorem cutoff {N : Nat} (bound : 1/2 ≤ N*r.ρ) :
    (∃ k, Goal r k) ↔ Goal r N := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨i,j,m,_,g,v⟩ := (exact_budget r k).mp h
    exact (exact_budget r N).mpr ⟨i,j,m,before r v bound,g,v⟩
  · exact fun h => ⟨N,h⟩

theorem finite_horizon (p : 0 < r.ρ) :
    ∃ N : Nat, (∃ k, Goal r k) ↔ Goal r N := by
  obtain ⟨N,e⟩ := exists_nat_gt ((1/2)/r.ρ)
  exact ⟨N,cutoff r (le_of_lt ((div_lt_iff₀ p).mp e))⟩

theorem clean_steps (p : r.ρ = 0) (n : Nat) :
    (low r n).val = 0 ∧ (high r (n+1)).val = (gain (high r n)).val := by
  have a : ∀ i, (low r i).val = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [low_eq,p]; norm_num [gain,ih]
  exact ⟨a n,by rw [high_eq,p,a,sub_zero,max_eq_right (gain _).property.1]⟩

theorem clean_possible (p : r.ρ = 0) :
    (∃ k, Goal r k) ↔ 2*r.ε < 1/2 := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨i,j,_,_,g,_⟩ := (exact_budget r k).mp h
    unfold Clear at g
    linarith [(low r i).property.1,(high r i).property.2]
  · intro h
    have mono (i : Nat) : (high r i).val ≤ (high r (i+1)).val := by
      rw [(clean_steps r p i).2]
      exact gain_bound _
    have all := monotone_nat_of_le_succ (f := fun i => (high r i).val) mono
    have hit : ∃ i, 2*r.ε < (high r i).val := by
      by_contra! never
      let b := min r.δ.val ((1/2 - 2*r.ε)/2)
      have pos : 0 < b := lt_min r.pos (by linarith)
      have grow (i : Nat) : i*b ≤ (high r i).val := by
        induction i with
        | zero => rw [Nat.cast_zero,zero_mul]; exact r.pos.le
        | succ i ih =>
          have e : r.δ.val ≤ (high r i).val := all (Nat.zero_le i)
          rw [(clean_steps r p i).2,Nat.cast_succ]
          change _ ≤ min (2*(high r i).val) (1/4+(high r i).val/2)
          have a : b ≤ r.δ.val := min_le_left _ _
          have c : b ≤ (1/2 - 2*r.ε)/2 := min_le_right _ _
          exact le_min (by linarith) (by linarith [never i])
      obtain ⟨i,e⟩ := exists_nat_gt (2*r.ε/b)
      exact ((div_lt_iff₀ pos).mp e).not_ge ((grow i).trans (never i))
    obtain ⟨i,e⟩ := hit
    refine ⟨i+2,(exact_budget r _).mpr ⟨i,i+1,by omega,by omega,?_,?_⟩⟩
    · unfold Clear; rw [(clean_steps r p i).1,zero_add]; exact e
    · unfold Clear; rw [(clean_steps r p _).1,zero_add]; exact lt_of_lt_of_le e (mono i)

end Horizon

def boost (x : ℚ) := min (2*x) (1/4+x/2)

def scan (ε ρ : ℚ) : Nat → ℚ → ℚ → Bool → Bool
  | 0, _, _, _ => false
  | k+1, l, h, seen =>
    let ok := decide (l + 2*ε < h)
    let a := min (1/2) (boost l + ρ)
    let b := max a (boost h - ρ)
    (seen && ok) || scan ε ρ k a b (seen || ok)

def check (δ ε ρ : ℚ) (k : Nat) : Bool × Bool :=
  let win := scan ε ρ k 0 δ false
  (win,win && decide (ρ = 0 ∨ δ = 1/2))

theorem scan_spec (r : Config) (ε ρ : ℚ) (he : (ε : ℝ) = r.ε)
    (hp : (ρ : ℝ) = r.ρ) (k n : Nat) (l h : ℚ) (seen : Bool)
    (hl : (l : ℝ) = (low r n).val) (hh : (h : ℝ) = (high r n).val) :
    scan ε ρ k l h seen = true ↔
      ∃ j, n ≤ j ∧ j < n+k ∧ Clear r j ∧
        (seen = true ∨ ∃ i, n ≤ i ∧ i < j ∧ Clear r i) := by
  induction k generalizing n l h seen with
  | zero =>
    rw [scan]
    constructor
    · intro e; contradiction
    · rintro ⟨j,l,u,_⟩; omega
  | succ k ih =>
    let ok := decide (l + 2*ε < h)
    let a := min (1/2) (boost l + ρ)
    let b := max a (boost h - ρ)
    have ha : (a : ℝ) = (low r (n+1)).val := by
      unfold a boost
      push_cast
      rw [hl,hp]
      rfl
    have hb : (b : ℝ) = (high r (n+1)).val := by
      unfold b boost
      push_cast
      rw [ha,hh,hp]
      rfl
    have cut : ok = true ↔ Clear r n := by
      unfold ok Clear
      rw [decide_eq_true_eq,← Rat.cast_lt (K := ℝ)]
      push_cast
      rw [hl,hh,he]
    change ((seen && ok) || scan ε ρ k a b (seen || ok)) = true ↔ _
    rw [Bool.or_eq_true,Bool.and_eq_true,ih (n+1) a b (seen || ok) ha hb]
    simp only [Bool.or_eq_true,cut]
    constructor
    · rintro (⟨hs,g⟩ | ⟨j,x,y,z,v⟩)
      · exact ⟨n,le_rfl,by omega,g,Or.inl hs⟩
      · refine ⟨j,by omega,by omega,z,?_⟩
        rcases v with (hs|g)|⟨i,l,u,f⟩
        · exact Or.inl hs
        · exact Or.inr ⟨n,le_rfl,by omega,g⟩
        · exact Or.inr ⟨i,by omega,u,f⟩
    · rintro ⟨j,x,y,z,v⟩
      by_cases e : j = n
      · subst j
        exact Or.inl ⟨v.resolve_right (by rintro ⟨i,l,u,_⟩; omega),z⟩
      · refine Or.inr ⟨j,by omega,by omega,z,?_⟩
        rcases v with hs|⟨i,l,u,f⟩
        · exact Or.inl (Or.inl hs)
        · by_cases hi : i = n
          · subst i; exact Or.inl (Or.inr f)
          · exact Or.inr ⟨i,by omega,u,f⟩

theorem check_spec (r : Config) (δ ε ρ : ℚ) (k : Nat)
    (hd : (δ : ℝ) = r.δ.val) (he : (ε : ℝ) = r.ε) (hp : (ρ : ℝ) = r.ρ) :
    ((check δ ε ρ k).1 = true ↔ Goal r k) ∧
    ((check δ ε ρ k).2 = true ↔ Strong r k) := by
  have w : scan ε ρ k 0 δ false = true ↔ Window r k := by
    rw [scan_spec r ε ρ he hp k 0 0 δ false (by norm_num [low,zero]) hd]
    simp only [Nat.zero_le,true_and,Nat.zero_add,Bool.false_eq_true,false_or]
    constructor
    · rintro ⟨j,u,g,i,l,f⟩
      exact ⟨i,j,l,u,f,g⟩
    · rintro ⟨i,j,l,u,f,g⟩
      exact ⟨j,u,g,i,l,f⟩
  have e : (ρ = 0 ∨ δ = 1/2) ↔ r.ρ = 0 ∨ r.δ.val = 1/2 := by
    rw [← hp,← hd]
    have a : (δ:ℝ) = 1/2 ↔ δ = 1/2 := by
      have b : (δ:ℝ) = ((1/2:ℚ):ℝ) ↔ δ = 1/2 := Rat.cast_inj
      push_cast at b
      exact b
    rw [a]
    simp
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,w,e,exact_budget,strong_iff,and_self]

end Nullivance.Recognition.Destructive.Plane
